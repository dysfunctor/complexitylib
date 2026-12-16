/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobIssuance
public import CslibFrontier.Algorithms.Lean.Huffman.Kraft
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PrivateBatch

/-!
# Fixed-size bit chunks for private jobs

Every private job has a start bit, a fixed-width binary length and its payload. The public
writer starts a new chunk whenever the largest permitted record would no longer fit.
The final chunk and all unused suffixes are zero-padded.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  wiring the smaller clock][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Algorithms.Lean.Huffman

/-- Unpadded start, length and payload records, in public order. -/
def records (w : ℕ) : List (List Bool) → List Bool
  | [] => []
  | j :: js => true :: bitsOfNat w j.length ++ j ++ records w js

@[simp] private theorem records_append (w : ℕ) (xs ys : List (List Bool)) :
    records w (xs ++ ys) = records w xs ++ records w ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [records, ih]

private theorem records_cons_length (w : ℕ) (j : List Bool) (js : List (List Bool)) :
    (records w (j :: js)).length = (1 + w + j.length) + (records w js).length := by
  simp [records]; omega

private theorem singleton_length (w : ℕ) (j : List Bool) :
    (records w [j]).length = 1 + w + j.length := by
  rw [records_cons_length]; rfl

/-- Record overhead is exactly the header width per job plus the charged job and payload bits. -/
theorem records_length (w : ℕ) (js : List (List Bool)) :
    (records w js).length = w * js.length + issueCost js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [records_cons_length, ih]
    simp only [issueCost, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem jobs_le_records (w : ℕ) (js : List (List Bool)) :
    js.length ≤ (records w js).length := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [records_cons_length, List.length_cons]; omega

/-- Add jobs to the current chunk while the largest permitted record fits. The last
chunk is emitted even for an empty stream. -/
def group (w chunk maxRec : ℕ) (cur : List (List Bool)) :
    List (List Bool) → List (List (List Bool))
  | [] => [cur]
  | j :: js =>
    if (records w cur).length + maxRec ≤ chunk then
      group w chunk maxRec (cur ++ [j]) js
    else cur :: group w chunk maxRec [j] js

/-- Grouping preserves all job occurrences and their order; no record crosses a chunk boundary. -/
theorem flatten_group (w chunk maxRec : ℕ) (cur js : List (List Bool)) :
    (group w chunk maxRec cur js).flatten = cur ++ js := by
  induction js generalizing cur with
  | nil => simp [group]
  | cons j js ih => rw [group]; split <;> simp [ih]

private theorem group_ne_nil (w chunk maxRec : ℕ) (cur js : List (List Bool)) :
    group w chunk maxRec cur js ≠ [] := by
  induction js generalizing cur with
  | nil => simp [group]
  | cons j js ih => rw [group]; split <;> simp [ih]

/-- Every chunk fits its bit budget. -/
theorem group_fits (w chunk maxRec : ℕ) (cur js : List (List Bool))
    (hm : maxRec ≤ chunk) (hc : (records w cur).length ≤ chunk)
    (hj : ∀ j ∈ js, 1 + w + j.length ≤ maxRec) :
    ∀ b ∈ group w chunk maxRec cur js, (records w b).length ≤ chunk := by
  induction js generalizing cur with
  | nil => simpa [group] using hc
  | cons j js ih =>
    have hhead := hj j (by simp)
    have htail := fun x hx => hj x (List.mem_cons_of_mem j hx)
    rw [group]
    split
    · apply ih _ _ htail
      simp only [records_append, List.length_append, singleton_length]
      omega
    · intro b hb
      rcases List.mem_cons.mp hb with h | h
      · simpa only [h] using hc
      · apply ih _ _ htail b h
        simpa only [singleton_length] using hhead.trans hm

/-- Every chunk other than the last is more than half full when the maximum record
uses at most half the chunk. -/
theorem group_half_full (w chunk maxRec : ℕ) (cur js : List (List Bool))
    (hm : 2 * maxRec ≤ chunk) :
    ∀ b ∈ (group w chunk maxRec cur js).dropLast, chunk < 2 * (records w b).length := by
  induction js generalizing cur with
  | nil => simp [group]
  | cons j js ih =>
    rw [group]
    split
    · exact ih _
    · rw [List.dropLast_cons_of_ne_nil (group_ne_nil w chunk maxRec [j] js)]
      intro b hb
      rcases List.mem_cons.mp hb with h | h
      · subst b; omega
      · exact ih _ b h

/-- Reservation for the packed bit stream, including all zero padding. -/
theorem group_volume (w chunk maxRec : ℕ) (cur js : List (List Bool)) (hm : 2 * maxRec ≤ chunk) :
    (group w chunk maxRec cur js).length * chunk ≤
      2 * ((records w cur).length + (records w js).length) + chunk := by
  induction js generalizing cur with
  | nil => simp [group, records]
  | cons j js ih =>
    rw [group]
    split
    · have hi := ih (cur ++ [j])
      rw [records_cons_length]
      simp only [records_append, List.length_append, singleton_length] at hi
      omega
    · have hi := ih [j]
      rw [singleton_length] at hi
      rw [records_cons_length]
      rw [List.length_cons, Nat.succ_mul]
      omega

/-- Fill the entire fixed public chunk with records followed by zero bits. -/
def chunkBits (w chunk : ℕ) (js : List (List Bool)) : List Bool :=
  records w js ++ List.replicate (chunk - (records w js).length) false

/-- Each padded chunk occupies exactly the assigned number of bits. -/
theorem chunkBits_length (w chunk : ℕ) (js : List (List Bool)) (h : (records w js).length ≤ chunk) :
    (chunkBits w chunk js).length = chunk := by
  simp [chunkBits]; omega

/-- Read a fixed-size chunk. A zero after the last record signals all-zero padding.
A truncated length, an overlong payload or a nonzero padding suffix rejects. -/
def readChunk (w cap : ℕ) : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | _, false :: bs => if bs.all (!·) then some [] else none
  | 0, true :: _ => none
  | fuel + 1, true :: bs => do
    let len := natOfBits (bs.take w)
    let data := bs.drop w
    if w ≤ bs.length ∧ len ≤ cap ∧ len ≤ data.length then
      let tail ← readChunk w cap fuel (data.drop len)
      return data.take len :: tail
    else none

private theorem readChunk_zeros (w cap fuel pad : ℕ) :
    readChunk w cap fuel (List.replicate pad false) = some [] := by
  cases pad with
  | zero => cases fuel <;> rfl
  | succ pad => cases fuel <;> simp [List.replicate_succ, readChunk]

private theorem readChunk_records (w cap : ℕ) (hw : cap < 2 ^ w) (js : List (List Bool))
    (fuel pad : ℕ) (hf : js.length ≤ fuel) (hj : ∀ j ∈ js, j.length ≤ cap) :
    readChunk w cap fuel (records w js ++ List.replicate pad false) = some js := by
  induction js generalizing fuel with
  | nil => exact readChunk_zeros w cap fuel pad
  | cons j js ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hlen := hj j (by simp)
      have htail := ih fuel (by simpa using hf) (fun x hx => hj x (by simp [hx]))
      have hbits := natOfBits_bitsOfNat (hlen.trans_lt hw)
      simp only [records, List.cons_append, List.append_assoc, readChunk,
        List.take_left' (length_bitsOfNat w j.length),
        List.drop_left' (length_bitsOfNat w j.length), hbits, List.length_append, length_bitsOfNat,
        Nat.le_add_right, hlen, and_self, ↓reduceIte, List.drop_left, htail, List.take_left,
        Option.bind_eq_bind, Option.bind_some, pure]

/-- The private reader recovers exactly the jobs of a padded chunk. -/
theorem readChunk_chunkBits (w cap chunk : ℕ) (hw : cap < 2 ^ w) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ cap) (hf : (records w js).length ≤ chunk) :
    readChunk w cap chunk (chunkBits w chunk js) = some js :=
  readChunk_records w cap hw js _ _ ((jobs_le_records w js).trans hf) hj

/-- Number of binary header bits needed for lengths through the private input cap. -/
def headerWidth (n : ℕ) : ℕ := Nat.clog 2 (n.sqrt + 1)

private theorem header_fits (n : ℕ) : n.sqrt < 2 ^ headerWidth n :=
  Nat.le_pow_clog (by decide) _

/-- For the paper's private input cap and chunk size the maximum record occupies at
most half a chunk, with an explicit sufficient threshold. -/
theorem maxRecord_half (n : ℕ) (hn : 4096 ≤ n) :
    2 * (1 + headerWidth n + n.sqrt) ≤ n / 8 := by
  have hs : 64 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hw : headerWidth n ≤ n.sqrt := (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self
  have hm := Nat.mul_le_mul_right n.sqrt hs
  have hsq := Nat.sqrt_le n
  omega

/-- The public job groups for the short-clock parameters. -/
def chunks (n : ℕ) (js : List (List Bool)) : List (List (List Bool)) :=
  group (headerWidth n) (n / 8) (1 + headerWidth n + n.sqrt) [] js

/-- The public stream on fixed chunk boundaries, including all padding. -/
def stream (n : ℕ) (js : List (List Bool)) : List (List Bool) :=
  (chunks n js).map (chunkBits (headerWidth n) (n / 8))

/-- The private inputs recovered from a sequence of fixed public bit chunks. -/
def unstream (n : ℕ) (bs : List (List Bool)) : Option (List (List Bool)) :=
  (bs.mapM (readChunk (headerWidth n) n.sqrt (n / 8))).map List.flatten

private theorem chunk_members (n : ℕ) (js b : List (List Bool)) (hb : b ∈ chunks n js)
    (j : List Bool) (hj : j ∈ b) : j ∈ js := by
  have h : j ∈ (chunks n js).flatten := List.mem_flatten.mpr ⟨b, hb, hj⟩
  simpa [chunks, flatten_group] using h

private theorem chunk_fits (n : ℕ) (hn : 4096 ≤ n) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ n.sqrt) {b : List (List Bool)} (hb : b ∈ chunks n js) :
    (records (headerWidth n) b).length ≤ n / 8 := by
  have hm := maxRecord_half n hn
  apply group_fits _ _ _ [] js (by omega) (by simp [records]) _ b hb
  intro j h; exact Nat.add_le_add_left (hj j h) _

private theorem read_stream_chunks (n : ℕ) (hn : 4096 ≤ n) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ n.sqrt) {b : List (List Bool)} (hb : b ∈ chunks n js) :
    readChunk (headerWidth n) n.sqrt (n / 8) (chunkBits (headerWidth n) (n / 8) b) = some b :=
  readChunk_chunkBits _ _ _ (header_fits n) b (fun j h => hj j (chunk_members n js b hb j h))
    (chunk_fits n hn js hj hb)

private theorem mapM_decode {α β : Type*} (f : α → β) (g : β → Option α) (xs : List α)
    (h : ∀ x ∈ xs, g (f x) = some x) : (xs.map f).mapM g = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (by simp), ih fun t ht => h t (List.mem_cons_of_mem _ ht)]

/-- Every padded public chunk decodes without another witness, recovering all jobs in order. -/
theorem unstream_stream (n : ℕ) (hn : 4096 ≤ n) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ n.sqrt) : unstream n (stream n js) = some js := by
  simp only [unstream, stream, mapM_decode _ _ _ (fun b hb => read_stream_chunks n hn js hj hb),
    Option.map_some]
  simp [chunks, flatten_group]

private theorem flatten_length_const {α : Type*} (xs : List (List α)) (k : ℕ)
    (h : ∀ x ∈ xs, x.length = k) : xs.flatten.length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x (by simp), ih fun t ht => h t (List.mem_cons_of_mem _ ht), Nat.succ_mul, Nat.add_comm]

private theorem stream_bounds (w n ticks : ℕ) (hn : 4096 ≤ n) (hw : n.sqrt < 2 ^ w)
    (js : List (List Bool)) (hj : ∀ j ∈ js, j.length ≤ n.sqrt)
    (hcost : issueCost js + js.length ≤ ticks) :
    unstream n (stream n js) = some js ∧
    (∀ bits ∈ stream n js, bits.length = n / 8) ∧
    (stream n js).flatten.length ≤ 2 * (w + 1) * ticks + n / 8 := by
  have hheader : headerWidth n ≤ w := (Nat.clog_le_iff_le_pow (by decide)).mpr hw
  have hlen : ∀ bits ∈ stream n js, bits.length = n / 8 := by
    intro bs hbs
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbs
    exact chunkBits_length _ _ b (chunk_fits n hn js hj hb)
  refine ⟨unstream_stream n hn js hj, hlen, ?_⟩
  rw [flatten_length_const _ _ hlen]
  have hvol := group_volume (headerWidth n) (n / 8) _ [] js (maxRecord_half n hn)
  simp only [records, List.length_nil, Nat.zero_add] at hvol
  change (List.map _ (chunks n js)).length * _ ≤ _
  rw [List.length_map]
  have hnum : js.length ≤ ticks := by omega
  have hprod := Nat.mul_le_mul hheader hnum
  have hrec : (records (headerWidth n) js).length ≤ (w + 1) * ticks := by
    rw [records_length, Nat.add_mul, Nat.one_mul]; omega
  calc
    _ ≤ 2 * (records (headerWidth n) js).length + n / 8 := hvol
    _ ≤ 2 * ((w + 1) * ticks) + n / 8 := by omega
    _ = _ := by rw [Nat.mul_assoc]

/-- For a verified public run the actual serialized bit stream decodes to its issued jobs,
has fixed-width chunks, and fits the public reservation. The header fits the native width
whenever the largest legal private input length is representable. -/
theorem verified_stream (w n : ℕ) (hn : 4096 ≤ n) (hw : n.sqrt < 2 ^ w)
    {B : Basis} {r : ℕ} (p : List (Instruction B r)) (qs : List ℕ) (s : Registers r) (m : ℕ → ℕ)
    (z : Report) (js : List (List Bool)) (h : verify w n.sqrt p qs s m = some (z, js)) :
    unstream n (stream n js) = some js ∧
    (∀ bits ∈ stream n js, bits.length = n / 8) ∧
    (stream n js).flatten.length ≤ 2 * (w + 1) * z.ticks + n / 8 := by
  exact stream_bounds _ _ _ hn hw js (verify_cost _ _ _ _ _ _ _ _ h).2
    (verify_cost_ticks _ _ _ _ _ _ _ _ h)

open Turing Turing.SignedReplay Turing.SignedReplay.PrivateBatch

/-- Run one private processor on the actual padded public bit string. Invalid records
contribute zero. The simulation uses the prescribed per-job and per-chunk clocks. -/
def chunkCount (n : ℕ) (d : MultiTapeTM.Universal.Desc) (bits : List Bool) : ℤ :=
  match readChunk (headerWidth n) n.sqrt (n / 8) bits with
  | none => 0
  | some js =>
    let move := fun j : List Bool => MultiTapeTM.Universal.Signed.move d
      (j.map MultiTapeTM.Universal.eBit)
    let init := fun _ : List Bool => MultiTapeTM.Universal.Signed.initial d
    count (next move init (n ^ 20)) (n ^ 100) (start init (n ^ 20) js)

private theorem prod_groups {α : Type*} (f : α → ℤ) (bs : List (List α)) :
    (bs.map fun b => (b.map f).prod).prod = (bs.flatten.map f).prod := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [ih]

private theorem stream_count (n : ℕ) (hn : 4096 ≤ n) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ n.sqrt) (d : MultiTapeTM.Universal.Desc) :
    ((stream n js).map (chunkCount n d)).prod =
      (js.map fun j => count (accepting (MultiTapeTM.Universal.Signed.move d
        (j.map MultiTapeTM.Universal.eBit))) (n ^ 20)
          (MultiTapeTM.Universal.Signed.initial d)).prod := by
  let f := fun (j : List Bool) => count (accepting (MultiTapeTM.Universal.Signed.move d
    (j.map MultiTapeTM.Universal.eBit))) (n ^ 20) (MultiTapeTM.Universal.Signed.initial d)
  have hc (b) (hb : b ∈ chunks n js) :
      chunkCount n d (chunkBits (headerWidth n) (n / 8) b) = (b.map f).prod := by
    have hlen := (jobs_le_records _ b).trans (chunk_fits n hn js hj hb)
    rw [chunkCount, read_stream_chunks n hn js hj hb]
    exact count_private_machine d b n (by omega) (by omega)
  simp only [stream, List.map_map, Function.comp_def]
  rw [List.map_congr_left (fun b hb => hc b hb), prod_groups]
  simp [chunks, flatten_group, f]

/-- The product over the packed public bit chunks is the private path count for the
verified job stream. Each processor starts from its chunk bits and has clock `n ^ 100`. -/
theorem verified_chunk_count (w n : ℕ) (hn : 4096 ≤ n) {B : Basis} {r : ℕ}
    (p : List (Instruction B r)) (qs : List ℕ) (s : Registers r) (m : ℕ → ℕ) (z : Report)
    (js : List (List Bool)) (h : verify w n.sqrt p qs s m = some (z, js))
    (d : MultiTapeTM.Universal.Desc) :
    ((stream n js).map (chunkCount n d)).prod =
      (js.map fun j => count (accepting (MultiTapeTM.Universal.Signed.move d
        (j.map MultiTapeTM.Universal.eBit))) (n ^ 20)
          (MultiTapeTM.Universal.Signed.initial d)).prod := by
  exact stream_count n hn js (verify_cost _ _ _ _ _ _ _ _ h).2 d

/-- Number of private processors reserved from the public bounds alone. -/
def processorCount (w n ticks : ℕ) : ℕ :=
  (2 * (w + 1) * ticks + n / 8) / (n / 8)

/-- Zero-fill all remaining reserved processor inputs on halt. -/
def reservedStream (w n ticks : ℕ) (js : List (List Bool)) : List (List Bool) :=
  let bs := stream n js
  bs ++ List.replicate (processorCount w n ticks - bs.length) (List.replicate (n / 8) false)

/-- Jobs whose issued lengths and total public charge fit have the fixed reserved shape. -/
theorem reserved_shape_of_cost (w n ticks : ℕ) (hn : 4096 ≤ n) (hw : n.sqrt < 2 ^ w)
    (js : List (List Bool)) (hj : ∀ j ∈ js, j.length ≤ n.sqrt)
    (hc : issueCost js + js.length ≤ ticks) :
    (reservedStream w n ticks js).length = processorCount w n ticks ∧
      ∀ bs ∈ reservedStream w n ticks js, bs.length = n / 8 := by
  obtain ⟨_, hlen, hvol⟩ := stream_bounds _ _ _ hn hw js hj hc
  rw [flatten_length_const _ _ hlen] at hvol
  have hroom : (stream n js).length ≤ processorCount w n ticks := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < n / 8)).mpr
    exact hvol
  constructor
  · simp only [reservedStream, List.length_append, List.length_replicate]; omega
  · intro bs hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hlen bs hb
    · rw [List.eq_of_mem_replicate hb, List.length_replicate]

/-- Every successful run uses the same number of processors and the same per-processor
bit length, determined only by the public machine width, size and time cap. -/
theorem reserved_shape (w n : ℕ) (hn : 4096 ≤ n) (hw : n.sqrt < 2 ^ w)
    {B : Basis} {r : ℕ} (p : List (Instruction B r)) (qs : List ℕ) (s : Registers r) (m : ℕ → ℕ)
    (z : Report) (js : List (List Bool)) (h : verify w n.sqrt p qs s m = some (z, js))
    : (reservedStream w n qs.length js).length = processorCount w n qs.length ∧
      ∀ bs ∈ reservedStream w n qs.length js, bs.length = n / 8 := by
  obtain ⟨hc, hj⟩ := verify_cost _ _ _ _ _ _ _ _ h
  exact reserved_shape_of_cost w n _ hn hw js hj hc

private theorem mapM_zeroChunks (n extra : ℕ) :
    (List.replicate extra (List.replicate (n / 8) false)).mapM
        (readChunk (headerWidth n) n.sqrt (n / 8)) = some (List.replicate extra []) := by
  induction extra with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, readChunk_zeros, ih]

/-- The fixed-size stream still decodes to the precise list issued by the public run. -/
theorem unstream_reserved (w n ticks : ℕ) (hn : 4096 ≤ n) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ n.sqrt) : unstream n (reservedStream w n ticks js) = some js := by
  simp only [unstream, reservedStream, List.mapM_append, mapM_zeroChunks, stream,
    mapM_decode _ _ _ (fun b hb => read_stream_chunks n hn js hj hb)]
  simp [chunks, flatten_group]

private theorem chunkCount_zero (n : ℕ) (d : MultiTapeTM.Universal.Desc) (hn : 2 ≤ n) :
    chunkCount n d (List.replicate (n / 8) false) = 1 := by
  rw [chunkCount, readChunk_zeros]
  simpa using count_private_machine d [] n hn (by simp)

/-- Correctly bounded job strings have the same private completion count after
serialization and zero-filling the remaining reserved processors. -/
theorem reserved_count_of_lengths (w n ticks : ℕ) (hn : 4096 ≤ n) (js : List (List Bool))
    (hj : ∀ j ∈ js, j.length ≤ n.sqrt) (d : MultiTapeTM.Universal.Desc) :
    ((reservedStream w n ticks js).map (chunkCount n d)).prod =
      (js.map fun j => count (accepting (MultiTapeTM.Universal.Signed.move d
        (j.map MultiTapeTM.Universal.eBit))) (n ^ 20)
          (MultiTapeTM.Universal.Signed.initial d)).prod := by
  simpa [reservedStream, chunkCount_zero n d (by omega)] using
    stream_count n hn js hj d

/-- Empty reserved processors contribute exactly one. Filling out the public processor
allocation therefore preserves every completed private path and its multiplicity. -/
theorem reserved_chunk_count (w n ticks : ℕ) (hn : 4096 ≤ n) {B : Basis} {r : ℕ}
    (p : List (Instruction B r)) (qs : List ℕ) (s : Registers r) (m : ℕ → ℕ) (z : Report)
    (js : List (List Bool)) (h : verify w n.sqrt p qs s m = some (z, js))
    (d : MultiTapeTM.Universal.Desc) :
    ((reservedStream w n ticks js).map (chunkCount n d)).prod =
      (js.map fun j => count (accepting (MultiTapeTM.Universal.Signed.move d
        (j.map MultiTapeTM.Universal.eBit))) (n ^ 20)
          (MultiTapeTM.Universal.Signed.initial d)).prod := by
  exact reserved_count_of_lengths w n ticks hn js (verify_cost _ _ _ _ _ _ _ _ h).2 d

end Cslib.WordRAM.RegisterTrace.Jobs
