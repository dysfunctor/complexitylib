/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ChunkReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Tactic.Degree
import all CslibFrontier.Computability.WordRAM.Trace.ChunkReplay

/-!
# Attaching prospective private words to parsed jobs

The native scan consumes one full indexed word per parsed job and rejects any missing
bits or nonzero suffix. The encoding charges each copied record and bounds the total
intermediate size linearly in the framed jobs and raw witness. Summing over a fixed
rectangular witness gives each successful private completion one extension.

## Main definitions

* `attachRawWitnesses`: attach job words from a raw chronological stream.
* `acceptRawReplay`: decode a public chunk and check its rectangular witness.

## Main results

* `attachRawWitnesses_degree`: a native cubic-time attachment machine.
* `sum_attachRawWitnesses`: the exact unpadding identity.
* `chunkCount_eq_sum_acceptRawReplay`: a single raw witness sum for every private chunk.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Turing.MultiTapeTM.Universal.Signed

/-- The per-job clock, parsed jobs, and raw word supplied by the binary witness scanner. -/
structure WitnessArgs where
  /-- Number of indexed bits to consume per issued job. -/
  clock : ℕ
  /-- Parsed job input tape for each occurrence. -/
  jobs : List (List Bool)
  /-- Raw chronological witness bits including unused slots. -/
  bits : List Bool

/-- Unary witness width, framed list of jobs, then the raw witness word. -/
enc_structure eWitnessArgs : WitnessArgs where
  clock : encUnary, jobs : (encList encBits), bits : encBits

private structure PairCursor where
  bits : List Bool
  paired : List (List ℕ × List Bool)

private enc_structure ePairCursor : PairCursor where
  bits : encBits, paired : eReplayJobs

private def pairNext (t : ℕ) (z : Option PairCursor) (job : List Bool) : Option PairCursor :=
  z.bind fun o =>
    if t ≤ o.bits.length then
      some ⟨o.bits.drop t, o.paired ++ [(job.map eBit, o.bits.take t)]⟩
    else none

private def pairFinish (z : Option PairCursor) : Option (List (List ℕ × List Bool)) :=
  z.bind fun o => if o.bits.all (!·) then some o.paired else none

/-- Pair each parsed job with its own indexed word and require zero unused witness bits. -/
def attachRawWitnesses (p : WitnessArgs) : Option (List (List ℕ × List Bool)) :=
  pairFinish (p.jobs.foldl (pairNext p.clock) (some ⟨p.bits, []⟩))

/-- A rectangular array of witnesses, written by job and then by chronological bit index. -/
def witnessBits {t j : ℕ} (w : Fin j → Fin t → Bool) : List Bool :=
  (List.ofFn (fun i => List.ofFn (w i))).flatten

private theorem pairFinish_witnessBits (js : List (List Bool)) {t : ℕ}
    (words : Fin js.length → Fin t → Bool) (suffix : List Bool)
    (init : List (List ℕ × List Bool)) :
    pairFinish (js.foldl (pairNext t) (some ⟨witnessBits words ++ suffix, init⟩)) =
      if suffix.all (!·) then some (init ++ attachReplayWords js words) else none := by
  induction js generalizing init with
  | nil => simp [witnessBits, attachReplayWords, pairFinish]
  | cons job jobs ih =>
    have hbits : witnessBits words =
        List.ofFn (words 0) ++ witnessBits (Fin.tail words) := by
      simp only [witnessBits, List.ofFn_succ, List.flatten_cons, Fin.tail]
    have hpair : attachReplayWords (job :: jobs) words =
        (job.map eBit, List.ofFn (words 0)) :: attachReplayWords jobs (Fin.tail words) := by
      simp only [attachReplayWords, List.ofFn_succ, List.get_cons_zero, Fin.tail]
      rfl
    rw [List.foldl_cons, hbits, List.append_assoc, pairNext, Option.bind_some]
    have hw : t ≤ (List.ofFn (words 0) ++ (witnessBits (Fin.tail words) ++ suffix)).length := by
      simp only [List.length_append, List.length_ofFn]
      omega
    simp only [ite_eq_left hw, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
    rw [ih, hpair]
    simp only [List.append_assoc, List.singleton_append]

/-- Concatenating the job words followed by zero padding gives exactly the shaped witness.
A nonzero bit in the unused suffix rejects the entire input. -/
theorem attachRawWitnesses_witnessBits (js : List (List Bool)) {t : ℕ}
    (words : Fin js.length → Fin t → Bool) (suffix : List Bool) :
    attachRawWitnesses ⟨t, js, witnessBits words ++ suffix⟩ =
      if suffix.all (!·) then some (attachReplayWords js words) else none := by
  simpa only [attachRawWitnesses, List.nil_append] using pairFinish_witnessBits js words suffix []

private theorem mapEBit_degree :
    ComputableInDegree (List.map eBit) encBits (encList encUnary) 2 1 := by
  have h := ComputableInDegree.mapWith
    (ComputableInDegree.of_finite (encIn := encProd encUnit encBool) (encMid := encUnary)
      (fun p : Unit × Bool => eBit p.2))
    ((ComputableInDegree.const (encIn := encBits) (encMid := encUnit) ()).mono
      (d' := 1) (e' := 1)) ComputableInDegree.bitsToList
  exact h

private abbrev PairStep := (ℕ × Option PairCursor) × List Bool
private abbrev ePairStep : PairStep ↪ List Bool :=
  encProd (encProd encUnary (encOption ePairCursor)) encBits

private theorem pairNext_degree :
    ComputableInDegree (fun q : PairStep => pairNext q.1.1 q.1.2 q.2)
      ePairStep (encOption ePairCursor) 2 1 := by
  have hclock : ComputableInDegree (fun q : PairStep => q.1.1) ePairStep encUnary 1 1 := by degree
  have harg : ComputableInDegree (fun q : PairStep => q.1.2) ePairStep (encOption ePairCursor)
      1 1 := by degree
  have hjob : ComputableInDegree (fun q : PairStep => q.2) ePairStep encBits 1 1 := by degree
  have hcur := (ComputableInDegree.optionGetD ePairCursor ⟨[], []⟩).comp harg
  have hb : ComputableInDegree PairCursor.bits ePairCursor encBits 1 1 := by degree
  have hp : ComputableInDegree PairCursor.paired ePairCursor eReplayJobs 1 1 := by degree
  have hw := hb.comp hcur
  have htail := ComputableInDegree.bitsDrop.comp (hw.prod hclock)
  have hcut := ComputableInDegree.bitsTake.comp (hw.prod hclock)
  have hadd := (ComputableInDegree.snoc eReplayArgs).comp
    ((hp.comp hcur).prod ((mapEBit_degree.comp hjob).prod
      (ComputableInDegree.bitsToList.comp hcut)))
  have hsome : ComputableInDegree some ePairCursor (encOption ePairCursor) 1 1 :=
    ComputableInDegree.optionSome
  have hnext : ComputableInDegree (fun q : PairStep =>
      let z := q.1.2.getD ⟨[], []⟩
      some (PairCursor.mk (z.bits.drop q.1.1) (z.paired ++ [(q.2.map eBit, z.bits.take q.1.1)])))
      ePairStep (encOption ePairCursor) 2 1 :=
    (hsome.comp ((htail.prod hadd).of_enc_eq fun _ => rfl)).mono (by decide) (by decide)
  have hlen := ComputableInO.lengthUnary.computableInDegree DegreeBounded.self
    DegreeBounded.self (show 1 ≤ 1 from le_rfl)
  have hle := ComputableInO.unaryLe.computableInDegree
    (⟨1, fun _ => by simp⟩) (DegreeBounded.self.add_const 1) (show 1 ≤ 2 by decide)
  have hfit := hle.comp (hclock.prod (hlen.comp hw))
  have hbad := ComputableInDegree.const (encIn := ePairStep)
    (encMid := encOption ePairCursor) none
  have h := ComputableInDegree.ite_le hfit hnext hbad (d := 2) (e := 1)
    (by decide) (by decide)
  refine (ComputableInDegree.ite_le ((ComputableInDegree.isSome ePairCursor).comp harg)
    h hbad (by decide) (by decide)).of_enc_eq fun q => ?_
  obtain ⟨⟨t, o⟩, j⟩ := q
  cases o with
  | none => rfl
  | some o =>
    simp only [Function.comp_apply, Option.isSome_some, ite_true,
      Option.getD_some, decide_eq_true_eq, pairNext, Option.bind_some]

private def pairingSize : Option PairCursor → ℕ
  | none => 0
  | some c => 6 * c.bits.length + (eReplayJobs c.paired).length

private theorem encode_pairCursor_le (z : Option PairCursor) :
    ((encOption ePairCursor) z).length ≤ pairingSize z + 2 := by
  cases z with
  | none => decide
  | some z =>
    simp only [pairingSize, encOption_some, ePairCursor_apply, encBits_apply, List.length_cons,
      length_encProd]
    omega

private theorem pairNext_size_le (t : ℕ) (z : Option PairCursor) (job : List Bool) :
    pairingSize (pairNext t z job) ≤ pairingSize z + 6 * (2 * job.length + 1) := by
  cases z with
  | none => simp [pairNext, pairingSize]
  | some z =>
    simp only [pairNext, Option.bind_some]
    by_cases h : t ≤ z.bits.length
    · simp only [ite_eq_left h, pairingSize, eReplayJobs, encList_append, encList_cons,
        encList_nil, List.append_nil, List.length_append, length_delimit, eReplayArgs,
        length_encProd, List.length_drop]
      have hjob := length_encList_map_eBit_le job
      have hword := length_encList_le encBool (z.bits.take t) (b := 1)
        (fun s _ => by simp only [encBool_apply, List.length_singleton, le_rfl])
      rw [List.length_take, Nat.min_eq_left h] at hword
      omega
    · simp only [ite_eq_right h, pairingSize, Nat.zero_le]

private theorem fold_pairNext_size_le (t : ℕ) (z : Option PairCursor) (js : List (List Bool)) :
    pairingSize (js.foldl (pairNext t) z) ≤ pairingSize z + 6 * ((encList encBits) js).length := by
  induction js generalizing z with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons]
    have h := ih (pairNext t z j)
    have hj := pairNext_size_le t z j
    simp only [encList_cons, encBits_apply, List.length_append, length_delimit]
    omega

private def beginPairing (p : WitnessArgs) : Option PairCursor := some ⟨p.bits, []⟩

private theorem beginPairing_degree :
    ComputableInDegree beginPairing eWitnessArgs (encOption ePairCursor) 1 1 := by
  have hb : ComputableInDegree WitnessArgs.bits eWitnessArgs encBits 1 1 := by degree
  have hj := ComputableInDegree.const (encIn := eWitnessArgs) (encMid := eReplayJobs) []
  have hc : ComputableInDegree (fun q : WitnessArgs => PairCursor.mk q.bits [])
      eWitnessArgs ePairCursor 1 1 := (hb.prod hj).of_enc_eq fun _ => rfl
  exact (ComputableInDegree.optionSome (enc₁ := ePairCursor)
    (enc := encOption ePairCursor)).comp hc

private def collectPairs (a : WitnessArgs) : Option PairCursor :=
  a.jobs.foldl (pairNext a.clock) (beginPairing a)

private theorem collectPairs_degree :
    ComputableInDegree collectPairs eWitnessArgs (encOption ePairCursor) 3 1 := by
  let size (a : WitnessArgs) := (eWitnessArgs a).length
  let B (a : WitnessArgs) := 6 * (size a + 1)
  let R (a : WitnessArgs) := (32 * (size a + 1)) ^ 2
  have hw : ComputableInDegree WitnessArgs.clock eWitnessArgs encUnary 1 1 := by degree
  have hj : ComputableInDegree WitnessArgs.jobs eWitnessArgs (encList encBits) 1 1 := by degree
  have hspan (a : WitnessArgs) :
      a.clock + ((encList encBits) a.jobs).length + a.bits.length + 2 ≤ size a := by
    simp only [size, eWitnessArgs_apply, length_encProd, encUnary_apply, encBits_apply,
      List.length_replicate]
    omega
  have hstate (a : WitnessArgs) (i : ℕ) :
      ((encOption ePairCursor) ((a.jobs.take i).foldl (pairNext a.clock)
        (beginPairing a))).length ≤ B a := by
    have h := fold_pairNext_size_le a.clock (beginPairing a) (a.jobs.take i)
    have he := encode_pairCursor_le ((a.jobs.take i).foldl (pairNext a.clock) (beginPairing a))
    have hsub := length_encList_take_le encBits a.jobs i
    have hf := hspan a
    have hi : pairingSize (beginPairing a) = 6 * a.bits.length := by
      simp [beginPairing, pairingSize, eReplayJobs]
    rw [hi] at h
    dsimp only [B]
    omega
  have hround (a : WitnessArgs) (i : ℕ) (hi : i < a.jobs.length) :
      ((ePairStep ((a.clock, (a.jobs.take i).foldl (pairNext a.clock) (beginPairing a)),
        a.jobs[i])).length + 1) ^ 2 ≤ R a := by
    apply Nat.pow_le_pow_left _ 2
    have hs := hstate a i
    have hl := length_le_encList_of_mem encBits (List.getElem_mem hi)
    have h := hspan a
    simp only [ePairStep, length_encProd, encUnary_apply, encBits_apply, List.length_replicate,
      B] at *
    omega
  have h := ComputableInO.foldlWith hw.inO_one hj.inO_one beginPairing_degree.inO_one
    pairNext_degree.inO (R := R) (Q := R) (B := B) hround hround (fun a i _ => hstate a i)
  have hClock : DegreeBounded size (fun a => (encUnary a.clock).length) 1 := by
    apply DegreeBounded.self.mono
    intro a
    have := hspan a
    simp only [encUnary_apply, List.length_replicate]
    omega
  have hList : DegreeBounded size (fun a => ((encList encBits) a.jobs).length) 1 :=
    DegreeBounded.self.mono fun a => by have := hspan a; omega
  have hCount : DegreeBounded size (fun a => a.jobs.length) 1 :=
    hList.mono fun a => length_le_length_encList encBits a.jobs
  have hB : DegreeBounded size B 1 := ⟨6, fun a => by simp [B]⟩
  have hR : DegreeBounded size R 2 := ⟨32 ^ 2, fun a => by simp [R, Nat.mul_pow]⟩
  have hin := ((DegreeBounded.self.add DegreeBounded.self).add
    (DegreeBounded.self : DegreeBounded size size 1))
  have hloop := ((hR.add (hB.mono_deg (by decide))).add (hClock.mono_deg (by decide))).add
    (hList.mono_deg (by decide))
  have ht := (hin.mono_deg (show 1 ≤ 3 by decide)).add ((hCount.add_const 1).mul hloop)
  have hs := (hin.mono_deg (show 1 ≤ 2 by decide)).add hloop
  have hcert := h.computableInDegree (by simpa only [size] using ht)
    (by simpa only [size, Nat.add_assoc] using hs) (show 2 ≤ 3 by decide)
  refine ⟨hcert.1, 6, fun a => ?_⟩
  simpa only [B, pow_one, collectPairs, List.take_length] using hstate a a.jobs.length

private theorem allZero_degree :
    ComputableInDegree (fun bits : List Bool => bits.all (!·)) encBits encBool 1 0 := by
  have hfold (bits : List Bool) (b : Bool) :
      bits.foldl (fun b u => b && !u) b = (b && bits.all (!·)) := by
    induction bits generalizing b with
    | nil => simp
    | cons u us ih => simp [ih, Bool.and_assoc]
  have h := (ComputableInO.foldl_bits_finite encBool (fun b u => b && !u) true).computableInDegree
    (DegreeBounded.self : DegreeBounded List.length List.length 1)
    (DegreeBounded.const (d := 0) 0) (by decide)
  exact h.of_enc_eq fun bits => by rw [hfold, Bool.true_and]

/-- A framed optional batch with one job and witness word per occurrence. -/
abbrev eAttachedWitnesses : Option (List (List ℕ × List Bool)) ↪ List Bool :=
  encOption eReplayJobs

private theorem pairFinish_degree :
    ComputableInDegree pairFinish (encOption ePairCursor) eAttachedWitnesses 1 1 := by
  have hraw : ComputableInDegree PairCursor.bits ePairCursor encBits 1 1 := by degree
  have hlist : ComputableInDegree PairCursor.paired ePairCursor eReplayJobs 1 1 := by degree
  have hdata := ComputableInDegree.optionGetD ePairCursor ⟨[], []⟩
  have hzero := allZero_degree.comp (hraw.comp hdata)
  have hsome : ComputableInDegree some eReplayJobs eAttachedWitnesses 1 1 :=
    ComputableInDegree.optionSome
  have hres := hsome.comp (hlist.comp hdata)
  have hnone := ComputableInDegree.const (encIn := encOption ePairCursor)
    (encMid := eAttachedWitnesses) none
  have h := ComputableInDegree.ite_le hzero hres hnone (d := 1) (e := 1) (by decide) (by decide)
  refine (ComputableInDegree.ite_le (ComputableInDegree.isSome ePairCursor)
    h hnone (by decide) (by decide)).of_enc_eq fun p => ?_
  cases p <;> rfl

/-- A fixed native multitape machine attaches the indexed words in cubic time with linear
encoded output size. It also checks the capacity and canonical zero suffix. -/
theorem attachRawWitnesses_degree :
    ComputableInDegree attachRawWitnesses eWitnessArgs eAttachedWitnesses 3 1 :=
  (pairFinish_degree.comp collectPairs_degree).mono (by decide) (by decide)

private theorem allZeroWitness_iff {n : ℕ} (v : BitString n) :
    (List.ofFn v).all (!·) = true ↔ v = fun _ => false := by
  constructor
  · intro h
    funext i
    have hi := List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    simpa using hi
  · rintro rfl
    simp

/-- On a fixed reservation, the unused bits of the rectangular witness contribute one
extension to each successful set of replay words. -/
theorem sum_attachRawWitnesses (d : Desc) (js : List (List Bool)) (m t : ℕ)
    (hm : js.length ≤ m) :
    (∑ v : BitString (m * t),
        if (attachRawWitnesses ⟨t, js, List.ofFn v⟩).any (checkReplayJobs d) then (1 : ℤ) else 0) =
      ∑ words : Fin js.length → Fin t → Bool,
        if checkReplayJobs d (attachReplayWords js words) then (1 : ℤ) else 0 := by
  classical
  let k := (m - js.length) * t
  have he : m * t = js.length * t + k := by
    rw [show k = (m - js.length) * t from rfl, ← Nat.add_mul, Nat.add_sub_of_le hm]
  let score (v : List Bool) : ℤ :=
    if (attachRawWitnesses ⟨t, js, v⟩).any (checkReplayJobs d) then 1 else 0
  change (∑ v : BitString (m * t), score (List.ofFn v)) = _
  conv_lhs => rw [he]
  rw [BitString.sum_ofFn_append (js.length * t) k score, ← BitString.blocksEquiv.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro words _
  have hsum : (∑ v : BitString k, if v = fun _ => false then (1 : ℤ) else 0) = 1 := by simp
  rw [← mul_one (if checkReplayJobs d (attachReplayWords js words) then (1 : ℤ) else 0), ← hsum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have hwords : List.ofFn (BitString.blocksEquiv.symm words) = witnessBits words :=
    BitString.ofFn_blocksEquiv_symm words
  dsimp only [score]
  rw [hwords, attachRawWitnesses_witnessBits]
  by_cases h : v = fun _ => false
  · rw [ite_eq_left ((allZeroWitness_iff v).mpr h), ite_eq_left h]
    simp
  · rw [ite_eq_right (fun hn => h ((allZeroWitness_iff v).mp hn)), ite_eq_right h]
    simp

/-- Split a sufficiently long word into its indexed job words and its unused suffix. -/
theorem exists_witnessBits_append (js : List (List Bool)) (t : ℕ) (bits : List Bool)
    (hb : js.length * t ≤ bits.length) :
    ∃ (words : Fin js.length → Fin t → Bool) (suffix : List Bool),
      bits = witnessBits words ++ suffix := by
  let k := bits.length - js.length * t
  have he : js.length * t + k = bits.length := Nat.add_sub_of_le hb
  let v (i : Fin (js.length * t + k)) : Bool := bits.get (Fin.cast he i)
  have hv : List.ofFn v = bits := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using he
    · intro i hi h'i
      simp [v]
  let z := (Fin.appendEquiv (js.length * t) k).symm v
  have hz : Fin.append z.1 z.2 = v := (Fin.appendEquiv (js.length * t) k).apply_symm_apply v
  let words := BitString.blocksEquiv z.1
  have hw : BitString.blocksEquiv.symm words = z.1 := BitString.blocksEquiv.symm_apply_apply _
  refine ⟨words, List.ofFn z.2, ?_⟩
  rw [← hv, ← hz, List.ofFn_fin_append, ← hw, BitString.ofFn_blocksEquiv_symm]
  rfl

/-- Read a raw chunk and its raw witness word, and accept exactly when the resulting batch
is well formed and every private job accepts. -/
def acceptRawReplay (d : Desc) (width cap fuel clock : ℕ) (bits word : List Bool) : Bool :=
  (readChunk width cap fuel bits).any fun js =>
    (attachRawWitnesses ⟨clock, js, word⟩).any (checkReplayJobs d)

/-- A single rectangular witness of `n ^ 21` bits gives the exact completion count of a raw chunk.
Unused words and padding never multiply the count. -/
theorem chunkCount_eq_sum_acceptRawReplay (d : Desc) (n : ℕ) (hn : 2 ≤ n) (bits : List Bool) :
    chunkCount n d bits =
      ∑ v : BitString (n ^ 21),
        if acceptRawReplay d (headerWidth n) n.sqrt (n / 8) (n ^ 20) bits (List.ofFn v)
        then (1 : ℤ) else 0 := by
  rw [chunkCount_eq_sum_checkReplayJobs d n hn bits]
  cases h : readChunk (headerWidth n) n.sqrt (n / 8) bits with
  | none => simp [acceptRawReplay, h]
  | some js =>
    have hj := (readChunk_bounds h).1
    have hmul : n ^ 21 = n * n ^ 20 := pow_succ' n 20
    conv_rhs => rw [hmul]
    simpa only [acceptRawReplay, h, Option.any_some, Option.elim_some] using
      (sum_attachRawWitnesses d js n (n ^ 20) (by omega)).symm

end Cslib.WordRAM.RegisterTrace.Jobs
