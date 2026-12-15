/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.JobChunks
public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords

/-!
# Final reads of the fixed public job stream

In the separate stream address space, the public trace writes its output bits in
order and finally reads every reserved cell. A fixed Boolean circuit on the two
bit vectors evaluates the memory check with those actual read and write probes.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  wiring the smaller clock][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Circuits Circuits.Boolean Probe BitonicSort BitString

/-- One ordered pass of reads or writes through the separate public stream address space. -/
def streamPass (write : Bool) (base : ℕ) {n : ℕ} (xs : BitString n) : List Probe :=
  List.ofFn fun i => if write then .write (base + i) (xs i).toNat else .read (base + i) (xs i).toNat

private theorem pass_nil (write : Bool) (base : ℕ) (xs : BitString 0) :
    streamPass write base xs = [] := rfl

private theorem pass_succ (write : Bool) (base n : ℕ) (xs : BitString (n + 1)) :
    streamPass write base xs =
      (if write then .write base (xs 0).toNat else .read base (xs 0).toNat) ::
        streamPass write (base + 1) (Fin.tail xs) := by
  rw [streamPass, List.ofFn_succ]
  simp only [Fin.val_zero, Nat.add_zero, streamPass]
  congr 2
  funext i
  simp [Fin.tail, Nat.add_left_comm, Nat.add_comm]

private theorem write_pass (n base : ℕ) (xs : BitString n) (m : ℕ → ℕ) :
    ∃ t, replayMemory (streamPass true base xs) m = some t ∧
      (∀ i : Fin n, t (base + i) = (xs i).toNat) ∧ ∀ k < base, t k = m k := by
  induction n generalizing m base with
  | zero => exact ⟨m, rfl, (fun i => i.elim0), fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨t, ht, hval, hprior⟩ := ih (base + 1) (Fin.tail xs)
      (Function.update m base (xs 0).toNat)
    refine ⟨t, ?_, ?_, ?_⟩
    · simpa [pass_succ, replayMemory] using ht
    · intro i
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · simpa using hprior base (by omega)
      · simpa [Fin.tail, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hval j
    · intro k hk
      rw [hprior k (by omega), Function.update_of_ne (by omega)]

private theorem read_pass (n base : ℕ) (xs ys : BitString n) (m : ℕ → ℕ)
    (hmem : ∀ i : Fin n, m (base + i) = (xs i).toNat) :
    replayMemory (streamPass false base ys) m = if xs = ys then some m else none := by
  induction n generalizing base with
  | zero => simp [pass_nil, Subsingleton.elim xs ys, replayMemory]
  | succ n ih =>
    have htail := ih (base + 1) (Fin.tail xs) (Fin.tail ys) (fun i => by
      simpa [Fin.tail, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hmem i.succ)
    have hhead : m base = (xs 0).toNat := by simpa using hmem 0
    have heq : xs = ys ↔ xs 0 = ys 0 ∧ Fin.tail xs = Fin.tail ys := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hh, ht⟩
        funext i
        obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
        · exact hh
        · exact congrFun ht j
    simp only [pass_succ, Bool.false_eq_true, ↓reduceIte, replayMemory, hhead]
    have hbits : (xs 0).toNat = (ys 0).toNat ↔ xs 0 = ys 0 := by
      cases xs 0 <;> cases ys 0 <;> decide
    by_cases hh : xs 0 = ys 0
    · by_cases ht : Fin.tail xs = Fin.tail ys
      · simp only [ite_eq_left (hbits.mpr hh), htail, ite_eq_left ht,
          ite_eq_left (heq.mpr ⟨hh, ht⟩)]
      · simp only [ite_eq_left (hbits.mpr hh), htail, ite_eq_right ht,
          ite_eq_right (fun h => ht (heq.mp h).2)]
    · simp only [ite_eq_right (mt hbits.mp hh), ite_eq_right (fun h => hh (heq.mp h).1)]

/-- The chronological write pass and final read pass succeed exactly when the
private processors receive every bit the public writer produced. -/
theorem replay_final_stream (n base : ℕ) (xs ys : BitString n) (m : ℕ → ℕ) :
    (replayMemory (streamPass true base xs ++ streamPass false base ys) m).isSome = true ↔
      xs = ys := by
  obtain ⟨t, ht, hval, _⟩ := write_pass n base xs m
  simp only [replayMemory_append, ht, Option.bind_some, read_pass _ _ _ _ _ hval]
  split <;> simp_all

private def rowPins {n : ℕ} (write : Bool) (i : Fin n) :
    Fin ((Nat.clog 2 n + 1) + 1) → Fin (n + n) ⊕ Bool :=
  Fin.cons (.inr write) (Fin.append (fun j => .inr (highBits _ i j))
    (fun _ => .inl (if write then Fin.castAdd n i else Fin.natAdd n i)))

private def pins (n : ℕ) : Fin ((n + n) * ((Nat.clog 2 n + 1) + 1)) → Fin (n + n) ⊕ Bool :=
  BitString.blocksEquiv.symm (Fin.append (fun i => rowPins true i)
    (fun i => rowPins false i))

private theorem readHigh_bit (b : Bool) : (readHigh (fun _ : Fin 1 => b) : ℕ) = b.toNat := by
  let v : Fin (2 ^ 1) := ⟨b.toNat, by cases b <;> decide⟩
  have hh : (fun _ : Fin 1 => b) = highBits 1 v := by
    funext i
    rw [highBits_apply_testBit v.isLt]
    fin_cases i; cases b <;> simp [v, Fin.rev]
  rw [hh, readHigh_highBits]

private theorem read_row {n : ℕ} (i : Fin n) (write : Bool) (x : BitString (n + n)) :
    readProbe (Nat.clog 2 n) 1 (substitute (rowPins write i) x) =
      if write then .write i (x (Fin.castAdd n i)).toNat
      else .read i (x (Fin.natAdd n i)).toNat := by
  let a : Fin (2 ^ Nat.clog 2 n) := ⟨i, i.isLt.trans_le (Nat.le_pow_clog (by decide) n)⟩
  have ha : (readHigh (highBits (Nat.clog 2 n) i) : ℕ) = i :=
    congrArg Fin.val (readHigh_highBits a)
  cases write <;> simp only [readProbe, substitute, rowPins, Fin.cons_zero, Fin.cons_succ,
    Fin.append_left, Fin.append_right, Sum.elim_inr, Sum.elim_inl, ↓reduceIte, Bool.false_eq_true,
    id_eq, ha, readHigh_bit]

private theorem live_passes (n : ℕ) (x : BitString (n + n)) :
    List.ofFn (readProbe (Nat.clog 2 n) 1 ∘ BitString.block (substitute (pins n) x)) =
      streamPass true 0 (x ∘ Fin.castAdd n) ++ streamPass false 0 (x ∘ Fin.natAdd n) := by
  have he : readProbe (Nat.clog 2 n) 1 ∘ BitString.block (substitute (pins n) x) =
      Fin.append (fun i => Probe.write i (x (Fin.castAdd n i)).toNat)
        (fun i => Probe.read i (x (Fin.natAdd n i)).toNat) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have hrow : BitString.block (substitute (pins n) x) (Fin.castAdd n j) =
          substitute (rowPins true j) x := by
        funext k
        simp only [BitString.block, substitute, pins, BitString.blocksEquiv_symm_apply,
          Equiv.symm_apply_apply, Fin.append_left]
      simpa only [Function.comp_apply, Fin.append_left, hrow, ite_true] using read_row j true x
    · have hrow : BitString.block (substitute (pins n) x) (Fin.natAdd n j) =
          substitute (rowPins false j) x := by
        funext k
        simp only [BitString.block, substitute, pins, BitString.blocksEquiv_symm_apply,
          Equiv.symm_apply_apply, Fin.append_right]
      simpa only [Function.comp_apply, Fin.append_right, hrow, Bool.false_eq_true, ↓reduceIte] using
        read_row j false x
  simp [he, List.ofFn_fin_append, streamPass]

/-- Final stream readback as a fixed Boolean memory circuit. The first half of the inputs
comes from the public writer and the second half connects to the private processors. -/
def readbackCircuit (n : ℕ) : Circuit signature (n + n) 1 :=
  (adviceTraceCheck (Nat.clog 2 n) 1 (n + n) []).comp (substituteCircuit (pins n))

/-- The compiled chronological memory check constrains precisely equality at every
reserved stream bit, for all assignments of both input halves. -/
theorem eval_readbackCircuit (n : ℕ) (x : BitString (n + n)) :
    (readbackCircuit n).eval interpretation x 0 = true ↔ x ∘ Fin.castAdd n = x ∘ Fin.natAdd n := by
  simp only [readbackCircuit, Circuit.eval_comp, eval_substituteCircuit]
  rw [eval_adviceTraceCheck, live_passes, replay_final_stream]

open Circuits.Frontier

/-- The memory graph for final stream reads has Boolean tables and is trivalent, with four shared
constant gates for the two substitutions into the sorting and adjacency circuit.
Summing over all claimed processor inputs transfers their weight with multiplicity one. -/
theorem exists_readback_network_indicators (R : Type*) [CommSemiring R] (n : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Fin (n + n)) V E), N.Trivalent ∧
      N.volume ≤ 2 * (n + n) + 8 * (traceCheck (Nat.clog 2 (n + n)) (Nat.clog 2 n) 1).size + 37 ∧
      (∀ v a x, N.tensor v a x = 0 ∨ N.tensor v a x = 1) ∧
      ∀ (xs : BitString n) (f : BitString n → R),
        ∑ ys, N.contraction (Fin.append xs ys) * f ys = f xs := by
  classical
  obtain ⟨V, E, _, _, _, N, ht, hvol, hbool, he⟩ :=
    Compiler.exists_trivalent_openBitNetwork_indicators (readbackCircuit n) interpretation R
      (readbackCircuit n).fanInAtMost_two
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, N, ht, ?_, hbool, fun xs f => ?_⟩
  · simp only [readbackCircuit, Circuit.size_comp, size_adviceTraceCheck, size_substituteCircuit,
      List.length_nil] at hvol
    have hd : Nat.clog 2 (0 + (n + n)) = Nat.clog 2 (n + n) := by rw [Nat.zero_add]
    rw [hd] at hvol
    omega
  · have hass (ys : BitString n) :
        (readbackCircuit n).eval interpretation (Fin.append xs ys) 0 = true ↔ xs = ys := by
      simpa only [Function.comp_def, Fin.append_left, Fin.append_right] using
        eval_readbackCircuit n (Fin.append xs ys)
    simp only [he, hass]
    simp

/-- The memory graph for final stream reads is trivalent, with four extra shared
constant gates for the two substitutions into the sorting and adjacency circuit.
Summing over all claimed processor inputs transfers their weight with multiplicity one. -/
theorem exists_readback_network (R : Type*) [CommSemiring R] (n : ℕ) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Fin (n + n)) V E), N.Trivalent ∧
      N.volume ≤ 2 * (n + n) + 8 * (traceCheck (Nat.clog 2 (n + n)) (Nat.clog 2 n) 1).size + 37 ∧
      ∀ (xs : BitString n) (f : BitString n → R),
        ∑ ys, N.contraction (Fin.append xs ys) * f ys = f xs := by
  obtain ⟨V, E, _, _, _, N, htri, hvol, _, hread⟩ := exists_readback_network_indicators R n
  exact ⟨V, E, inferInstance, inferInstance, inferInstance, N, htri, hvol, hread⟩

/-- Split a flat stream into exactly the public number of consecutive fixed-width inputs. -/
def blocks (width : ℕ) : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | k + 1, bs => bs.take width :: blocks width k (bs.drop width)

/-- Each selected block has the requested width when the stream covers all blocks. -/
theorem length_of_mem_blocks {width count : ℕ} {bits : List Bool}
    (hs : count * width ≤ bits.length) {b : List Bool} (hb : b ∈ blocks width count bits) :
    b.length = width := by
  induction count generalizing bits with
  | zero => simp [blocks] at hb
  | succ k ih =>
    rw [Nat.succ_mul] at hs
    simp only [blocks, List.mem_cons] at hb
    rcases hb with rfl | hb
    · have hwidth : width ≤ bits.length := by omega
      simp [List.length_take, Nat.min_eq_left hwidth]
    · exact ih (by simp only [List.length_drop]; omega) hb

private theorem blocks_flatten (width : ℕ) (bs : List (List Bool))
    (h : ∀ b ∈ bs, b.length = width) : blocks width bs.length bs.flatten = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hw := h b (by simp)
    simp [blocks, List.take_left' hw, List.drop_left' hw, ih fun x hx => h x (by simp [hx])]

/-- The public stream writer's bit at a fixed network input position. -/
def writer (w n ticks : ℕ) (js : List (List Bool)) :
    BitString (processorCount w n ticks * (n / 8)) :=
  fun i => ((reservedStream w n ticks js).flatten[i.val]?).getD false

/-- Reading fixed bit blocks from the writer recovers its correctly sized reserved stream. -/
theorem writer_blocks (w n ticks : ℕ) (js : List (List Bool))
    (hs : (reservedStream w n ticks js).length = processorCount w n ticks)
    (hw : ∀ bs ∈ reservedStream w n ticks js, bs.length = n / 8) :
    blocks (n / 8) (processorCount w n ticks) (List.ofFn (writer w n ticks js)) =
      reservedStream w n ticks js := by
  let bs := reservedStream w n ticks js
  have he (xs : List (List Bool)) (hc : ∀ b ∈ xs, b.length = n / 8) :
      xs.flatten.length = xs.length * (n / 8) := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp [hc b (by simp), ih fun x hx => hc x (by simp [hx]), Nat.succ_mul, Nat.add_comm]
  have hlen : bs.flatten.length = processorCount w n ticks * (n / 8) := (he _ hw).trans (by rw [hs])
  have hbits : List.ofFn (writer w n ticks js) = bs.flatten := by
    apply List.ext_getElem (by simpa only [List.length_ofFn] using hlen.symm)
    intro i hi hj
    simp only [List.getElem_ofFn, writer, List.getElem?_eq_getElem hj, Option.getD_some, bs]
  rw [hbits, ← hs]
  exact blocks_flatten _ _ hw

open Turing Turing.SignedReplay Turing.SignedReplay.PrivateBatch

/-- One fixed bounded-volume trivalent readback graph works for all verified public
programs at these bounds. Contracting its final reads against the private processors on
their fixed blocks gives exactly the product of the issued jobs' accepting path counts. -/
theorem exists_short_clock_readback (w n ticks : ℕ) (hn : 4096 ≤ n) (hw : n.sqrt < 2 ^ w) :
    let L := processorCount w n ticks * (n / 8)
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork ℤ (Fin (L + L)) V E), N.Trivalent ∧
      N.volume ≤ 2 * (L + L) + 8 * (traceCheck (Nat.clog 2 (L + L)) (Nat.clog 2 L) 1).size + 37 ∧
      ∀ {B : Basis} {r : ℕ} (p : List (Instruction B r)) (qs : List ℕ) (s : Registers r)
        (m : ℕ → ℕ) (z : Report) (js : List (List Bool)), qs.length = ticks →
        verify w n.sqrt p qs s m = some (z, js) → ∀ d : MultiTapeTM.Universal.Desc,
        ∑ ys : BitString L, N.contraction (Fin.append (writer w n ticks js) ys) *
            ((blocks (n / 8) (processorCount w n ticks) (List.ofFn ys)).map (chunkCount n d)).prod =
          (js.map fun j => count (accepting (MultiTapeTM.Universal.Signed.move d
            (j.map MultiTapeTM.Universal.eBit))) (n ^ 20)
              (MultiTapeTM.Universal.Signed.initial d)).prod := by
  dsimp only
  obtain ⟨V, E, _, _, _, N, ht, hvol, he⟩ :=
    exists_readback_network ℤ (processorCount w n ticks * (n / 8))
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, N, ht, hvol, ?_⟩
  intro B r p qs s m z js hlen h d
  subst ticks
  obtain ⟨hs, hb⟩ := reserved_shape w n hn hw p qs s m z js h
  rw [he (writer w n qs.length js) (fun ys =>
    ((blocks (n / 8) (processorCount w n qs.length) (List.ofFn ys)).map (chunkCount n d)).prod),
    writer_blocks w n qs.length js hs hb]
  exact reserved_chunk_count w n qs.length hn p qs s m z js h d

end Cslib.WordRAM.RegisterTrace.Jobs
