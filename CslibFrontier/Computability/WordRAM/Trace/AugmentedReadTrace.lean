/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.StreamReadback
import all CslibFrontier.Computability.WordRAM.Trace.StreamReadback
import Mathlib.Data.Nat.Bitwise

/-!
# Fixed read slots in a public memory trace

A single memory checker consumes the chronological probes of the original run and
the final reads of its reserved output cells. The appended read values are individual
Boolean wires, which can be connected directly to the private processor inputs.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  wiring the smaller clock][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs

open Circuits Circuits.Boolean Probe BitString

/-- A final pass of read claims succeeds precisely when all claims match the
memory left by the preceding chronological replay. -/
theorem replay_stream_reads_iff {n base : ℕ} (ys : BitString n) (mem : ℕ → ℕ) :
    (replayMemory (streamPass false base ys) mem).isSome ↔
      ∀ i : Fin n, mem (base + i) = (ys i).toNat := by
  induction n generalizing base with
  | zero => simp [pass_nil, replayMemory]
  | succ n ih =>
    simp only [pass_succ, Bool.false_eq_true, ↓reduceIte, replayMemory]
    by_cases hb : mem base = (ys 0).toNat
    · simp only [ite_eq_left hb, ih]
      constructor
      · intro ht i
        obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
        · simpa using hb
        · simpa [Fin.tail, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ht j
      · intro hs j
        simpa [Fin.tail, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hs j.succ
    · simp only [ite_eq_right hb, Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun hs => hb (by simpa using hs 0)

private def readRowPins {a w u n : ℕ} (addr : Fin n → Fin (2 ^ a)) (i : Fin n) :
    Fin ((a + (w + 1)) + 1) → Fin (u * ((a + (w + 1)) + 1) + n) ⊕ Bool :=
  Fin.cons (.inr false) (Fin.append (fun j => .inr (highBits a (addr i) j))
    (fun j => if j = Fin.last w then .inl (Fin.natAdd _ i) else .inr false))

private def readTracePins {a w u n : ℕ} (addr : Fin n → Fin (2 ^ a)) :
    Fin ((u + n) * ((a + (w + 1)) + 1)) → Fin (u * ((a + (w + 1)) + 1) + n) ⊕ Bool :=
  BitString.blocksEquiv.symm
    (Fin.append (fun i j => .inl (Fin.castAdd n (finProdFinEquiv (i, j))))
      (readRowPins addr))

/-- Keep the writer's chronological probes, append one read at each reserved address,
and test the entire sequence from the same fixed advice memory. The last inputs
claim the individual bits delivered to the private processors. -/
def augmentedReadCheck (a w u n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1))))
    (addr : Fin n → Fin (2 ^ a)) : Circuit signature (u * ((a + (w + 1)) + 1) + n) 1 :=
  (adviceTraceCheck a (w + 1) (u + n) advice).comp
    (substituteCircuit (readTracePins addr))

private theorem readHigh_eq_bit {w : ℕ} (b : Bool) :
    (readHigh (fun j : Fin (w + 1) => if j = Fin.last w then b else false) : ℕ) = b.toNat := by
  have h : b.toNat < 2 ^ (w + 1) := by
    cases b
    · exact Nat.two_pow_pos (w + 1)
    · change 1 < 2 ^ (w + 1)
      rw [pow_succ]
      have hw := Nat.two_pow_pos w
      omega
  let v : Fin (2 ^ (w + 1)) := ⟨b.toNat, h⟩
  have hv : (fun j : Fin (w + 1) => if j = Fin.last w then b else false) = highBits _ v := by
    funext j
    change (if j = Fin.last w then b else false) = highBits _ b.toNat j
    rw [highBits_apply_testBit h]
    by_cases hj : j = Fin.last w
    · subst j
      cases b <;> simp [Bool.toNat, Fin.rev]
    · have hj' : (j.rev : ℕ) ≠ 0 := by
        intro hz
        apply hj
        apply Fin.ext
        simp only [Fin.rev, Fin.val_last] at hz ⊢
        omega
      have hpos : 0 < (j.rev : ℕ) := Nat.pos_of_ne_zero hj'
      cases b
      · simp [hj, Bool.toNat]
      · rw [ite_eq_right hj]
        apply Eq.symm
        have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ (j.rev : ℕ) by omega)
        exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) hpow)
  rw [hv, readHigh_highBits]

private theorem readRow_value {a w u n : ℕ} (addr : Fin n → Fin (2 ^ a))
    (i : Fin n) (x : BitString (u * ((a + (w + 1)) + 1) + n)) :
    Probe.readProbe a (w + 1) (substitute (readRowPins addr i) x) =
      .read (addr i) (x (Fin.natAdd _ i)).toNat := by
  have ha : (readHigh (highBits a (addr i)) : ℕ) = addr i :=
    congrArg Fin.val (readHigh_highBits (addr i))
  have hb : (fun j => Sum.elim x id
      (if j = Fin.last w then .inl (Fin.natAdd _ i) else .inr false)) =
      fun j => if j = Fin.last w then x (Fin.natAdd _ i) else false := by
    funext j
    split <;> rfl
  simp only [Probe.readProbe, substitute, readRowPins, Fin.cons_zero, Fin.cons_succ,
    Fin.append_left, Fin.append_right, Sum.elim_inr, id_eq, Bool.false_eq_true, ↓reduceIte, ha]
  rw [hb, readHigh_eq_bit]

private theorem readTrace_probes {a w u n : ℕ} (base : ℕ) (hfit : base + n ≤ 2 ^ a)
    (xs : BitString (u * ((a + (w + 1)) + 1))) (ys : BitString n) :
    let addr (i : Fin n) : Fin (2 ^ a) := ⟨base + i, by have := i.isLt; omega⟩
    List.ofFn (Probe.readProbe a (w + 1) ∘ BitString.block
        (substitute (readTracePins addr) (Fin.append xs ys))) =
      List.ofFn (Probe.readProbe a (w + 1) ∘ BitString.block xs) ++ streamPass false base ys := by
  intro addr
  rw [streamPass, ← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.append_left]
    apply congrArg (Probe.readProbe a (w + 1))
    funext k
    simp only [BitString.block, substitute, readTracePins, BitString.blocksEquiv_symm_apply,
      Equiv.symm_apply_apply, Fin.append_left, Sum.elim_inl]
  · rw [Function.comp_apply, Fin.append_right]
    have hrow :
        BitString.block (substitute (readTracePins addr) (Fin.append xs ys)) (Fin.natAdd u j) =
          substitute (readRowPins (u := u) (w := w) addr j) (Fin.append xs ys) := by
      funext k
      simp only [BitString.block, substitute, readTracePins, BitString.blocksEquiv_symm_apply,
        Equiv.symm_apply_apply, Fin.append_right]
    rw [hrow, readRow_value, Fin.append_right]
    rfl

private theorem eval_augmentedReadCheck_of_replay {a w u n base : ℕ}
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (hfit : base + n ≤ 2 ^ a)
    (xs : BitString (u * ((a + (w + 1)) + 1))) (ys : BitString n) :
    let addr (i : Fin n) : Fin (2 ^ a) := ⟨base + i, by have := i.isLt; omega⟩
    (augmentedReadCheck a w u n advice addr).eval interpretation (Fin.append xs ys) 0 = true ↔
      ∃ mem, replayMemory (List.ofFn (Probe.readProbe a (w + 1) ∘ BitString.block xs))
        (adviceMemory advice) = some mem ∧ ∀ i : Fin n, mem (base + i) = (ys i).toNat := by
  simp only [augmentedReadCheck, Circuit.eval_comp, eval_substituteCircuit, eval_adviceTraceCheck]
  rw [readTrace_probes base hfit, replayMemory_append]
  cases h : replayMemory (List.ofFn (Probe.readProbe a (w + 1) ∘ BitString.block xs))
      (adviceMemory advice) with
  | none => simp
  | some mem => simp [replay_stream_reads_iff]

/-- The final read slots are checked against the memory obtained from the actual
probe wires. The theorem makes no assumption on how the prefix writes were produced. -/
theorem eval_augmentedReadCheck {a w u n base : ℕ}
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (hfit : base + n ≤ 2 ^ a)
    (xs : BitString (u * ((a + (w + 1)) + 1))) (ys : BitString n) (mem : ℕ → ℕ)
    (hmem : replayMemory (List.ofFn (Probe.readProbe a (w + 1) ∘ BitString.block xs))
      (adviceMemory advice) = some mem) :
    let addr (i : Fin n) : Fin (2 ^ a) := ⟨base + i, by have := i.isLt; omega⟩
    (augmentedReadCheck a w u n advice addr).eval interpretation (Fin.append xs ys) 0 = true ↔
      ∀ i : Fin n, mem (base + i) = (ys i).toNat := by
  intro addr
  have h := eval_augmentedReadCheck_of_replay advice hfit xs ys
  dsimp only at h
  rw [h, hmem]
  simp

/-- Fixed addresses and Boolean output claims add only the two shared constants to
the single memory checker for the longer chronological trace. -/
theorem size_augmentedReadCheck (a w u n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (addr : Fin n → Fin (2 ^ a)) :
    (augmentedReadCheck a w u n advice addr).size =
      (traceCheck (Nat.clog 2 (advice.length + (u + n))) a (w + 1)).size + 4 := by
  rw [augmentedReadCheck, Circuit.size_comp, size_adviceTraceCheck, size_substituteCircuit]
  omega

open Circuits.Frontier

/-- The fixed read slot graph contributes exactly the private processor weight at the
actual final bits, with multiplicity one, for every replayable chronological prefix. -/
theorem exists_augmentedRead_network (R : Type*) [CommSemiring R] (a w u n base : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (hfit : base + n ≤ 2 ^ a) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (N : OpenBitNetwork R (Fin (u * ((a + (w + 1)) + 1) + n)) V E),
      N.Trivalent ∧
      N.volume ≤ 2 * (u * ((a + (w + 1)) + 1) + n) +
        8 * (traceCheck (Nat.clog 2 (advice.length + (u + n))) a (w + 1)).size + 37 ∧
      (∀ v a x, N.tensor v a x = 0 ∨ N.tensor v a x = 1) ∧
      ∀ (xs : BitString (u * ((a + (w + 1)) + 1))) (ys : BitString n) (mem : ℕ → ℕ),
        replayMemory (List.ofFn (Probe.readProbe a (w + 1) ∘ BitString.block xs))
          (adviceMemory advice) = some mem →
        (∀ i : Fin n, mem (base + i) = (ys i).toNat) →
        ∀ f : BitString n → R, (∑ bs, N.contraction (Fin.append xs bs) * f bs) = f ys := by
  classical
  let addr (i : Fin n) : Fin (2 ^ a) := ⟨base + i, by have := i.isLt; omega⟩
  let circuit := augmentedReadCheck a w u n advice addr
  obtain ⟨V, E, _, _, _, N, ht, hvol, hbool, he⟩ :=
    Compiler.exists_trivalent_openBitNetwork_indicators circuit interpretation R
      circuit.fanInAtMost_two
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, N, ht, ?_, hbool, ?_⟩
  · rw [size_augmentedReadCheck] at hvol
    omega
  · intro xs ys mem hmem hbits f
    have ha (bs : BitString n) :
        circuit.eval interpretation (Fin.append xs bs) 0 = true ↔ ys = bs := by
      have h := eval_augmentedReadCheck advice hfit xs bs mem hmem
      dsimp only at h
      change (augmentedReadCheck a w u n advice addr).eval interpretation
        (Fin.append xs bs) 0 = true ↔ ys = bs
      rw [h]
      constructor
      · intro hb
        funext i
        have hi := (hbits i).symm.trans (hb i)
        cases hleft : ys i <;> cases hright : bs i <;> simp [hleft, hright] at hi ⊢
      · rintro rfl
        exact hbits
    simp only [he, ha]
    simp

end Cslib.WordRAM.RegisterTrace.Jobs
