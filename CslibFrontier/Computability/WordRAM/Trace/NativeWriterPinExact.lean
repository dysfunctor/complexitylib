/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeWriterPinQuery
import all CslibFrontier.Computability.WordRAM.Trace.NativeWriterPinQuery
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedReadTrace
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterTrace
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph

/-!
# Exact wire ordinals of the augmented writer's two substitutions
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.WriterPins

open Circuits Circuits.Boolean Probe
open Compiler.EventOutput Compiler.PublicCount

private theorem literalRow {a w inputs : ℕ} (tag : Bool) (addr : Fin (2 ^ a))
    (claim : Fin inputs) (b : Fin ((a + (w + 1)) + 1)) :
    (Fin.cons (α := fun _ => Fin inputs ⊕ Bool) (Sum.inr tag) (Fin.append
      (fun j : Fin a => Sum.inr (BitString.highBits a addr j))
      (fun j : Fin (w + 1) => if j = Fin.last w then Sum.inl claim else Sum.inr false)) b :
      Fin inputs ⊕ Bool).elim Fin.val (fun v => inputs + if v then 1 else 0) =
        if b.val = 0 then inputs + tag.toNat
        else if b.val ≤ a then inputs + (addr.val.testBit (a - b.val)).toNat
        else if b.val + 1 = (a + (w + 1)) + 1 then claim.val
        else inputs := by
  refine Fin.cases (by cases tag <;> simp) (fun i => ?_) b
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have haddr : j.val + 1 ≤ a := j.isLt
    simp only [Fin.cons_succ, Fin.append_left, Fin.val_succ, Fin.val_castAdd, Sum.elim_inr,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, haddr, ite_true,
      BitString.highBits_apply_testBit addr.isLt, Fin.val_rev]
    cases addr.val.testBit (a - (j.val + 1)) <;> rfl
  · have ha : ¬ a + j.val + 1 ≤ a := by omega
    simp only [Fin.cons_succ, Fin.append_right, Fin.val_succ, Fin.val_natAdd,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, ha]
    by_cases hLast : j = Fin.last w
    · subst j
      have hIndex : a + (Fin.last w).val + 1 + 1 = a + (w + 1) + 1 := by
        rw [Fin.val_last]
        omega
      rw [ite_eq_left rfl, Sum.elim_inl, ite_eq_left hIndex]
    · have hNot : a + j.val + 1 + 1 ≠ a + (w + 1) + 1 := by
        intro he
        exact hLast (Fin.ext (by rw [Fin.val_last]; omega))
      rw [ite_eq_right hLast, Sum.elim_inr, ite_eq_right hNot]
      rfl

private theorem flatDiv {B : ℕ} (hB : 0 < B) (q : ℕ) (b : Fin B) :
    (b.val + B * q) / B = q := by
  rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt b.isLt, Nat.zero_add]

private theorem flatMod {B : ℕ} (q : ℕ) (b : Fin B) :
    (b.val + B * q) % B = b.val := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]

/-- The original read-check's exact two-constant input circuit. -/
def readSubstitution {a w u n : ℕ} (addr : Fin n → Fin (2 ^ a)) :
    Circuit signature (u * ((a + (w + 1)) + 1) + n) ((u + n) * ((a + (w + 1)) + 1)) :=
  substituteCircuit (readTracePins (w := w) (u := u) addr)

/-- The original writer-check's exact two-constant input circuit. -/
def commandSubstitution {a w d u n : ℕ} (src : Fin d → Fin (2 ^ a)) :
    Circuit signature (d + (u * ((a + (w + 1)) + 1) + n)) ((d + u) * ((a + (w + 1)) + 1) + n) :=
  substituteCircuit (commandPins (w := w) (u := u) (n := n) src)

/-- The complete read-check keeps its exact serialized input substitution. -/
theorem readSubstitution_comp {a w u n : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1))))
    (addr : Fin n → Fin (2 ^ a)) :
    (adviceTraceCheck a (w + 1) (u + n) advice).comp (readSubstitution (w := w) (u := u) addr) =
      augmentedReadCheck a w u n advice addr := by
  unfold augmentedReadCheck readSubstitution
  rfl

/-- The complete writer-check keeps its exact serialized command substitution. -/
theorem commandSubstitution_comp {a w d u n : ℕ}
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1))))
    (src : Fin d → Fin (2 ^ a)) (dst : Fin n → Fin (2 ^ a)) :
    (augmentedReadCheck a w (d + u) n advice dst).comp
        (commandSubstitution (w := w) (u := u) (n := n) src) =
      augmentedWriterCheck a w d u n advice src dst := by
  unfold augmentedWriterCheck commandSubstitution
  rfl

/-- Each appended physical reader row uses exactly its positional address and bit wire. -/
theorem readWire_exact (w u n base : ℕ) (address : Fin n → Fin (2 ^ ((w + 1) + 1)))
    (hAddr : ∀ j, (address j).val = base + j.val)
    (i : Fin ((u + n) * probeWidth (w + 1))) :
    ((readSubstitution (w := w) (u := u) address).outputs i).toNat =
      (reads (w + 1) u n base).wire i.val := by
  let B := probeWidth (w + 1)
  have hB : 0 < B := by dsimp only [B, probeWidth]; omega
  obtain ⟨⟨r, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [readSubstitution, toNat_outputs_substituteCircuit]
  simp only [readTracePins, BitString.blocksEquiv_symm_apply, Equiv.symm_apply_apply]
  refine Fin.addCases (fun q => ?_) (fun q => ?_) r
  · have hq : b.val + B * q.val < u * B := (finProdFinEquiv (q, b)).isLt
    simp only [Fin.append_left, Sum.elim_inl, Fin.val_castAdd, finProdFinEquiv_apply_val]
    change _ = (reads (w + 1) u n base).wire (b.val + B * q.val)
    rw [Query.wire, show (reads (w + 1) u n base).first = u * B from rfl, ite_eq_left hq]
  · have hFlat : (finProdFinEquiv (Fin.natAdd u q, b)).val =
        u * B + (b.val + B * q.val) := by
      simp only [finProdFinEquiv_apply_val, Fin.val_natAdd]
      ring
    have hEnd : u * B + (b.val + B * q.val) < (u + n) * B := by
      rw [← hFlat]
      exact (finProdFinEquiv (Fin.natAdd u q, b)).isLt
    simp only [Fin.append_right]
    rw [hFlat]
    change ((readRowPins (w := w) (u := u) address q b).elim _ _) = _
    unfold readRowPins
    rw [literalRow, Query.wire]
    change _ = if u * B + (b.val + B * q.val) < u * B then _ else
      if (u + n) * B ≤ u * B + (b.val + B * q.val) then _ else _
    have hFirst : ¬ u * B + (b.val + B * q.val) < u * B :=
      Nat.not_lt_of_ge (Nat.le_add_right _ _)
    rw [ite_eq_right hFirst, ite_eq_right (Nat.not_le_of_gt hEnd)]
    simp only [B, reads, Nat.add_sub_cancel_left, flatDiv hB, flatMod, Query.addressAt,
      Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero, hAddr, Fin.val_natAdd, Bool.toNat_false]

/-- The native command formula names the original input bits and both literal gates. -/
theorem commandWire_exact (r w t u n : ℕ) (h : Fits (w + 1) (writerBase r (w + 1) t))
    (i : Fin (((t * 3 + u) * probeWidth (w + 1)) + n)) :
    ((commandSubstitution (w := w) (u := u) (n := n)
      (writerSource r (w + 1) t h)).outputs i).toNat =
      (commands r (w + 1) t u n).wire i.val := by
  let d := t * 3
  let B := probeWidth (w + 1)
  have hB : 0 < B := by dsimp only [B, probeWidth]; omega
  rw [commandSubstitution, toNat_outputs_substituteCircuit]
  refine Fin.addCases (fun z => ?_) (fun j => ?_) i
  · obtain ⟨⟨row, b⟩, rfl⟩ := finProdFinEquiv.surjective z
    simp only [commandPins, Fin.addCases_left, BitString.blocksEquiv_symm_apply,
      Equiv.symm_apply_apply, Fin.val_castAdd]
    refine Fin.addCases (fun q => ?_) (fun q => ?_) row
    · have hq : b.val + B * q.val < d * B := (finProdFinEquiv (q, b)).isLt
      simp only [Fin.append_left, finProdFinEquiv_apply_val]
      rw [literalRow, Query.wire]
      change _ = if b.val + B * q.val < 0 then _ else
        if d * B ≤ b.val + B * q.val then _ else _
      rw [ite_eq_right (Nat.not_lt_zero _), ite_eq_right (Nat.not_le_of_gt hq)]
      simp only [show (commands r (w + 1) t u n).first = 0 from rfl,
        show (commands r (w + 1) t u n).stride = B from rfl, B, Fin.val_castAdd, Nat.sub_zero,
        flatDiv hB, flatMod, commandAddress_exact r (w + 1) t u n h q]
      simp only [commands, Nat.zero_add]
    · have hFlat : (finProdFinEquiv (Fin.natAdd d q, b)).val =
          d * B + (b.val + B * q.val) := by
        simp only [finProdFinEquiv_apply_val, Fin.val_natAdd]
        ring
      simp only [Fin.append_right, Sum.elim_inl, Fin.val_natAdd, Fin.val_castAdd]
      rw [hFlat, Query.wire]
      change _ = if d * B + (b.val + B * q.val) < 0 then _ else
        if d * B ≤ d * B + (b.val + B * q.val) then _ else _
      rw [ite_eq_right (Nat.not_lt_zero _), ite_eq_left (Nat.le_add_right _ _)]
      change _ = d + (d * B + (b.val + B * q.val) - d * B)
      rw [Nat.add_sub_cancel_left, finProdFinEquiv_apply_val]
  · simp only [commandPins, Fin.addCases_right, Sum.elim_inl, Fin.val_natAdd]
    rw [Query.wire]
    change d + (u * B + j.val) = if (d + u) * B + j.val < 0 then _ else
      if d * B ≤ (d + u) * B + j.val then _ else _
    rw [Nat.add_mul, Nat.add_assoc, ite_eq_right (Nat.not_lt_zero _),
      ite_eq_left (Nat.le_add_right _ _)]
    change _ = d + (d * B + (u * B + j.val) - d * B)
    rw [Nat.add_sub_cancel_left]

end Cslib.WordRAM.RegisterTrace.Jobs.WriterPins
