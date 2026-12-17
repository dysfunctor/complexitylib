/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import all CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterTrace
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

end Cslib.WordRAM.RegisterTrace.Jobs.WriterPins
