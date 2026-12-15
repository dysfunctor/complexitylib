/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeFreeLabel

/-!
# Native labels of a selected shrinking summand

The color sweep writes exactly the masks used by the chosen geometry. Each
tag visit reads a row of forbidden words and returns that geometry's offset,
with the numeric order on binary tags.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open WordRAM

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The native base sweep fills the actual mask indices read by the selected placement. -/
theorem nativeColors_exec (slots : Fin (Fintype.card (Fin (2 ^ j) ⊕ Fin (2 ^ j))) ≃
    (Fin (2 ^ j) ⊕ Fin (2 ^ j))) (arrays : NativeBaseColors.Arrays) {w : ℕ}
    (space : NativeBaseColors.Space arrays n (Fintype.card (Fin (2 ^ j) ⊕ Fin (2 ^ j))) w)
    (mem : ℕ → ℕ) (table : NativeBaseColors.Holds (incidences A.base) slots arrays mem) :
    let d := Fintype.card (Fin (2 ^ j) ⊕ Fin (2 ^ j))
    ∃ y, ExecWithin w (NativeBaseColors.code d) (NativeBaseColors.initial arrays n d mem) y
        (n * (8 * d + (6 * d + 4) * (d + 1) + 12) + 2) ∧
      (∀ v, y.mem (arrays.colors + v.val) = (step.geometry.color v).val) ∧
      ∀ z, (z < arrays.colors ∨ arrays.colors + n ≤ z) →
        (z < arrays.scratch ∨ arrays.scratch + d ≤ z) → y.mem z = mem z := by
  rw [step.canonical]
  exact NativeBaseColors.exec (incidences A.base) slots space mem table

/-- The numeric least-free search implements a tag visit on a directed base. -/
theorem baseOffsetVisit_exec {m d k w base len : ℕ} (perm : Equiv.Perm (Fin m × Fin d))
    (shift : Fin m × Fin d → Fin k → ZMod 2)
    (cap : 2 * d * ((d + 1) + (d + 1) ^ 2) < 2 ^ k) (v : Fin m) (x : Data 7)
    (address : x.regs 0 = base) (room : Fits w (base + len)) (size : Fits w (2 ^ k)) :
    letI : DecidableEq (Fin k → ZMod 2) := (tagWordOrder k).toDecidableEq
    let before := fun u => if u < v then baseOffset perm shift cap u else 0
    let bad := tagForbidden (incidences perm) (incidenceShift perm shift) (localShift shift)
      v before
    (∀ t, t ∈ bad ↔ ∃ i < len, x.mem (base + i) = (tagNumbers k t).val) →
    ∃ y, ExecWithin w (NativeFreeLabel.code (2 ^ k) len) x y ((6 * len + 4) * 2 ^ k + 3) ∧
      y.mem = x.mem ∧
        y.regs NativeFreeLabel.result = (tagNumbers k (baseOffset perm shift cap v)).val := by
  let := tagWordOrder k
  let : DecidableEq (Fin k → ZMod 2) := (tagWordOrder k).toDecidableEq
  exact NativeFreeLabel.visit_exec (orderedTags k) (fun _ => 0)
      (tagForbidden (incidences perm) (incidenceShift perm shift) (localShift shift))
      (tagForbidden_card _ _ _ (baseOffset_capacity cap)) v x address room size

/-- On the forbidden row of this base, the native least-free search reads the actual
offset of the selected summand. The row may contain repeated words. -/
theorem nativeOffsetVisit_exec {w base len : ℕ} (v : Fin n) (x : Data 7)
    (address : x.regs 0 = base) (room : Fits w (base + len))
    (size : Fits w (2 ^ tagBits (2 ^ j))) :
    let k := tagBits (2 ^ j)
    letI : DecidableEq (Fin k → ZMod 2) := (tagWordOrder k).toDecidableEq
    let before := fun u => if u < v then step.geometry.offset u else 0
    let bad := tagForbidden (incidences A.base) (incidenceShift A.base A.tagShift)
      (localShift A.tagShift) v before
    (∀ t, t ∈ bad ↔ ∃ i < len, x.mem (base + i) = (tagNumbers k t).val) →
    ∃ y, ExecWithin w (NativeFreeLabel.code (2 ^ k) len) x y ((6 * len + 4) * 2 ^ k + 3) ∧
      y.mem = x.mem ∧
        y.regs NativeFreeLabel.result = (tagNumbers k (step.geometry.offset v)).val := by
  have labels : step.geometry.offset = baseOffset A.base A.tagShift (tagBits_capacity _) := by
    rw [step.canonical]
    rfl
  rw [labels]
  exact baseOffsetVisit_exec A.base A.tagShift (tagBits_capacity _) v x address room size

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
