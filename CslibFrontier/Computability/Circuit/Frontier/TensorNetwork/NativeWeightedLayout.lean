/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLayoutScore
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMapAdmission
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder

/-!
# Reading the layout of a selected weighted term in physical motif order

The row number is the bundle number followed by the source-relative CD slot. Numbering
the same selected supply widths in this order preserves their total retained energy.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout WordRAM

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The native decision agrees with the chosen child's layout when given the eight supply
widths of its selected term in descriptor order. -/
theorem native_layout_exec {w base W : ℕ} (width : step.geometry.Motif → Supply → ℕ)
    (selected : step.layout = cheaperLayout width) (x : Data 10) :
    let count := bundleCount n j r * (3 * quarter (2 ^ j))
    x.regs 0 = base → x.regs 1 = count →
    (∀ (i : Fin count) (h : Fin 8), x.mem (base + 8 * i.val + h.val) =
      width (step.motifAt i) (supplyOrder h)) →
    (∀ m e, width m e ≤ W) → Fits w (base + 8 * count) → Fits w 20 →
    Fits w (count * (41 * W ^ 2)) →
    ∃ y, ExecWithin w NativeLayout.code x y (51 * count + 9) ∧ y.mem = x.mem ∧
      y.regs NativeLayout.result = step.layout.toNat := by
  intro count baseAt countAt rows bounded room big fit
  obtain ⟨y, run, frame, answer⟩ := NativeLayout.exec (width ∘ step.motifAt) x baseAt countAt rows
    (fun i => bounded _) room big fit
  refine ⟨y, run, frame, answer.trans (congrArg Bool.toNat ?_)⟩
  rw [selected, cheaperLayout_eq_score, cheaperLayout_eq_score]
  have total (f : Bool) := step.motifAt.sum_comp (fun m => layoutScore f (width m))
  simp only [Function.comp_apply]
  rw [total true, total false]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
