/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGraphAdmission
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedLayout
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Computing the selected child's layout from the admitted shrinking tape

The layout pass reads the widths written during admission. For a matched weighted child, every
physical row equals the selected tensor's supply widths. The combined program preserves the
admission verdict and returns the child's cheaper layout, including the specified tie rule.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeGraphAdmission

open WordRAM SixPartyLayout Geometry ShrinkVertexStep

/-- An admitted eight-word payload row decodes to the physical term's supply widths. -/
theorem accepted_width {K I : Type} [Field K] {S : ShrinkGrid K} {m n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K) {pad}
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out pad)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term) (idx : S.GuessIndex m I)
    (child : I) (i : Fin m) (a : step.geometry.Motif) (c : Fin 8) (row : Fin 8 → ℕ)
    (words : (idx.rows child i).val = row)
    (demand : term.order.demandAt (step.inputNetwork N).width a = idx.demand i)
    (payload : ∀ e, ((grid.choice a).val e).val =
      (idx.rows child i).val (NativeAdmission.supplyOrder.symm e)) :
    let u := gridCopies (idx.demand i) S.resolution S.power
    (u * S.power + if row c ≤ u * (S.shape (idx.direction i)).bound then row c else 0) =
      term.width a (NativeAdmission.supplyOrder c) := by
  intro u
  have cap := (idx.rows child i).property.1 c
  rw [words] at cap
  have val := payload (NativeAdmission.supplyOrder c)
  rw [words, Equiv.symm_apply_apply] at val
  rw [ite_eq_left cap, grid.width_eq]
  exact congrArg₂ Nat.add
    (congrArg (fun old => gridCopies old S.resolution S.power * S.power) demand.symm) val.symm

/-- Every selected field fits the public bound propagated from the input widths. -/
theorem selected_supply_le {K : Type} [Field K] {S : ShrinkGrid K}
    {n j r out R : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (N : A.Network K)
    {pad} (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out pad)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term) (bounded : ∀ e, N.width e ≤ R)
    (a : step.geometry.Motif) (e : Supply) : term.width a e ≤ (R + 1) * S.fieldFactor := by
  rw [grid.width_eq]
  exact S.supplyField_le term.order (step.inputNetwork N).width (fun arc => bounded _)
    a (grid.direction a) e (grid.choice a)

/-- Every numbered output width, including a padded slot, satisfies the selected field bound. -/
theorem selected_output_le {K : Type} [Field K] {S : ShrinkGrid K}
    {n j r out R : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    (grid : S.SelectedGridTerm (step.inputNetwork N) term) (bounded : ∀ e, N.width e ≤ R) :
    ∀ a, (step.outputNumbering.network term.network).width a ≤ (R + 1) * S.fieldFactor := by
  intro a
  change step.geometry.paddedWidth term.width (step.outputNumbering.edges.symm a) ≤ _
  rw [show term.width = fun m => (grid.choice m).width from funext grid.width_eq]
  exact S.paddedField_le term.order (step.inputNetwork N).width (fun _ => bounded _)
    step.layout grid.direction grid.choice (step.outputNumbering.edges.symm a)

/-- Append the layout pass to the graph admission run on a tape representing the given child.
The new register bank takes only the public width tape address and the number of motifs. -/
theorem selected_layout_exec {K I : Type} [Field K] {S : ShrinkGrid K}
    {n j r out w R base k ticks : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (N : A.Network K)
    {pad} (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out pad)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (selected : step.layout = cheaperLayout term.width) (bounded : ∀ e, N.width e ≤ R) :
    let m := bundleCount n j r * (3 * quarter (2 ^ j))
    ∀ (idx : S.GuessIndex m I) (child : I) (words : Fin m → Fin 8 → ℕ),
    (∀ i, (idx.rows child i).val = words i) →
    (∀ i, let a := step.motifAt i
      term.order.demandAt (step.inputNetwork N).width a = idx.demand i ∧
      grid.direction a = idx.direction i ∧ ∀ e, ((grid.choice a).val e).val =
        (idx.rows child i).val (NativeAdmission.supplyOrder.symm e)) →
    ∀ {p : Code .exact k} {x y : Data k}, ExecWithin w p x y ticks →
    (∀ (i : Fin m) (c : Fin 8), let u := gridCopies (idx.demand i) S.resolution S.power
      y.mem (base + i.val * 8 + c.val) = u * S.power +
        if words i c ≤ u * (S.shape (idx.direction i)).bound then words i c else 0) →
    Fits w (base + m * 8) → Fits w 20 → Fits w (m * (41 * ((R + 1) * S.fieldFactor) ^ 2)) →
    let regs : Fin 10 → ℕ := ![base, m, 0, 0, 0, 0, 0, 0, 0, 0]
    ∃ z, ExecWithin w (NativeOrdered.followedBy p NativeLayout.code) (NativeOrdered.banks x regs) z
        (ticks + (51 * m + 9)) ∧ z.mem = y.mem ∧
      (∀ a, z.regs (Fin.castAdd 10 a) = y.regs a) ∧
      z.regs (Fin.natAdd k NativeLayout.result) = step.layout.toNat := by
  intro m idx child words matchesRows physical p x y run tape space big scores regs
  let input : Data 10 := ⟨regs, y.mem⟩
  have rows (i : Fin m) (c : Fin 8) :
      input.mem (base + 8 * i.val + c.val) =
        term.width (step.motifAt i) (NativeAdmission.supplyOrder c) := by
    obtain ⟨demand, _, payload⟩ := physical i
    change y.mem _ = _
    rw [Nat.mul_comm 8, tape]
    exact accepted_width step N term grid idx child i _ c _ (matchesRows i) demand payload
  have maxWidth := selected_supply_le step N term grid bounded
  obtain ⟨final, layoutRun, frame, answer⟩ := step.native_layout_exec term.width selected input
    rfl rfl rows maxWidth (by rwa [Nat.mul_comm 8]) big scores
  obtain ⟨z, joint, right, left⟩ := NativeOrdered.followedBy_exec_banks run layoutRun
  exact ⟨z, joint, (congrArg Data.mem right).trans frame, congrFun left,
    (congrArg (fun v => v.regs NativeLayout.result) right).trans answer⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeGraphAdmission
