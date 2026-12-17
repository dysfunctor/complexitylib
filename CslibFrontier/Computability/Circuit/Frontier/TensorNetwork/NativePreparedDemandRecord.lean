/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedSourceImage
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshPadding

/-!
# Physically pad the actual demand of a selected prepared party record

The grid's copy-major target word is the original argument followed by zeros
in ordinary bit order. The native copy and clear routine therefore writes
the exact demand field read by the selected party operation.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

open SixPartyLayout Finset

variable {K : Type} (S : ShrinkGrid K) {u : ℕ} (old : Demand → ℕ)
  (z : Demand → Fin (S.resolution + 1)) (p : Party)
  (fits : ∀ v, targetWidth old v ≤ ∑ _ : Fin u, targetWidth (fun e => S.power * (z e).val) v)

local notation "Block" => targetWidth (fun e => S.power * Fin.val (z e)) p

include fits in
/-- The actual selected demand width fits into its ordinary flat copy-major length. -/
theorem frameTarget_fits : targetWidth old p ≤ u * Block := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using fits p

/-- The prepared copy-major target is the simple physical padding of the original word. -/
theorem frameTarget_eq_pad (x : BitString (targetWidth old p)) :
    S.frameTarget (u := u) old z p x = BitString.zeroExtend x := by
  funext a
  obtain ⟨⟨i, b⟩, rfl⟩ := (finProdFinEquiv (m := u) (n := Block)).surjective a
  unfold frameTarget
  rw [Equiv.symm_apply_apply]
  change BitString.zeroExtend x (finSigmaFinEquiv (n := fun _ : Fin u => Block) ⟨i, b⟩) =
    BitString.zeroExtend x (finProdFinEquiv (i, b))
  have left : (finSigmaFinEquiv (n := fun _ : Fin u => Block) ⟨i, b⟩).val =
      i.val * Block + b.val := by
    rw [finSigmaFinEquiv_apply]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have right : (finProdFinEquiv (i, b)).val = i.val * Block + b.val := by
    change b.val + Block * i.val = _
    ac_rfl
  unfold BitString.zeroExtend
  by_cases h : i.val * Block + b.val < targetWidth old p
  · rw [dite_eq_left (left.symm ▸ h), dite_eq_left (right.symm ▸ h)]
    apply congrArg x
    exact Fin.ext (left.trans right.symm)
  · rw [dite_eq_right (left.symm ▸ h), dite_eq_right (right.symm ▸ h)]

end Cslib.Circuits.Frontier.ShrinkPacking.ShrinkGrid

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open WordRAM Geometry SixPartyLayout NativeMotifInput

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (h : step.PreparedHidden N term v)
  (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width e))
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))

local notation "old" => term.order.demandAt (WidthNetwork.width (step.inputNetwork N)) m.motif
local notation "copies" => gridCopies old S.resolution S.power
local notation "padded" =>
  copies * targetWidth (fun e => S.power * Fin.val (grid.direction m.motif e)) m.party
local notation "key" => step.partyKey v m (Sum.inr (Sum.inl ()))
local notation "eval" => step.preparedTerm N term S grid

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
