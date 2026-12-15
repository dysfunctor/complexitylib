/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementTable
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedChildRecord

/-!
# Physical order for the immediate prepared records of a shrinking vertex

Number child half-wires first and old half-wires next. The latter follow the
actual stable placement row, with departures before arrivals for each owner.
A final order on the local party records extends this exact prefix.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "Positions" => (n * 2 ^ tagBits (2 ^ j)) * 2 ^ r
local notation "Fiber" => 2 ^ (2 * 2 ^ j + 1) * 2 ^ j

/-- The suffix of the immediate record order consists of all local party records. -/
abbrev PartyRecordsAt (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r) :=
  {a : (p : Party) × step.geometry.Motif × PartyRecord step.layout p //
    step.geometry.recordSite step.layout (SixPartyLayout.site step.layout) a =
      step.outputNumbering.nodes.symm v}

/-- Actual old half-wire keys in the native sorted owner order and local slot order. -/
def oldHalfRows (v : Fin Positions) :
    ({u // step.place u = (positionNumber _ _).symm v} × (Fin (2 ^ j) ⊕ Fin (2 ^ j))) ≃
      Fin (Fiber * (2 ^ j + 2 ^ j)) :=
  (((step.sourceNumber v).symm).prodCongr finSumFinEquiv).trans finProdFinEquiv

/-- The oriented cut of the old half-wire bank has a fixed record stride. -/
theorem oldHalfRows_val (v : Fin Positions) (i : Fin Fiber) (s : Fin (2 ^ j) ⊕ Fin (2 ^ j)) :
    (step.oldHalfRows v (step.sourceNumber v i, s)).val =
      i.val * (2 ^ j + 2 ^ j) + (finSumFinEquiv s).val := by
  change (finSumFinEquiv s).val + (2 ^ j + 2 ^ j) *
    ((step.sourceNumber v).symm (step.sourceNumber v i)).val = _
  rw [Equiv.symm_apply_apply]
  ac_rfl

/-- Order all typed immediate records, extending the two physical wire banks. -/
def preparedRecordOrder {maps : ℕ} (v : Fin Positions)
    (partyOrder : step.PartyRecordsAt ((positionNumber _ _).symm v) ≃ Fin maps) :
    step.Records ((positionNumber _ _).symm v) ≃
      Fin ((out + out) + (Fiber * (2 ^ j + 2 ^ j) + maps)) :=
  (finSumFinEquiv.sumCongr
    (((step.oldHalfRows v).sumCongr partyOrder).trans finSumFinEquiv)).trans finSumFinEquiv

/-- A physical child departure is numbered by its actual source slot. -/
theorem preparedRecordOrder_departure {maps : ℕ} (v : Fin Positions)
    (partyOrder : step.PartyRecordsAt ((positionNumber _ _).symm v) ≃ Fin maps) (s : Fin out) :
    (step.preparedRecordOrder v partyOrder (.inl (.inl s))).val = s.val := rfl

/-- A physical child arrival is numbered by its actual arrival slot. -/
theorem preparedRecordOrder_arrival {maps : ℕ} (v : Fin Positions)
    (partyOrder : step.PartyRecordsAt ((positionNumber _ _).symm v) ≃ Fin maps) (s : Fin out) :
    (step.preparedRecordOrder v partyOrder (.inl (.inr s))).val = out + s.val := rfl

/-- Read the exact old half-wire ordinal without enumerating the entire address type. -/
theorem preparedRecordOrder_half {maps : ℕ} (v : Fin Positions)
    (partyOrder : step.PartyRecordsAt ((positionNumber _ _).symm v) ≃ Fin maps)
    (i : Fin Fiber) (s : Fin (2 ^ j) ⊕ Fin (2 ^ j)) :
    (step.preparedRecordOrder v partyOrder
      (step.halfKey ((positionNumber _ _).symm v) (step.sourceNumber v i) s)).val =
      out + out + (i.val * (2 ^ j + 2 ^ j) + (finSumFinEquiv s).val) := by
  change out + out + (step.oldHalfRows v (step.sourceNumber v i, s)).val = _
  rw [oldHalfRows_val]

variable {K : Type} [Field K] (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)

/-- The physical half-wire width comes from the original departure dart, or
from the inverse-routed dart at an arrival, as read by the original tensor. -/
theorem prepare_oldHalf (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r)
    (u : {u // step.place u = v}) (s : Fin (2 ^ j) ⊕ Fin (2 ^ j))
    (h : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e)) :
    let eval := step.preparedTerm N term S grid
    eval.prepare v h bits (step.halfKey v u s) =
      some ⟨N.width (A.halfArc u.val s), eval.oldAssignment v h bits u (A.halfArc u.val s)⟩ := by
  intro eval
  let args := h.1 (step.fiberEquiv v u)
  cases s with
  | inl s => exact congrArg some (step.originalArguments_departure v N u args s).symm
  | inr s => exact congrArg some (step.originalArguments_arrival v N u args s).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
