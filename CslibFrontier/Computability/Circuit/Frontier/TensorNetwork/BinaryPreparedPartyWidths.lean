/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPartyRecordOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedDescriptors

/-!
# Literal widths at the actual prepared scalar, demand, supply and absorbed records

The argument width of one party record is determined by the admitted motif.
Scalar records have no bit field. Demand records carry the padded grid width.
Supply and absorbed records use the width of their own numbered supply edge.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)

/-- Width of one physical party column from the selected demand and supply tables. -/
def partyFieldWidth (m : step.geometry.Motif) (p : Party) : PartyRecord step.layout p → ℕ
  | .inl _ => 0
  | .inr (.inl _) =>
    gridCopies (term.order.demandAt (step.inputNetwork N).width m) S.resolution S.power *
      targetWidth (fun e => S.power * (grid.direction m e).val) p
  | .inr (.inr (.inl e)) => term.width m e.val
  | .inr (.inr (.inr e)) => term.width m e.val

variable (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (h : step.PreparedHidden N term v)
  (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width e))

/-- The prepared field uses the selected motif widths for every hidden choice and shared word. -/
theorem sourceWord_partyWidth (a : step.PartyRecordsAt v) :
    let ⟨party, m, key⟩ := a.val
    ((step.preparedTerm N term S grid).sourceWord v h bits (.inr (.inr a))).fst =
      step.partyFieldWidth N term S grid m party key := by
  obtain ⟨⟨p, m, key⟩, owns⟩ := a
  rcases key with scalar | key
  · cases scalar
    rfl
  · rcases key with demand | key
    · cases demand
      rfl
    · rcases key with inc | absorbed
      · change (grid.choice m).width inc = term.width m inc.val
        exact congrFun (grid.width_eq m).symm inc.val
      · rfl

/-- Every sorted physical party role contributes exactly its literal field length. -/
theorem allPreparedRecords_partyWidth
    (u : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r))
    (h' : step.PreparedHidden N term ((positionNumber _ _).symm u))
    (i : Fin (localPartyCount j)) :
    let owner := (positionNumber _ _).symm u
    let order := step.allPreparedRecords u
    let key := step.orderedPartyRows u i
    let index := order (.inr (.inr key))
    let layout := (step.preparedTerm N term S grid).sourceLayout owner h' bits order
    let ⟨party, m, k⟩ := step.partyRow (step.partySortedOrdinal u i)
    layout.lengths index = step.partyFieldWidth N term S grid m party k := by
  intro owner order key index layout
  rw [step.partySortedOrdinal_record]
  change ((step.preparedTerm N term S grid).sourceWord owner h' bits
    (order.symm (order (.inr (.inr key))))).fst = _
  rw [Equiv.symm_apply_apply]
  exact step.sourceWord_partyWidth N term S grid owner h' bits key

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
