/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryAddressedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkNetworkTerms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkTerminalJobFrame

/-!
# A fixed frame at an actual numbered map occurrence

The grid data retained for an actual selected shrinking term fixes the frame
widths and its table. Matching literal frame references to the addressed
supply words and padded demand computes the precisely numbered map value.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput

/-- The actual local map read at a numbered key is the scalar evaluated in
the fixed native frame when the frame references its addressed arguments. -/
theorem addressedMap_eq_frame {K : Type} [Field K] {n j r out cap count outside hidden : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K) (S : ShrinkGrid K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    (data : S.SelectedGridTerm (step.inputNetwork N) term)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (reads : ContractionReads (step.Records v) K)
    (a : step.geometry.FiberArgs (step.inputNetwork N).width step.layout
      (step.outputNumbering.nodes.symm v))
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (supply : SourceFields (term.width m.motif) m.party)
    (pub : BitString outside) (guess : BitString hidden) :
    let old := term.order.demandAt (step.inputNetwork N).width m.motif
    let u := gridCopies old S.resolution S.power
    let z := data.direction m.motif
    let payload := (data.choice m.motif).val
    let base := fun e => S.power * (z e).val
    let wires : SourceFields (data.choice m.motif).width m.party :=
      cast (congrArg (fun w => SourceFields w m.party) (data.width_eq m.motif))
        (step.supplyWords v N term reads m supply)
    ∀ (bound : ∀ e, (payload e).val ≤ u * cap)
      (sources : (e : Incident m.party) →
        FieldRef outside hidden (u * S.power + (payload e.val).val))
      (target : FieldRef outside hidden (u * targetWidth base m.party))
      (claim : Fin count → ℕ),
    (∀ e, FieldRef.read pub guess (sources e) = wires e) →
    FieldRef.read pub guess target =
      S.frameTarget old z m.party (step.demandWord v N term reads a m) →
    let D := S.frameDescriptor z payload m.party bound sources target claim
    step.addressedMap v N term reads a m supply = reads.scalar (step.partyKey v m (.inl ()))
      (evalEntry (S.scalar z) (localEntry (S.shape z).width base m.party D.payload
        (D.fields pub guess) (D.demandField pub guess base rfl))) := by
  intro old u z payload base wires bound sources target claim hSupply hTarget
  refine congrArg (reads.scalar (step.partyKey v m (.inl ()))) ?_
  exact (data.entry_eq m.motif m.party (step.demandWord v N term reads a m)
    (step.supplyWords v N term reads m supply)).trans
    (S.frameEntry_eq old z (data.fits m.motif) payload m.party bound sources target claim
      pub guess (step.demandWord v N term reads a m) wires hSupply hTarget).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
