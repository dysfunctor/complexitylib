/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPackedJobTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginAddresses
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalSharedJobFrame

/-!
# Actual map and original-factor keys on the gathered terminal tape

The selected placement history embeds the immediate record keys into the
terminal record family. A gathered tape reference at such a key recovers the
corresponding map argument or half-wire of the original tensor.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry SixPartyLayout NativeMotifInput NativeMotifInput.TerminalRecordGather

namespace RecordTransfer

/-- A preceding position's exact record keys embed without collisions at its owner. -/
def keyEmbedding {V W : Type} {A : RecordFamily V} {B : RecordFamily W} {place : V → W}
    (transfer : RecordTransfer A B place) (v : W) (u : {u // place u = v}) :
    A.Address u.val ↪ B.Address v where
  toFun := transfer.embedAt v u
  inj' := by
    intro a b h
    have recover := congrArg (transfer.recover v) h
    have decoded := (transfer.recover_embedAt v u a).symm.trans
      (recover.trans (transfer.recover_embedAt v u b))
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj decoded)).2

end RecordTransfer

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (v : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r)

/-- The actual later placement sends the local keys of this selected shrinking
step to their positions in the full terminal record family. -/
def terminalKeys {W : Type} {final : RecordFamily W}
    (old : RecordFamily (NumberedPosition n (shrinkBits j r)))
    {place : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r → W}
    (later : RecordTransfer (step.terminalRecords old) final place)
    (terminal : W) (owner : place v = terminal) : step.Records v ↪ final.Address terminal :=
  (⟨Sum.inl, Sum.inl_injective⟩ : step.Records v ↪ (step.terminalRecords old).Address v).trans
    (later.keyEmbedding terminal ⟨v, owner⟩)

variable {R : Type} {count : ℕ} (layout : FieldTape R count) (keys : step.Records v ↪ R)

/-- Use the selected party's actual keyed demand and supply records for the native frame. -/
def frameFieldKeys (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (width : Supply → ℕ) (target : ℕ)
    (supplyWidth : ∀ e, layout.width (keys (step.partyKey v m (.inr (.inr (.inl e))))) =
      width e.val)
    (targetWidth : layout.width (keys (step.partyKey v m (.inr (.inl ())))) = target) :
    layout.FrameFields m.party width target where
  supplyKey e := keys (step.partyKey v m (.inr (.inr (.inl e))))
  targetKey := keys (step.partyKey v m (.inr (.inl ())))
  supplyWidth_eq := supplyWidth
  targetWidth_eq := targetWidth

variable {K : Type} [Field K] (N : A.Network K) (S : ShrinkGrid K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (data : S.SelectedGridTerm (step.inputNetwork N) term)
  (reads : ContractionReads (step.Records v) K)
  (a : step.geometry.FiberArgs (step.inputNetwork N).width step.layout
    (step.outputNumbering.nodes.symm v))
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
  (supply : SourceFields (term.width m.motif) m.party)

/-- On the shared tape produced by the gatherer, the fixed frame accesses the
same selected coefficient as the original numbered map. -/
theorem addressedMap_eq_gatheredFrame {cap scalars dst : ℕ} (mem : ℕ → ℕ)
    (words : (key : R) → BitString (layout.width key))
    (gathered : readTape layout dst mem = layout.pack words) :
    let old := term.order.demandAt (step.inputNetwork N).width m.motif
    let u := gridCopies old S.resolution S.power
    let z := data.direction m.motif
    let payload := (data.choice m.motif).val
    let base := fun e => S.power * (z e).val
    ∀ (supplyWidth : ∀ e, layout.width (keys (step.partyKey v m (.inr (.inr (.inl e))))) =
      u * S.power + (payload e.val).val)
      (targetWidth_eq : layout.width (keys (step.partyKey v m (.inr (.inl ())))) =
        u * targetWidth base m.party),
    let arg := step.frameFieldKeys v layout keys m (fun e => u * S.power + (payload e).val)
      (u * targetWidth base m.party) supplyWidth targetWidth_eq
    arg.supplyWord words = step.nativeSupplyWords N S term data v m reads supply →
    arg.targetWord words =
      S.frameTarget old z m.party (step.demandWord v N term reads a m) →
    ∀ (bound : ∀ e, (payload e).val ≤ u * cap) (claim : Fin scalars → ℕ),
      let D := S.sharedDescriptor z payload m.party layout arg bound claim
      let tape := readTape layout dst mem
      step.addressedMap v N term reads a m supply = reads.scalar (step.partyKey v m (.inl ()))
        (evalEntry (S.scalar z) (localEntry (S.shape z).width base m.party D.payload
          (D.fields (fun _ => false) tape) (D.demandField (fun _ => false) tape base rfl))) := by
  intro old u z payload base supplyWidth targetWidth_eq arg hSupply hTarget bound claim D tape
  change step.addressedMap v N term reads a m supply =
    reads.scalar (step.partyKey v m (.inl ()))
      (evalEntry (S.scalar z) (localEntry (S.shape z).width base m.party D.payload
        (D.fields (fun _ => false) (readTape layout dst mem))
        (D.demandField (fun _ => false) (readTape layout dst mem) base rfl)))
  rw [gathered]
  exact step.addressedMap_eq_frame N S term data v reads a m supply (fun _ => false)
    (layout.pack words) bound arg.supplyRef arg.targetRef claim
    (fun e => (arg.read_supplyRef words e).trans (congrFun hSupply e))
    ((arg.read_targetRef words).trans hTarget)

section OriginalFactor

variable (u : {u // step.place u = v})

/-- The outgoing width of this actual owned original tensor. -/
def oldOutWidth (i : Fin (2 ^ j)) : ℕ :=
  (step.inputNetwork N).width (incidentDart (step.fiberEquiv v u).val i)

/-- The incoming width of this actual owned original tensor. -/
def oldInWidth (i : Fin (2 ^ j)) : ℕ :=
  (step.inputNetwork N).width (step.geometry.move.symm (incidentDart (step.fiberEquiv v u).val i))

variable (outWidth : ∀ i, layout.width (keys (step.halfKey v u (.inl i))) =
    step.oldOutWidth v N u i)
  (inWidth : ∀ i, layout.width (keys (step.halfKey v u (.inr i))) =
    step.oldInWidth v N u i)

/-- Recover the original tensor's two oriented lists by their gathered terminal keys. -/
def oldHalvesFromTape (tape : BitString layout.extent) :
    step.geometry.OldArgs (step.inputNetwork N).width (step.fiberEquiv v u).val :=
  ⟨fun i => FieldRef.read (fun _ : Fin 0 => false) tape
      (layout.internalRefOfWidth (keys (step.halfKey v u (.inl i))) (outWidth i)),
    fun i => FieldRef.read (fun _ : Fin 0 => false) tape
      (layout.internalRefOfWidth (keys (step.halfKey v u (.inr i))) (inWidth i))⟩

omit [Field K] in
/-- The entire original factor uses the same numbered assignment when read
from the physically gathered half-wire words. -/
theorem originalFactor_eq_gatheredTape {dst : ℕ} (mem : ℕ → ℕ)
    (words : (key : R) → BitString (layout.width key))
    (gathered : readTape layout dst mem = layout.pack words)
    (assignment : step.geometry.OldArgs (step.inputNetwork N).width (step.fiberEquiv v u).val)
    (outValue : ∀ i, (outWidth i ▸ words (keys (step.halfKey v u (.inl i))) :
      BitString (step.oldOutWidth v N u i)) = assignment.1 i)
    (inValue : ∀ i, (inWidth i ▸ words (keys (step.halfKey v u (.inr i))) :
      BitString (step.oldInWidth v N u i)) = assignment.2 i) :
    N.tensor u.val (step.originalArguments N v (step.fiberEquiv v u) assignment) =
      N.tensor u.val (step.originalArguments N v (step.fiberEquiv v u)
        (step.oldHalvesFromTape v layout keys N u outWidth inWidth (readTape layout dst mem))) := by
  rw [gathered]
  refine congrArg (fun halves => N.tensor u.val
    (step.originalArguments N v (step.fiberEquiv v u) halves)) (Prod.ext ?_ ?_)
  · funext i
    exact (outValue i).symm.trans (layout.read_internalRefOfWidth _ words _ (outWidth i)).symm
  · funext i
    exact (inValue i).symm.trans (layout.read_internalRefOfWidth _ words _ (inWidth i)).symm

end OriginalFactor

end ShrinkVertexStep

namespace BlockTables.VertexIteration

open Cslib.WordRAM

/-- Gather a fixed history's terminal record words in time controlled by its
actual record count and field width envelope. -/
theorem gatherTerminalTape_exec {K D : Type} [Fintype D] {B : BlockTables K D} {r t n : ℕ}
    {L : Level n B.degree (B.inputLanes r t)} {F : Level (B.outputBases t n) B.degree r}
    (history : VertexIteration B r t L F) (v : NumberedPosition (B.outputBases t n) r)
    {count W w rows dst : ℕ}
    (layout : FieldTape ((history.terminalRecords (RecordFamily.original _)).Address v) count)
    (countBound : count ≤ B.contractionGrowth ^ t) (widthBound : ∀ a, layout.width a ≤ W)
    (mem : ℕ → ℕ) (source : Fin count → ℕ) (image : RowImage layout rows dst mem source)
    (words : (a : (history.terminalRecords (RecordFamily.original _)).Address v) →
      BitString (layout.width a))
    (sourceWords : ∀ i (j : Fin (layout.lengths i)),
      mem (source i + j.val) = (words (layout.order.symm i) j).toNat)
    (hOne : Fits w 1) (hEnd : Fits w (dst + layout.extent)) :
    ∃ y, ExecWithin w code (initial rows count mem) y
        ((7 * W + 13) * B.contractionGrowth ^ t + 2) ∧
      readTape layout dst y.mem = layout.pack words ∧
      (∀ q, q < dst ∨ dst + layout.extent ≤ q → y.mem q = mem q) := by
  obtain ⟨y, run, packed, frame⟩ :=
    gather_packed_exec layout mem source image words sourceWords hOne hEnd
  refine ⟨y, run.mono ?_, packed, frame⟩
  have extent := layout.extent_le W widthBound
  have work : 7 * layout.extent + 13 * count ≤ (7 * W + 13) * count := by
    calc
      _ ≤ 7 * (count * W) + 13 * count := Nat.add_le_add_right (Nat.mul_le_mul_left _ extent) _
      _ = _ := by ring
  exact Nat.add_le_add_right (work.trans (Nat.mul_le_mul_left _ countBound)) _

end BlockTables.VertexIteration

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
