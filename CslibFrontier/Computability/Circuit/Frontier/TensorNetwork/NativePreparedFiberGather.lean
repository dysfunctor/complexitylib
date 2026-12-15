/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedFiberInputs
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedFiberMetadata
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedChoiceTapes
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyPayload
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyBanks
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedPartyBankReads
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelReady

/-!
# The prepared gather with only contributing ownership choices

The graph banks determine the ownership flags and the numerical width tables.
The same memory carries the expanded private slice into the typed gather.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativePreparedFiberGather

open Geometry SixPartyLayout NativeMotifInput WordRAM PlacementTable
open NativePreparedPartyBanks

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r))

variable (active : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r → Prop)
  [DecidablePred active]

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "P" => 3 * quarter D
local notation "Bundles" => bundleCount n j r
local notation "Motifs" => Bundles * P
local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "Sites" => Nodes * 2 ^ r
local notation "Arcs" => Nodes * out * 2 ^ r
local notation "Counts" => cutCounts D out step.layout
local notation "Retained" => Motifs * (∑ c, Counts c)
local notation "Slots" => Retained + Sites * (out - physicalDegree D out step.layout)
local notation "Fan" => 2 ^ (2 * 2 ^ j + 1) * 2 ^ j
local notation "OldCount" => n * H * (D + D)
local notation "AbsCount" => Motifs * 4
local notation "OldTape" => oldChoiceTape N
local notation "ChildTape" => step.childChoiceTape N term
local notation "AbsTape" => step.absorbedChoiceTape N term
local notation "Count" => out + out + (Fan * (D + D) + localPartyCount j)
local notation "siteV" => Equiv.symm (positionNumber Nodes r) v
local notation "eval" => step.preparedTerm N term S grid
local notation "child" => step.outputNumbering.network term.network
local notation "tape" => step.supplyTape N term
local notation "order" => step.allPreparedRecords v
local notation "layout(" h "," bits ")" =>
  PreparedContraction.sourceLayout (eval) siteV h bits (order)
local notation "floor(" h "," bits ")" =>
  PreparedContraction.outputBase (eval) siteV h bits (order) + FieldTape.extent (layout(h,bits))

/-- Generate the graph masks and all raw inputs before gathering the exact selected records. -/
def code : Code .exact 809 :=
  NativeOrdered.followedBy NativePreparedFiberInputs.code NativePreparedSupplyGather.code

/-- Extent register to use before the next gather reuses the low scratch tape. -/
abbrev gatheredExtent : Fin 809 := Fin.natAdd 216 NativePreparedSupplyGather.gatheredExtent

/-- The supply writer and typed gather use the same original public addresses. -/
def gatherInitial (T : Inputs) (G : GatherInputs) (raw slots deps pointers : ℕ)
    (L : NativePreparedPartyBanks.Layout) (F : Scratch) (mem : ℕ → ℕ) : Data 593 :=
  let supply := NativePreparedSupplyPayload.initial
    (NativePreparedSupplyGather.supplyArrays G slots deps pointers)
    T.supplyWidths raw T.supplyPayload Motifs Retained (tape).extent mem
  let gather := fullGatherInitial (out := out) v T L G F S.resolution S.power step.layout mem
  NativeOrdered.banks supply gather.regs

/-- The gather charge includes both supply writing and all fixed-job source requests. -/
def ticks (motifs retained extent banks count U W : ℕ) : ℕ :=
  ((8 * (motifs * 8) + 2) + (7 * extent + 4) + (retained * (7 * U + 26) + 2)) +
    ((9 * (motifs * 32) + 2 + banks) + ((14 * W + 274) * count + 26))

-- Normalize the gather's fixed register banks and its scratch layout.
/-- One physical run from a compact fiber choice through the complete selected typed gather. -/
theorem exec {w start oldWidth U W raw slots deps pointers bank rawChoice : ℕ}
    (T : Inputs) (G : GatherInputs)
    (source : NativePreparedFiberMetadata.Graph)
    (C : NativePreparedChoiceInputs.Arrays) (Pcopy : NativePreparedAbsorbedCopy.Tables)
    (h : step.FiberChoice N term active)
    (bits : (a : Arc Nodes out r) → BitString ((child).width a)) (mem : ℕ → ℕ)
    (graph : NativePreparedFiberMetadata.Inputs step N term active source mem)
    (fiberBefore : NativePreparedFiberInputs.Before step N term source C Pcopy bank raw)
    (rawBefore : rawChoice + (step.fiberOldTape N active).extent +
      (step.fiberAbsorbedTape N term active).extent ≤ bank)
    (guess : ChoiceTapeAt (step.fiberChoiceBits N term active h) rawChoice mem)
    (childInput : ChoiceTapeAt (step.childChoiceBits N term bits) C.childBits mem)
    (oldAt : T.old.hidden = C.oldPointers) (childAt : G.child.raw = C.childPointers)
    (childWidthsAt : C.childWidths = G.child.widths)
    (static : StaticBelow T n j r bank) (gatherStatic : GatherBelow G n j r out bank)
    (slotsStatic : slots + Slots * 6 ≤ bank) (depsStatic : deps + Slots ≤ bank)
    (before : NativePreparedSupplyPayload.Before
      (NativePreparedSupplyGather.supplyArrays G slots deps pointers) T.supplyWidths
      raw T.supplyPayload Motifs Slots Arcs (tape).extent)
    (supplyBefore : T.supplyPayload + (tape).extent ≤ start)
    (below : Below T (levelLayout n j r pointers oldWidth) n j r)
    (belowGather : GatherBelow G n j r out pointers)
    (pointerInput : Image step N term T mem)
    (metadata : GatherImage step N term v T G mem)
    (slotImage : ∀ (i : Fin Slots) (c : Fin 6),
      mem (slots + i.val * 6 + c.val) =
        NativeSlotRecord.fields step term.width (step.slotRow i) c)
    (departureImage : ∀ i : Fin Slots,
      mem (deps + i.val) = (arcNumber Nodes out r (step.sourceDart i)).val)
    (canonical : term.order = relativeBundleOrder step.geometry)
    (positive : 0 < P)
    (floorOld : (floor(step.extendFiberChoice N term active h siteV,bits)) ≤ C.oldBits)
    (floorChild : (floor(step.extendFiberChoice N term active h siteV,bits)) ≤ C.childBits)
    (floorSupply : (floor(step.extendFiberChoice N term active h siteV,bits)) ≤ T.supplyPayload)
    (startAfter : (floor(step.extendFiberChoice N term active h siteV,bits)) ≤ start)
    (oldBound : ∀ a, N.width a ≤ oldWidth) (older : oldWidth ≤ U)
    (childBound : ∀ a, (child).width a ≤ U)
    (demandBound : ∀ m e, term.order.demandAt (step.inputNetwork N).width m e ≤ U)
    (supplyBound : ∀ m e, term.width m e ≤ U)
    (paddedBound : ∀ key, (layout(step.extendFiberChoice N term active h siteV,bits)).width key ≤ W)
    (posPower : 0 < S.power) (posResolution : 0 < S.resolution)
    (small : Fits w 2) (indexFit : Fits w (2 * Bundles))
    (oldFit : Fits w (n * H)) (arcFit : Fits w (arcCount n j r))
    (gridFit : Fits w (U + (U + 1) * S.power)) (spanFit : Fits w (S.power * S.resolution))
    (lookupRoom : NativePreparedOldHalf.Room w ⟨G.sortedOwners, T.old.widths, G.oldInverse⟩
      (n * H) Sites Fan D H out)
    (room : Fits w (scratch ((levelLayout n j r start oldWidth).limit + U + 32) Count).limit)
    (dRoom : Fits w (D + D)) (maskSmall : Fits w 32) (packed : Fits w (2 ^ 20))
    (inputRoom : Fits w (raw + (tape).extent)) :
    let hidden := step.extendFiberChoice N term active h
    let L := levelLayout n j r start oldWidth
    let F := scratch (L.limit + U + 32) Count
    let witness := NativePreparedFiberInputs.initial step N term active source C Pcopy
      bank rawChoice raw mem
    let gather := gatherInitial step N term S v T G raw slots deps pointers L F mem
    let inputTicks := NativePreparedFiberInputs.ticks OldCount Arcs AbsCount
      (OldTape).extent (AbsTape).extent Motifs (tape).extent U
    let gatherTicks := ticks Motifs Retained (tape).extent L.ticks Count U W
    ((step.fiberOldTape N active).extent + (step.fiberAbsorbedTape N term active).extent ≤
      ((NativePreparedFiberMetadata.activeOld step active).card +
        (NativePreparedFiberMetadata.activeAbsorbed step active).card) * U) ∧
    ∃ y, ExecWithin w code (NativeOrdered.banks witness gather.regs) y (inputTicks + gatherTicks) ∧
      (∀ (key : step.Records siteV) (b : Fin ((layout(hidden siteV,bits)).width key)),
        y.mem ((eval).gatheredAddress siteV (hidden siteV) bits (order) key + b.val) =
          ((eval).sourceWords siteV (hidden siteV) bits (order) key b).toNat) ∧
      (∀ i : Fin Count,
        y.mem (F.offsetBase + i.val) = ((layout(hidden siteV,bits)).numberedSlice i).start) ∧
      y.regs gatheredExtent = (layout(hidden siteV,bits)).extent ∧
      ∀ a, (floor(hidden siteV,bits)) ≤ a → a < bank → y.mem a = mem a := by
  intro hidden L F witness gather inputTicks gatherTicks
  have pointerStart : pointers ≤ start :=
    (Nat.le_add_right ..).trans (before.supply.trans
      ((Nat.le_add_right ..).trans supplyBefore))
  have oldPointersBefore : C.oldPointers ≤ pointers := by
    have cap := below.hidden
    change T.old.hidden + OldCount ≤ pointers at cap
    omega
  have bankPointer : bank ≤ pointers := by
    have cap := fiberBefore.metadata
    have fit := fiberBefore.choices.compact
    rw [NativePreparedFiberMetadata.limit] at cap
    omega
  have childW (i : Fin Arcs) : mem (C.childWidths + i.val) = (ChildTape).lengths i := by
    rw [childWidthsAt]
    simpa only [FieldTape.lengths, childChoiceTape, Equiv.apply_symm_apply] using
      metadata.childWidths ((arcNumber Nodes out r).symm i)
  obtain ⟨a, prepare, ready, frame⟩ := NativePreparedFiberInputs.exec
    step N term S grid active source C Pcopy T G h bits mem fiberBefore graph rawBefore guess
    childW childInput oldAt childAt floorOld floorChild floorSupply
    (oldPointersBefore.trans pointerStart) dRoom maskSmall packed inputRoom
    (fun e => (oldBound e).trans older) supplyBound
  have in' := Image.congr_static_prefix step N term pointerInput static frame
  have meta' := GatherImage.congr_static_prefix step N term v metadata gatherStatic
    static.desc frame
  obtain ⟨y, run, read, offsets, extentAt, kept⟩ := NativePreparedSupplyGather.exec
    step N term S grid v T G hidden bits a.mem (NativePreparedChoiceInputs.arcChoiceWord
      step N term hidden) before supplyBefore below belowGather in'
    meta'
    (fun i c => (frame _ (by have := i.isLt; have := c.isLt; omega)).trans (slotImage i c))
    (fun i => (frame _ ((Nat.add_lt_add_left i.isLt _).trans_le depsStatic)).trans
      (departureImage i)) ready.absorbed ready.child
    (fun e => (ready.childEnd e).trans oldPointersBefore)
    ⟨(ready.old v).values, fun u s => ((ready.old v).intervals u s).trans oldPointersBefore⟩
    canonical positive ready.rawRange startAfter
    oldBound older childBound demandBound supplyBound paddedBound posPower posResolution small
    indexFit oldFit arcFit gridFit spanFit lookupRoom room ready.values
    (fun e side => (ready.oldEnd e side).trans oldPointersBefore)
  have later : ExecWithin w NativePreparedSupplyGather.code ⟨gather.regs, a.mem⟩ y gatherTicks :=
    run
  obtain ⟨z, both, regs, finalMem⟩ := NativeOrdered.followedBy_exec_right prepare later
  have live := (regs NativePreparedSupplyGather.gatheredExtent).trans extentAt
  refine ⟨NativePreparedFiberMetadata.fiber_charge_le step N term active U
    (fun e => (oldBound e).trans older) supplyBound, z, both, finalMem.symm ▸ read,
    finalMem.symm ▸ offsets, live, fun i lo hi => ?_⟩
  rw [finalMem, kept i lo (hi.trans_le bankPointer), frame i hi]

end NativePreparedFiberGather
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
