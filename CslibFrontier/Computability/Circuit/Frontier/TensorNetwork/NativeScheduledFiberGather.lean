/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedFiberGather
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectedFiberCharge
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedFiberGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOwnerSchedule
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectedFiberCharge

/-!
# Gather one selected shrinking term from the recursive mask arena

The native backwards schedule supplies the child mask at the actual numbered
suffix. The original graph inputs, exact term, and private choice still feed
the full typed gather.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativeScheduledFiberGather

open Geometry SixPartyLayout NativeMotifInput WordRAM PlacementTable
open NativePreparedPartyBanks NativePreparedFiberGather
open NativeOwnerSchedule

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r))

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

/-- The complete gather reads the mask computed for this stage of the selected history. -/
theorem exec {w start oldWidth U W raw slots deps pointers bank rawChoice final arena ownerRows : ℕ}
    (T : Inputs) (G : GatherInputs)
    (source : NativePreparedFiberMetadata.Graph)
    (C : NativePreparedChoiceInputs.Arrays) (Pcopy : NativePreparedAbsorbedCopy.Tables)
    {total : ℕ} {whole : NativeOwnerSchedule.Path total final}
    (tail : NativeOwnerSchedule.Path (Nodes * 2 ^ r) final)
    (terminal : Fin final)
    (visit : (NativeOwnerSchedule.Path.cons (Step.shrink step ownerRows) tail).Suffix whole)
    (h : step.FiberChoice N term (tail.owns terminal))
    (bits : (a : Arc Nodes out r) → BitString ((child).width a)) (mem : ℕ → ℕ)
    (graph : NativePreparedFiberMetadata.GraphImage step N term source mem)
    (arenaMask : whole.Masks terminal arena mem)
    (maskAt : source.activity = tail.beginMask arena) (arenaEnd : arena + whole.space ≤ bank)
    (fiberBefore : NativePreparedFiberInputs.Before step N term source C Pcopy bank raw)
    (rawBefore : rawChoice + (step.fiberOldTape N (tail.owns terminal)).extent +
      (step.fiberAbsorbedTape N term (tail.owns terminal)).extent ≤ bank)
    (guess : ChoiceTapeAt (step.fiberChoiceBits N term (tail.owns terminal) h) rawChoice mem)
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
    (floorOld :
      (floor(step.extendFiberChoice N term (tail.owns terminal) h siteV,bits)) ≤ C.oldBits)
    (floorChild :
      (floor(step.extendFiberChoice N term (tail.owns terminal) h siteV,bits)) ≤ C.childBits)
    (floorSupply :
      (floor(step.extendFiberChoice N term (tail.owns terminal) h siteV,bits)) ≤ T.supplyPayload)
    (arenaStart : (floor(step.extendFiberChoice N term (tail.owns terminal) h siteV,bits)) ≤ arena)
    (startAfter : (floor(step.extendFiberChoice N term (tail.owns terminal) h siteV,bits)) ≤ start)
    (oldBound : ∀ a, N.width a ≤ oldWidth) (older : oldWidth ≤ U)
    (childBound : ∀ a, (child).width a ≤ U)
    (demandBound : ∀ m e, term.order.demandAt (step.inputNetwork N).width m e ≤ U)
    (supplyBound : ∀ m e, term.width m e ≤ U)
    (paddedBound : ∀ key,
      (layout(step.extendFiberChoice N term (tail.owns terminal) h siteV,bits)).width key ≤ W)
    (posPower : 0 < S.power) (posResolution : 0 < S.resolution)
    (small : Fits w 2) (indexFit : Fits w (2 * Bundles))
    (oldFit : Fits w (n * H)) (arcFit : Fits w (arcCount n j r))
    (gridFit : Fits w (U + (U + 1) * S.power)) (spanFit : Fits w (S.power * S.resolution))
    (lookupRoom : NativePreparedOldHalf.Room w ⟨G.sortedOwners, T.old.widths, G.oldInverse⟩
      (n * H) Sites Fan D H out)
    (room : Fits w (scratch ((levelLayout n j r start oldWidth).limit + U + 32) Count).limit)
    (dRoom : Fits w (D + D)) (maskSmall : Fits w 32) (packed : Fits w (2 ^ 20))
    (inputRoom : Fits w (raw + (tape).extent)) :
    let hidden := step.extendFiberChoice N term (tail.owns terminal) h
    let L := levelLayout n j r start oldWidth
    let F := scratch (L.limit + U + 32) Count
    let witness := NativePreparedFiberInputs.initial step N term (tail.owns terminal) source C Pcopy
      bank rawChoice raw mem
    let gather := gatherInitial step N term S v T G raw slots deps pointers L F mem
    let inputTicks := NativePreparedFiberInputs.ticks OldCount Arcs AbsCount
      (OldTape).extent (AbsTape).extent Motifs (tape).extent U
    let gatherTicks := ticks Motifs Retained (tape).extent L.ticks Count U W
    ((step.fiberOldTape N (tail.owns terminal)).extent +
      (step.fiberAbsorbedTape N term (tail.owns terminal)).extent ≤
      ((NativePreparedFiberMetadata.activeOld step (tail.owns terminal)).card +
        (NativePreparedFiberMetadata.activeAbsorbed step (tail.owns terminal)).card) * U) ∧
    ∃ y, ExecWithin w NativePreparedFiberGather.code (NativeOrdered.banks witness gather.regs) y
      (inputTicks + gatherTicks) ∧
      (∀ (key : step.Records siteV) (b : Fin ((layout(hidden siteV,bits)).width key)),
        y.mem ((eval).gatheredAddress siteV (hidden siteV) bits (order) key + b.val) =
          ((eval).sourceWords siteV (hidden siteV) bits (order) key b).toNat) ∧
      (∀ i : Fin Count,
        y.mem (F.offsetBase + i.val) = ((layout(hidden siteV,bits)).numberedSlice i).start) ∧
      y.regs gatheredExtent = (layout(hidden siteV,bits)).extent ∧
      whole.Masks terminal arena y.mem ∧
      ∀ a, (floor(hidden siteV,bits)) ≤ a → a < bank → y.mem a = mem a := by
  have present : NativePreparedFiberMetadata.Inputs step N term (tail.owns terminal) source mem :=
    ⟨graph, by rw [maskAt]; exact (arenaMask.suffix visit).2.owns⟩
  obtain ⟨charge, y, run, bitsAt, offsets, extentAt, frame⟩ := NativePreparedFiberGather.exec
    step N term S grid v (tail.owns terminal)
    T G source C Pcopy h bits mem present fiberBefore rawBefore guess childInput oldAt childAt
    childWidthsAt static gatherStatic slotsStatic depsStatic before supplyBefore below belowGather
    pointerInput metadata slotImage departureImage canonical positive floorOld floorChild
    floorSupply startAfter oldBound older childBound demandBound supplyBound paddedBound posPower
    posResolution small indexFit oldFit arcFit gridFit spanFit lookupRoom room dRoom maskSmall
    packed inputRoom
  exact ⟨charge, y, run, bitsAt, offsets, extentAt,
    arenaMask.congr (fun a lo hi => frame a (arenaStart.trans lo) (hi.trans_le arenaEnd)), frame⟩

end NativeScheduledFiberGather
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
