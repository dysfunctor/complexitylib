/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyPayload
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyPayload
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyBanks
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedPartyBankReads
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelReady

/-!
# The prepared gather with generated retained and absorbed payloads

The original assignment and physical graph records feed the supply producer.
Its framed output supplies both raw payload families to the same native
pointer builder and selected gather.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
namespace NativePreparedSupplyGather

open Geometry SixPartyLayout NativeMotifInput WordRAM PlacementTable
open NativePreparedPartyBanks

/-- Supply preparation, party pointer production and typed record gather. -/
def code : Code .exact 593 :=
  NativeOrdered.followedBy NativePreparedSupplyPayload.code fullGatherCode

/-- Live extent of the finished compact gathered payload. -/
abbrev gatheredExtent : Fin 593 := Fin.natAdd 34 NativePreparedPartyBanks.gatheredExtent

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

/-- The original selected old half-wire bits and their immutable raw intervals. -/
structure OldInput (T : Inputs) (mem : ℕ → ℕ) (limit : ℕ)
    (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc Nodes out r) → BitString ((child).width a)) : Prop where
  values : step.RawOldHalfImage N term S grid v h bits T.old.hidden mem
  intervals : ∀ (u : {u // step.place u = siteV}) (s : Fin D ⊕ Fin D),
    let word := (eval).sourceWord siteV h bits (step.halfKey siteV u s)
    let i := (positionNumber n (shrinkBits j r) u.val).val * (D + D) + (finSumFinEquiv s).val
    mem (T.old.hidden + i) + word.fst ≤ limit

private theorem oldRawIndex_lt (p : Fin (n * H)) (s : Fin D ⊕ Fin D) :
    p.val * (D + D) + (finSumFinEquiv s).val < n * H * (D + D) := by
  simpa only [Nat.mul_comm (D + D)] using
    Nat.mul_add_lt_mul_of_lt_of_lt p.isLt (finSumFinEquiv s).isLt

variable {step N term S grid v} in
/-- A prefix containing the old pointers and their words preserves both parts of the input. -/
theorem OldInput.congr_below {T : Inputs} {mem next : ℕ → ℕ} {limit cutoff : ℕ}
    {h : step.PreparedHidden N term siteV}
    {bits : (a : Arc Nodes out r) → BitString ((child).width a)}
    (source : OldInput step N term S grid v T mem limit h bits)
    (table : T.old.hidden + n * H * (D + D) ≤ cutoff) (data : limit ≤ cutoff)
    (frame : ∀ a < cutoff, next a = mem a) :
    OldInput step N term S grid v T next limit h bits := by
  refine ⟨RawOldHalfImage.congr_below step N term S grid v h bits source.values table
    (fun u s => (source.intervals u s).trans data) frame, ?_⟩
  intro u s
  have good := oldRawIndex_lt (positionNumber n (shrinkBits j r) u.val) s
  dsimp only
  rw [frame _ ((Nat.add_lt_add_left good _).trans_le table)]
  exact source.intervals u s

private theorem below_mono {T : Inputs} {L L' : NativePreparedPartyBanks.Layout}
    (h : Below T L n j r)
    (room : L.prefixBase ≤ L'.prefixBase) : Below T L' n j r :=
  ⟨h.graph.mono room,
    h.routes.trans room, h.widths.trans room, h.hidden.trans room, h.ordered.trans room,
    h.desc.trans room, h.rom.trans room, h.supplyWidths.trans room⟩

private theorem gatherBelow_mono {G : GatherInputs} {lo hi : ℕ}
    (h : GatherBelow G n j r out lo) (b : lo ≤ hi) : GatherBelow G n j r out hi :=
  ⟨h.childInverse.trans b, h.childWidths.trans b, h.oldInverse.trans b,
    h.ownerSort.trans b, h.partySort.trans b⟩

/-- Both passes use the same numbered child raw pointer bank. -/
def supplyArrays (G : GatherInputs) (slots deps pointers : ℕ) :
    NativePreparedRetainedCopy.Arrays := ⟨slots, deps, G.child.raw, pointers⟩

/-- One native execution produces both kinds of supply payload and gathers the full typed
selected contraction words for the actual recursive hidden choices. -/
theorem exec {w start oldWidth U W raw slots deps pointers : ℕ} (T : Inputs) (G : GatherInputs)
    (hidden : step.LevelHiddenAssignment N term)
    (bits : (a : Arc Nodes out r) → BitString ((child).width a)) (mem : ℕ → ℕ)
    (words : (a : Arc n D (shrinkBits j r)) → Bool → BitString (N.width a))
    (before : NativePreparedSupplyPayload.Before (supplyArrays G slots deps pointers)
      T.supplyWidths raw T.supplyPayload Motifs Slots Arcs (tape).extent)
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
    (privateImage : step.AbsorbedInputImage N term hidden raw mem)
    (childRead : step.RawChildImage N term bits G.child.raw mem)
    (childData : ∀ a : Arc Nodes out r,
      mem (G.child.raw + (arcNumber Nodes out r a).val) + (child).width a ≤ pointers)
    (old : OldInput step N term S grid v T mem pointers (hidden siteV) bits)
    (canonical : term.order = relativeBundleOrder step.geometry)
    (positive : 0 < P)
    (rawRange : InputPointerRange T G n j r out (floor(hidden siteV,bits)) start mem)
    (startAfter : (floor(hidden siteV,bits)) ≤ start)
    (oldBound : ∀ a, N.width a ≤ oldWidth) (older : oldWidth ≤ U)
    (childBound : ∀ a, (child).width a ≤ U)
    (demandBound : ∀ m e, term.order.demandAt (step.inputNetwork N).width m e ≤ U)
    (supplyBound : ∀ m e, term.width m e ≤ U)
    (paddedBound : ∀ key, (layout(hidden siteV,bits)).width key ≤ W)
    (posPower : 0 < S.power) (posResolution : 0 < S.resolution)
    (small : Fits w 2) (indexFit : Fits w (2 * Bundles))
    (oldFit : Fits w (n * H)) (arcFit : Fits w (arcCount n j r))
    (gridFit : Fits w (U + (U + 1) * S.power)) (spanFit : Fits w (S.power * S.resolution))
    (lookupRoom : NativePreparedOldHalf.Room w ⟨G.sortedOwners, T.old.widths, G.oldInverse⟩
      (n * H) Sites Fan D H out)
    (room : Fits w (scratch ((levelLayout n j r start oldWidth).limit + U + 32) Count).limit)
    (reads : ∀ (a : Arc n D (shrinkBits j r)) (outgoing : Bool) (bit : Fin (N.width a)),
      mem (NativePreparedABGatherRows.rawPointer (A := A) T.old (!outgoing) mem a + bit.val) =
        (words a outgoing bit).toNat)
    (rawBefore : ∀ (a : Arc n D (shrinkBits j r)) (outgoing : Bool),
      NativePreparedABGatherRows.rawPointer (A := A) T.old (!outgoing) mem a + N.width a ≤
        pointers) :
    let L := levelLayout n j r start oldWidth
    let F := scratch (L.limit + U + 32) Count
    let prep := NativePreparedSupplyPayload.initial (supplyArrays G slots deps pointers)
      T.supplyWidths raw T.supplyPayload Motifs Retained (tape).extent mem
    let gather := fullGatherInitial (out := out) v T L G F S.resolution S.power step.layout mem
    let prepTicks := (8 * (Motifs * 8) + 2) + (7 * (tape).extent + 4) +
      (Retained * (7 * U + 26) + 2)
    let gatherTicks := (9 * (L.motifs * 32) + 2 + L.ticks) + ((14 * W + 274) * Count + 26)
    ∃ y, ExecWithin w code (NativeOrdered.banks prep gather.regs) y (prepTicks + gatherTicks) ∧
      (∀ (key : step.Records siteV) (b : Fin ((layout(hidden siteV,bits)).width key)),
        y.mem ((eval).gatheredAddress siteV (hidden siteV) bits (order) key + b.val) =
          ((eval).sourceWords siteV (hidden siteV) bits (order) key b).toNat) ∧
      (∀ i : Fin Count,
        y.mem (F.offsetBase + i.val) = ((layout(hidden siteV,bits)).numberedSlice i).start) ∧
      y.regs gatheredExtent = (layout(hidden siteV,bits)).extent ∧
      ∀ a, (floor(hidden siteV,bits)) ≤ a → a < pointers → y.mem a = mem a := by
  intro L F prep gather prepTicks gatherTicks
  let Tcopy := supplyArrays G slots deps pointers
  have pLe : pointers ≤ T.supplyPayload := (Nat.le_add_right ..).trans before.supply
  have pStart : pointers ≤ start :=
    pLe.trans ((Nat.le_add_right ..).trans supplyBefore)
  have startLimit : start ≤ L.limit := L.prefixBase_le_limit
  have widthBase : F.widthBase = L.limit + U + 32 := rfl
  have limit : F.limit = F.widthBase + 20 * Count := rfl
  have fullFit : Fits w F.limit := room
  have baseFit : Fits w (T.supplyPayload + (tape).extent) :=
    fullFit.of_le (supplyBefore.trans (by omega))
  have retainedCount : Retained ≤ Arcs := by
    have eq := step.slotRow_count
    omega
  have ordinaryCount : Fits w Arcs := by
    have size := before.childTable
    change G.child.raw + Arcs ≤ pointers at size
    exact fullFit.of_le (by omega)
  obtain ⟨pre, build, _, retained, absorbed, preFrame⟩ :=
    NativePreparedSupplyPayload.exec step N term Tcopy hidden bits mem before pointerInput.supply
      slotImage departureImage privateImage childRead childData childBound
      (small.of_le (by decide)) (ordinaryCount.of_le retainedCount) baseFit
  have frame (a : ℕ) (ha : a < pointers) : pre.mem a = mem a :=
    preFrame a (.inl ha) (.inl (ha.trans_le pLe))
  have table {base count i : ℕ} (endBefore : base + count ≤ pointers) (hi : i < count) :
      pre.mem (base + i) = mem (base + i) :=
    frame _ ((Nat.add_lt_add_left hi base).trans_le endBefore)
  obtain ⟨childRead', childEnd⟩ := NativePreparedSupplyPayload.childImage_of_prefix step N term
    childRead childData before.childTable le_rfl frame
  have old' := old.congr_below below.hidden le_rfl frame
  have fresh : Payload step N term S grid v T L G (hidden siteV) bits pre.mem :=
    ⟨retained, absorbed v, childRead', old'.values, supplyBefore,
      before.childTable.trans pStart, fun a => (childEnd a).trans pStart,
      fun u s => (old'.intervals u s).trans pStart⟩
  have range' : InputPointerRange T G n j r out (floor(hidden siteV,bits)) start pre.mem := by
    refine ⟨?_, ?_, rawRange.supply⟩
    · intro i hi
      rw [table below.hidden hi]
      exact rawRange.old i hi
    · intro i hi
      rw [table (base := G.child.raw) before.childTable hi]
      exact rawRange.child i hi
  have in' := Image.congr_prefix step N term pointerInput below frame
  have meta' := GatherImage.congr_prefix step N term v metadata belowGather below rfl frame
  have earlier : Below T L n j r := below_mono below pStart
  have earlierG : GatherBelow G n j r out start := gatherBelow_mono belowGather pStart
  have reads' (a : Arc n D (shrinkBits j r)) (side : Bool) (i : Fin (N.width a)) :
      pre.mem (NativePreparedABGatherRows.rawPointer (A := A) T.old (!side) pre.mem a + i.val) =
        (words a side i).toNat :=
    (NativePreparedABGatherRows.rawBit_of_prefix below.hidden frame (rawBefore a side) i).trans
      (reads a side i)
  obtain ⟨mid, tail, gatherRun, result, read, offset, extentAt, tailFrame⟩ :=
    fullGather_exec step N term S grid v T G (hidden siteV) bits pre.mem words earlier earlierG
      in' meta' fresh canonical positive range' startAfter oldBound older childBound demandBound
      supplyBound paddedBound posPower posResolution small indexFit oldFit arcFit gridFit spanFit
      lookupRoom room reads' (fun a side => by
        rw [NativePreparedABGatherRows.rawPointer_of_prefix below.hidden frame]
        exact (rawBefore a side).trans pStart)
  have same := fullGatherInitial_set_mem (out := out) v T L G F S.resolution S.power
    step.layout mem pre.mem
  replace gatherRun := same ▸ gatherRun
  obtain ⟨y, run, regs, memory⟩ :=
    NativeOrdered.followedBy_exec_right (regs := gather.regs) build gatherRun
  have live := (regs NativePreparedPartyBanks.gatheredExtent).trans extentAt
  refine ⟨y, run, memory.symm ▸ read, memory.symm ▸ offset, live, ?_⟩
  intro a low high
  have belowGatherWrites : a < F.widthBase := by omega
  rw [memory, tailFrame a low belowGatherWrites]
  exact (originalFrame step N term result _ (.inl (high.trans_le pStart))).trans (frame a high)

end NativePreparedSupplyGather
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
