/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedPartyBankBounds
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyBanks
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedPartyInit
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedPartyBankReads
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedComputedGather

/-!
# The initialized party banks feed the fixed selected gather

The combined execution installs every raw pointer, enumerates the actual
visits, produces literal padded widths and offsets, and gathers the exact
typed words of the same selected contraction. No supplied intermediate
pointer image or ready request list is needed.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedPartyBanks

open Geometry SixPartyLayout NativeMotifInput PlacementTable WordRAM TerminalRecordGather
open Cslib.RotationMap.NativeRefreshPadding.Tape

/-- Gather scratch starts after all raw addresses and a uniform input-width allowance. -/
structure Scratch where
  widthBase : ℕ
  offsetBase : ℕ
  visitBase : ℕ
  compactBase : ℕ
  frames : ℕ
  limit : ℕ

/-- The public width, offset, visit, compact request and register-frame bands. -/
def scratch (base count : ℕ) : Scratch :=
  ⟨base, base + count, base + 2 * count, base + 5 * count, base + 9 * count, base + 20 * count⟩

-- The visit, compact and register-frame bands occupy three, four and eleven words per row.
private theorem scratch_bands {w base count : ℕ} (room : Fits w (scratch base count).limit) :
    let F := scratch base count
    F.offsetBase + count ≤ F.visitBase ∧
    F.visitBase + 3 * count ≤ F.compactBase ∧
    F.compactBase + 4 * count ≤ F.frames ∧
    Fits w (F.widthBase + count) ∧ Fits w (F.offsetBase + count) ∧
    Fits w (F.visitBase + 3 * count) ∧ Fits w (F.frames + 11 * count) := by
  dsimp only [scratch, Fits] at room ⊢
  omega

/-- Read-only gather metadata shares the pointer stage's immutable prefix. -/
structure GatherBelow (G : GatherInputs) (n j r out start : ℕ) : Prop where
  childInverse : G.child.inverse + (n * 2 ^ tagBits (2 ^ j)) * out * 2 ^ r ≤ start
  childWidths : G.child.widths + (n * 2 ^ tagBits (2 ^ j)) * out * 2 ^ r ≤ start
  oldInverse : G.oldInverse + n * 2 ^ j * 2 ^ shrinkBits j r ≤ start
  ownerSort : G.sortedOwners + 2 * (((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r) *
    (2 ^ (2 * 2 ^ j + 1) * 2 ^ j)) ≤ start
  partySort : G.sortedParty + 2 * (((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r) * localPartyCount j) ≤ start

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r))

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Q" => quarter D
local notation "P" => 3 * Q
local notation "Bundles" => bundleCount n j r
local notation "Motifs" => Bundles * P
local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "Sites" => Nodes * 2 ^ r
local notation "Fan" => 2 ^ (2 * 2 ^ j + 1) * 2 ^ j
local notation "ChildCount" => out + out
local notation "Old" => Fan * (D + D)
local notation "Party" => localPartyCount j
local notation "Prefix" => ChildCount + Old
local notation "Count" => ChildCount + (Old + Party)
local notation "siteV" => Equiv.symm (positionNumber (n * 2 ^ tagBits (2 ^ j)) r) v
local notation "eval" => step.preparedTerm N term S grid
local notation "child" => step.outputNumbering.network term.network
local notation "order" => step.allPreparedRecords v
local notation "layout(" h "," bits ")" =>
  PreparedContraction.sourceLayout (eval) siteV h bits (order)

/-- Exact graph and sorted owner/party readbacks of the actual selected site. -/
structure GatherImage (T : Inputs) (G : GatherInputs) (mem : ℕ → ℕ) : Prop where
  childInverse : ∀ e, mem (G.child.inverse + (arcNumber Nodes out r e).val) =
    (arcNumber Nodes out r (B.route.symm e)).val
  childWidths : ∀ e, mem (G.child.widths + (arcNumber Nodes out r e).val) = (child).width e
  ownerAt : ∀ i : Fin Fan, mem (G.sortedOwners + 2 * (v.val * Fan + i.val) + 1) =
    (positionNumber _ _ (step.sourceNumber v i).val).val
  oldInverse : ∀ e, mem (G.oldInverse + (arcNumber n D (shrinkBits j r) e).val) =
    (arcNumber n D (shrinkBits j r) (A.route.symm e)).val
  sortedAt : ∀ i : Fin Party, mem (G.sortedParty + 2 * (v.val * Party + i.val) + 1) =
    (step.partySortedOrdinal v i).val
  abWidth : ∀ i : Fin Motifs, mem (T.desc + i.val * 4 + 1) =
    term.order.demandAt (step.inputNetwork N).width (step.motifAt i) .ab
  cdWidth : ∀ i : Fin Motifs, mem (T.desc + i.val * 4 + 3) =
    term.order.demandAt (step.inputNetwork N).width (step.motifAt i) .cd

/-- The gather reads six separate immutable intervals. -/
theorem GatherImage.congr_regions {T : Inputs} {G : GatherInputs} {mem next : ℕ → ℕ}
    (image : GatherImage step N term v T G mem)
    (inverse : ∀ a, G.child.inverse ≤ a → a < G.child.inverse + Nodes * out * 2 ^ r →
      next a = mem a)
    (widths : ∀ a, a < G.child.widths + Nodes * out * 2 ^ r → next a = mem a)
    (owners : ∀ a, G.sortedOwners ≤ a → a < G.sortedOwners + 2 * (Sites * Fan) →
      next a = mem a)
    (old : ∀ a, a < G.oldInverse + n * D * H → next a = mem a)
    (parties : ∀ a, G.sortedParty ≤ a → a < G.sortedParty + 2 * (Sites * Party) →
      next a = mem a)
    (desc : ∀ a, a < T.desc + Motifs * 4 → next a = mem a) :
    GatherImage step N term v T G next := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    exact (inverse _ (Nat.le_add_right ..)
      (Nat.add_lt_add_left (arcNumber Nodes out r e).isLt _)).trans (image.childInverse e)
  · intro e
    exact (widths _ (Nat.add_lt_add_left (arcNumber Nodes out r e).isLt _)).trans
      (image.childWidths e)
  · intro i
    have bounds := NativePreparedPartyVisits.sorted_entry_bounds G.sortedOwners v i
    exact (owners _ bounds.1 bounds.2).trans (image.ownerAt i)
  · intro e
    exact (old _ (Nat.add_lt_add_left (arcNumber n D (shrinkBits j r) e).isLt _)).trans
      (image.oldInverse e)
  · intro i
    have bounds := NativePreparedPartyVisits.sorted_entry_bounds G.sortedParty v i
    exact (parties _ bounds.1 bounds.2).trans (image.sortedAt i)
  · intro i
    have il := i.isLt
    exact (desc _ (by omega)).trans (image.abWidth i)
  · intro i
    have il := i.isLt
    exact (desc _ (by omega)).trans (image.cdWidth i)

/-- Preserve exactly the graph and descriptor columns read by the gather. -/
theorem GatherImage.congr_static_prefix {T : Inputs} {G : GatherInputs} {start : ℕ}
    {mem next : ℕ → ℕ} (image : GatherImage step N term v T G mem)
    (before : GatherBelow G n j r out start) (descBefore : T.desc + Motifs * 4 ≤ start)
    (frame : ∀ a < start, next a = mem a) :
    GatherImage step N term v T G next :=
  image.congr_regions step N term v
    (fun k _ hk => frame k (hk.trans_le before.childInverse))
    (fun k hk => frame k (hk.trans_le before.childWidths))
    (fun k _ hk => frame k (hk.trans_le before.ownerSort))
    (fun k hk => frame k (hk.trans_le before.oldInverse))
    (fun k _ hk => frame k (hk.trans_le before.partySort))
    (fun k hk => frame k (hk.trans_le descBefore))

/-- All of the gather metadata survives the producer's input-prefix frame. -/
theorem GatherImage.congr_prefix {T : Inputs} {G : GatherInputs} {start : ℕ} {L : Layout}
    {mem next : ℕ → ℕ} (image : GatherImage step N term v T G mem)
    (before : GatherBelow G n j r out start) (below : Below T L n j r)
    (prefixEq : L.prefixBase = start) (frame : ∀ a < start, next a = mem a) :
    GatherImage step N term v T G next :=
  GatherImage.congr_static_prefix step N term v image before (below.desc.trans_eq prefixEq) frame

/-- A single fixed native program for initialized pointer production and the selected gather. -/
def fullGatherCode : Code .exact 559 :=
  NativeOrdered.followedBy initializedCode NativePreparedLevelComputedGather.code

/-- Archive length in the full gather's final register bank. -/
abbrev gatheredExtent : Fin 559 :=
  Fin.natAdd 332 NativePreparedLevelComputedGather.measuredExtent

/-- Start the two fixed stages with the same original physical input memory. -/
def fullGatherInitial (T : Inputs) (L : Layout) (G : GatherInputs)
    (F : Scratch) (res power : ℕ) (layout : Bool) (mem : ℕ → ℕ) : Data 559 :=
  NativeOrdered.banks (initializedInitial T L j r layout mem)
    (NativePreparedLevelComputedGather.initial (out := out) (gatherTables T L G) v
      F.visitBase F.compactBase F.frames F.widthBase F.offsetBase res power mem).regs

/-- Updating the input memory leaves all initial gather registers unchanged. -/
theorem fullGatherInitial_set_mem (T : Inputs) (L : Layout) (G : GatherInputs)
    (F : Scratch) (res power : ℕ) (layout : Bool) (mem next : ℕ → ℕ) :
    fullGatherInitial (out := out) v T L G F res power layout next =
      ⟨(fullGatherInitial (out := out) v T L G F res power layout mem).regs, next⟩ := by
  refine Data.ext ?_ rfl
  unfold fullGatherInitial initializedInitial initial NativeOrdered.banks
  dsimp only
  refine congrArg₂ Fin.append (congrArg₂ Fin.append rfl ?_) rfl
  exact congrArg₂ Fin.append rfl (congrArg₂ Fin.append rfl rfl)

/-- Feed the produced bank images directly to the native gather. -/
theorem gather_after_banks {w start oldWidth U W : ℕ} (T : Inputs) (G : GatherInputs)
    (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc Nodes out r) → BitString ((child).width a)) (mem next : ℕ → ℕ)
    (result : Result step N term T (levelLayout n j r start oldWidth)
      (blankMemory (levelLayout n j r start oldWidth) mem) next)
    (below : Below T (levelLayout n j r start oldWidth) n j r)
    (belowGather : GatherBelow G n j r out start)
    (metadata : GatherImage step N term v T G mem)
    (payload : Payload step N term S grid v T (levelLayout n j r start oldWidth) G h bits mem)
    (canonical : term.order = relativeBundleOrder step.geometry)
    (positive : 0 < P)
    (rawRange : InputPointerRange T G n j r out
      ((eval).outputBase siteV h bits (order) + (layout(h,bits)).extent) start mem)
    (startAfter : (eval).outputBase siteV h bits (order) + (layout(h,bits)).extent ≤ start)
    (oldBound : ∀ a, N.width a ≤ oldWidth) (older : oldWidth ≤ U)
    (childBound : ∀ a, (child).width a ≤ U)
    (demandBound : ∀ m e, term.order.demandAt (step.inputNetwork N).width m e ≤ U)
    (supplyBound : ∀ m e, term.width m e ≤ U)
    (paddedBound : ∀ key, (layout(h,bits)).width key ≤ W)
    (posPower : 0 < S.power) (posResolution : 0 < S.resolution)
    (gridFit : Fits w (U + (U + 1) * S.power)) (spanFit : Fits w (S.power * S.resolution))
    (lookupRoom : NativePreparedOldHalf.Room w ⟨G.sortedOwners, T.old.widths, G.oldInverse⟩
      (n * H) Sites Fan D H out)
    (room : Fits w (scratch ((levelLayout n j r start oldWidth).limit + U + 32) Count).limit) :
    let L := levelLayout n j r start oldWidth
    let F := scratch (L.limit + U + 32) Count
    ∃ y, ExecWithin w NativePreparedLevelComputedGather.code
      (NativePreparedLevelComputedGather.initial (out := out) (gatherTables T L G) v
        F.visitBase F.compactBase F.frames F.widthBase F.offsetBase S.resolution S.power next)
        y ((14 * W + 274) * Count + 26) ∧
      (∀ (key : step.Records siteV) (b : Fin ((layout(h,bits)).width key)),
        y.mem ((eval).gatheredAddress siteV h bits (order) key + b.val) =
          ((eval).sourceWords siteV h bits (order) key b).toNat) ∧
      (∀ i : Fin Count, y.mem (F.offsetBase + i.val) = ((layout(h,bits)).numberedSlice i).start) ∧
      y.regs NativePreparedLevelComputedGather.measuredExtent = (layout(h,bits)).extent ∧
      ∀ a, (eval).outputBase siteV h bits (order) + (layout(h,bits)).extent ≤ a →
        a < F.widthBase → y.mem a = next a := by
  intro L F
  let tables := gatherTables T L G
  let size := (layout(h,bits)).extent
  let floor := (eval).outputBase siteV h bits (order) + size
  let request := step.levelVisitRequest N term S grid v h bits tables next
  let xs := PreparedContraction.requestsIn siteV (order) (Equiv.refl _) request
  have prefixFrame (a : ℕ) (h : a < start) : next a = mem a :=
    originalFrame step N term result a (.inl h)
  have input := GatherImage.congr_prefix step N term v (L := L) metadata belowGather below
    rfl prefixFrame
  have widthsImage : NativePreparedPartyVisits.WidthImage step N term tables.party next :=
    ⟨input.abWidth, input.cdWidth, result.inputs.supply⟩
  have literal := reads_from_banks step N term S grid v T L G h bits mem next below
    canonical payload result
  have window := requestPointerRange step N term S grid v T G h bits mem next result
    below payload rawRange startAfter oldBound positive
  have width := requestOldWidth_le step N term S grid v tables h bits next widthsImage childBound
    (fun a => (oldBound a).trans older) demandBound supplyBound
  have write := step.levelVisitRequest_writes N term S grid v h bits tables next
  have both {q : Request} (hq : q ∈ xs) : floor ≤ q.src ∧
      q.src + q.old ≤ F.widthBase ∧ q.dst + q.padded ≤ (eval).outputBase siteV h bits (order) := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    let key := (order).symm i
    have addr := window key
    have old := width key
    have read := write key
    have bound : (request key).src + (request key).old ≤ L.limit + U :=
      Nat.add_le_add addr.2 old
    refine ⟨addr.1, bound.trans (Nat.le_add_right ..), ?_⟩
    change (request key).dst + (request key).padded ≤ _
    rw [read.address, read.width]
    unfold PreparedContraction.sourceAddress TerminalRecordGather.destination
      PreparedContraction.outputBase
    have endpoint := ((layout(h,bits)).numberedSlice (order key)).endpoint
    omega
  have floorStart : 3 * Count ≤ floor := by
    unfold floor PreparedContraction.outputBase
    omega
  have rawBefore (q : Request) (hq : q ∈ xs) : q.src + q.old ≤ F.widthBase := (both hq).2.1
  have startLimit : start ≤ L.limit := L.prefixBase_le_limit
  obtain ⟨offEnd, visitEnd, compactEnd, widthFit, offsetFit, visitFit, framesFit⟩ :=
    scratch_bands room
  have baseFit := widthFit.of_le (Nat.le_add_right F.widthBase Count)
  have limitNext : L.limit + 1 ≤ F.widthBase := Nat.add_le_add (Nat.le_add_right ..) (by decide)
  have startWidth := (Nat.add_le_add_right startLimit 1).trans limitNext
  have limitVisit : L.limit ≤ F.visitBase :=
    ((Nat.le_succ _).trans limitNext).trans (Nat.le_add_right ..)
  have startBase : start ≤ F.widthBase := (Nat.le_succ _).trans startWidth
  have startVisit := startLimit.trans limitVisit
  have floorRaw : floor ≤ F.widthBase := startAfter.trans startBase
  have outputFloor : (eval).outputBase siteV h bits (order) ≤ floor := Nat.le_add_right ..
  have ready : Ready w xs next := by
    apply step.levelVisitRequest_ready N term S grid v h bits tables next literal
    · exact fun q hq => baseFit.of_le (rawBefore q hq)
    · exact fun q hq => baseFit.of_le ((both hq).2.2.trans (outputFloor.trans floorRaw))
    · intro q hq r hr
      exact .inr (((both hr).2.2.trans outputFloor).trans (both hq).1)
  have desc : T.desc + 4 * Motifs ≤ start := by
    rw [Nat.mul_comm 4]
    exact below.desc
  have supply : T.supplyWidths + 8 * Motifs ≤ start := by
    rw [Nat.mul_comm 8]
    exact below.supplyWidths
  have rawEnd : L.raw + Motifs * 32 ≤ L.limit := Nat.le_refl _
  have visitBelow : NativePreparedLevelVisits.Before tables n j r out F.visitBase := by
    refine ⟨belowGather.childInverse.trans startVisit, payload.childBefore.trans startVisit,
      belowGather.childWidths.trans startVisit, belowGather.ownerSort.trans startVisit,
      below.widths.trans startVisit, belowGather.oldInverse.trans startVisit,
      below.hidden.trans startVisit, ?_⟩
    exact ⟨belowGather.partySort.trans startVisit, desc.trans startVisit,
      supply.trans startVisit, below.rom.trans startVisit, rawEnd.trans limitVisit⟩
  have sortedEnd : (preparedWidthTables tables v F.visitBase).sortedStart + 2 * Party ≤
      start + 1 := by
    have row := Nat.mul_le_mul_right Party v.isLt
    rw [Nat.succ_mul] at row
    have cap := belowGather.partySort
    change G.sortedParty + 2 * (v.val * Party) + 1 + 2 * Party ≤ start + 1
    omega
  have descEnd : T.desc + 4 * Motifs ≤ F.widthBase := desc.trans startBase
  have rom : T.rom + 128 ≤ start := below.rom
  have romEnd : T.rom + 128 ≤ F.widthBase := rom.trans startBase
  have constants : Fits w 32 := baseFit.of_le (Nat.le_add_left ..)
  have widthRoom : NativePreparedWidthScan.Room w (preparedWidthTables tables v F.visitBase)
      S.resolution S.power F.widthBase (Prefix + Party) Party Motifs := by
    rw [Nat.add_assoc]
    exact ⟨visitFit, baseFit.of_le (sortedEnd.trans startWidth), baseFit.of_le romEnd,
      baseFit.of_le descEnd, spanFit, widthFit, constants⟩
  have widthApart : NativePreparedWidthScan.Apart (preparedWidthTables tables v F.visitBase)
      F.widthBase (Prefix + Party) Party Motifs := by
    rw [Nat.add_assoc]
    exact ⟨.inr ((Nat.le_add_right ..).trans offEnd), .inl (sortedEnd.trans startWidth),
      .inl romEnd, .inl descEnd⟩
  -- A single disjointness proof works for every band starting at or after widthBase.
  have apart {k endAddr : ℕ} (q : Request) (hq : q ∈ xs) :
      q.src + q.old ≤ F.widthBase + k ∨ endAddr ≤ q.src :=
    .inl ((rawBefore q hq).trans (Nat.le_add_right ..))
  obtain ⟨y, run, read, offsets, extentAt, frame⟩ :=
    step.levelSource_computedGather_exec N term S grid v h bits tables next
    F.visitBase F.compactBase F.frames F.widthBase F.offsetBase ready
    input.childInverse input.childWidths input.ownerAt input.oldInverse result.inputs.widths
    input.sortedAt result.inputs.rom widthsImage visitBelow lookupRoom
    offEnd visitEnd compactEnd (fun q hq => floorStart.trans (both hq).1)
    apart apart apart apart
    demandBound supplyBound gridFit posPower posResolution widthRoom widthApart
    (fun q hq => .inl (rawBefore q hq)) floorRaw le_rfl framesFit offsetFit
    (constants.of_le (by decide))
  have clock := step.levelSource_computedGather_clock_le N term S grid v h bits tables next
    W paddedBound
  refine ⟨y, run.mono clock, read, offsets, extentAt, ?_⟩
  intro a ha lt
  have before {k endAddr : ℕ} : a < F.widthBase + k ∨ endAddr ≤ a :=
    .inl (lt.trans_le (Nat.le_add_right ..))
  apply frame a (floorStart.trans ha) (.inr ha) before (.inl lt) before before before
  intro q hq
  exact .inr ((both hq).2.2.trans (outputFloor.trans ha))

/-- Build every party pointer and gather the actual selected record words in one native run. -/
theorem fullGather_exec {w start oldWidth U W : ℕ} (T : Inputs) (G : GatherInputs)
    (h : step.PreparedHidden N term siteV)
    (bits : (a : Arc Nodes out r) → BitString ((child).width a)) (mem : ℕ → ℕ)
    (words : (a : Arc n D (shrinkBits j r)) → Bool → BitString (N.width a))
    (below : Below T (levelLayout n j r start oldWidth) n j r)
    (belowGather : GatherBelow G n j r out start)
    (pointerInput : Image step N term T mem)
    (metadata : GatherImage step N term v T G mem)
    (payload : Payload step N term S grid v T (levelLayout n j r start oldWidth) G h bits mem)
    (canonical : term.order = relativeBundleOrder step.geometry)
    (positive : 0 < P)
    (rawRange : InputPointerRange T G n j r out
      ((eval).outputBase siteV h bits (order) + (layout(h,bits)).extent) start mem)
    (startAfter : (eval).outputBase siteV h bits (order) + (layout(h,bits)).extent ≤ start)
    (oldBound : ∀ a, N.width a ≤ oldWidth) (older : oldWidth ≤ U)
    (childBound : ∀ a, (child).width a ≤ U)
    (demandBound : ∀ m e, term.order.demandAt (step.inputNetwork N).width m e ≤ U)
    (supplyBound : ∀ m e, term.width m e ≤ U)
    (paddedBound : ∀ key, (layout(h,bits)).width key ≤ W)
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
      NativePreparedABGatherRows.rawPointer (A := A) T.old (!outgoing) mem a + N.width a ≤ start) :
    let L := levelLayout n j r start oldWidth
    let F := scratch (L.limit + U + 32) Count
    ∃ (mid : Data 332) (y : Data 559), ExecWithin w fullGatherCode
      (fullGatherInitial (out := out) v T L G F S.resolution S.power step.layout mem)
      y ((9 * (L.motifs * 32) + 2 + L.ticks) + ((14 * W + 274) * Count + 26)) ∧
      Result step N term T L (blankMemory L mem) mid.mem ∧
      (∀ (key : step.Records siteV) (b : Fin ((layout(h,bits)).width key)),
        y.mem ((eval).gatheredAddress siteV h bits (order) key + b.val) =
          ((eval).sourceWords siteV h bits (order) key b).toNat) ∧
      (∀ i : Fin Count, y.mem (F.offsetBase + i.val) = ((layout(h,bits)).numberedSlice i).start) ∧
      y.regs gatheredExtent = (layout(h,bits)).extent ∧
      ∀ a, (eval).outputBase siteV h bits (order) + (layout(h,bits)).extent ≤ a →
        a < F.widthBase → y.mem a = mid.mem a := by
  intro L F
  have startLimit : start ≤ L.limit := L.prefixBase_le_limit
  have limitEq : F.limit = L.limit + U + 32 + 20 * Count := rfl
  have fullFit : Fits w F.limit := room
  have partyFit : Fits w L.limit := fullFit.of_le (by omega)
  have supplyFit : Fits w (T.supplyPayload + (step.supplyTape N term).extent) :=
    partyFit.of_le (payload.supplyBefore.trans startLimit)
  obtain ⟨mid, init, produced⟩ := initialized_exec step N term T mem words below pointerInput
    oldBound positive small indexFit oldFit arcFit partyFit supplyFit reads rawBefore
  obtain ⟨tail, run, read, offsets, extentAt, frame⟩ :=
    gather_after_banks step N term S grid v T G h bits mem mid.mem produced below belowGather
    metadata payload canonical positive rawRange startAfter
    oldBound older childBound demandBound supplyBound paddedBound posPower posResolution gridFit
    spanFit lookupRoom room
  obtain ⟨y, full, regs, memory⟩ := NativeOrdered.followedBy_exec_right init run
  have live := (regs NativePreparedLevelComputedGather.measuredExtent).trans extentAt
  exact ⟨mid, y, full, produced, memory.symm ▸ read, memory.symm ▸ offsets, live,
    memory.symm ▸ frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedPartyBanks
