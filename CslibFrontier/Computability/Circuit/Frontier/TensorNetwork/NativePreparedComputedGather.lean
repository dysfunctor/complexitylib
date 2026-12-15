/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedWidthScan
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedWidthScan
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedDescriptors
import all CslibFrontier.Computability.WordRAM.Trace.NativeClockOutputTape

/-!
# Selected native gather with generated padded widths

The actual visit rows feed the fixed width scan and then the mixed-field
source producer. All three execute in the same memory on the same selected
network and hidden assignment.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout SixPartyLayout.NativeMotifInput WordRAM PlacementTable
open Cslib.RotationMap.NativeRefreshPadding.Tape
open NativePreparedWidthScan

namespace NativePreparedLevelComputedGather

local notation "visitRegs" => 17 + (35 + 27)
local notation "gatherRegs" => 22 + (14 + (11 + (15 + 32)))

/-- The computed gather retains the descriptor scan's measured extent. -/
abbrev measuredExtent : Fin (visitRegs + (54 + gatherRegs)) :=
  Fin.natAdd visitRegs (Fin.natAdd 54 (NativePreparedDescriptors.measuredExtent.castAdd _))

/-- Fixed native enumeration, source construction and typed gather for one shrinking level. -/
def code : Code .exact (visitRegs + (54 + gatherRegs)) :=
  NativeOrdered.followedBy NativePreparedLevelVisits.code
    (NativeOrdered.followedBy NativePreparedWidthScan.code
      (NativeOrdered.followedBy NativePreparedDescriptors.withOffsets
        PreparedContraction.orderedSourceCode))

variable {n j r out : ℕ}

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "Sites" => Nodes * 2 ^ r
local notation "Fan" => 2 ^ (2 * 2 ^ j + 1) * 2 ^ j
local notation "Child" => out + out
local notation "Old" => Fan * (D + D)
local notation "Party" => localPartyCount j
local notation "Count" => Child + (Old + Party)

/-- Start with the actual raw input tables, literal field widths and selected vertex. -/
def initial (T : NativePreparedLevelVisits.Tables) (v : Fin Sites)
    (visitBase compactBase frames widthBase offsetBase res power : ℕ) (mem : ℕ → ℕ) :
    Data (visitRegs + (54 + gatherRegs)) :=
  let gather := NativePreparedDescriptors.gatherInitial widthBase offsetBase Count mem
  let execute := NativeOrdered.banks (Cslib.RotationMap.NativeRefreshPadding.Tape.initial
    frames Count mem) gather.regs
  let expand := NativeOrdered.banks (NativePreparedRequestFrames.initial compactBase frames
    Count mem) execute.regs
  let lookup := NativeOrdered.banks (NativePreparedRequestLookup.initial visitBase compactBase
    Count mem) expand.regs
  let prepared := NativeOrdered.banks (NativePreparedDescriptors.withOffsetsInitial widthBase
    offsetBase Count mem) lookup.regs
  let widths := NativePreparedWidthScan.initial (preparedWidthTables T v visitBase)
    (Child + Old) res power widthBase ((Child + Old) + Party) mem
  NativeOrdered.banks (NativePreparedLevelVisits.initial (out := out) T v visitBase mem)
    (NativeOrdered.banks widths prepared.regs).regs

end NativePreparedLevelComputedGather

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r))

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Nodes" => n * 2 ^ tagBits (2 ^ j)
local notation "Sites" => Nodes * 2 ^ r
local notation "Fan" => 2 ^ (2 * 2 ^ j + 1) * 2 ^ j
local notation "Child" => out + out
local notation "Old" => Fan * (D + D)
local notation "Party" => localPartyCount j
local notation "Count" => Child + (Old + Party)
local notation "Motifs" => bundleCount n j r * (3 * quarter (2 ^ j))
local notation "Prefix" => Child + Old
local notation "site" => Equiv.symm (positionNumber (n * 2 ^ tagBits (2 ^ j)) r) v
local notation "order" => step.allPreparedRecords v
local notation "eval" => step.preparedTerm N term S grid
local notation "child" => step.outputNumbering.network term.network

local notation "layout(" h "," bits ")" =>
  PreparedContraction.sourceLayout (eval) site h bits (order)
local notation "output(" h "," bits ")" => PreparedContraction.outputBase (eval) site h bits (order)
local notation "request(" h "," bits "," T "," mem ")" =>
  step.levelVisitRequest N term S grid v h bits T mem
local notation "requests(" h "," bits "," T "," mem ")" =>
  PreparedContraction.requestsIn site (order) (Equiv.refl _) (request(h,bits,T,mem))

/-- The native selected level starts with its true graph and raw banks and returns every typed
gathered prepared word, enumerating all visits in the same fixed program. -/
theorem levelSource_computedGather_exec {w U : ℕ} (h : step.PreparedHidden N term site)
    (bits : (a : Arc Nodes out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (mem : ℕ → ℕ)
    (visitBase compactBase frames widthBase offsetBase : ℕ)
    (ready : Ready w (requests(h,bits,T,mem)) mem)
    (childInverse : ∀ e, mem (T.child.inverse + (arcNumber Nodes out r e).val) =
      (arcNumber Nodes out r (B.route.symm e)).val)
    (childWidths : ∀ e, mem (T.child.widths + (arcNumber Nodes out r e).val) = (child).width e)
    (ownerAt : ∀ i : Fin Fan, mem (T.old.owners + 2 * (v.val * Fan + i.val) + 1) =
      (positionNumber _ _ (step.sourceNumber v i).val).val)
    (oldInverse : ∀ e, mem (T.old.inverse + (arcNumber n D (shrinkBits j r) e).val) =
      (arcNumber n D (shrinkBits j r) (A.route.symm e)).val)
    (oldWidths : ∀ e, mem (T.old.widths + (arcNumber n D (shrinkBits j r) e).val) = N.width e)
    (sortedAt : ∀ i : Fin Party, mem (T.party.party.sorted + 2 * (v.val * Party + i.val) + 1) =
      (step.partySortedOrdinal v i).val)
    (romAt : PartyRecordOrder.NativeRom.Stored step.layout T.party.party.rom mem)
    (image : NativePreparedPartyVisits.WidthImage step N term T.party mem)
    (before : NativePreparedLevelVisits.Before T n j r out visitBase)
    (lookupRoom : NativePreparedOldHalf.Room w T.old (n * H) Sites Fan D H out)
    (visitAfter : offsetBase + Count ≤ visitBase)
    (visitBefore : visitBase + 3 * Count ≤ compactBase)
    (compactBefore : compactBase + 4 * Count ≤ frames)
    (rawAfter : ∀ q ∈ requests(h,bits,T,mem), 3 * Count ≤ q.src)
    (rawApartOffset : ∀ q ∈ requests(h,bits,T,mem),
      q.src + q.old ≤ offsetBase ∨ offsetBase + Count ≤ q.src)
    (rawApartVisit : ∀ q ∈ requests(h,bits,T,mem),
      q.src + q.old ≤ visitBase ∨ visitBase + 3 * Count ≤ q.src)
    (rawApartCompact : ∀ q ∈ requests(h,bits,T,mem),
      q.src + q.old ≤ compactBase ∨ compactBase + 4 * Count ≤ q.src)
    (rawApartFrames : ∀ q ∈ requests(h,bits,T,mem),
      q.src + q.old ≤ frames ∨ frames + 11 * Count ≤ q.src)
    (oldBound : ∀ m e, term.order.demandAt (step.inputNetwork N).width m e ≤ U)
    (newBound : ∀ m e, term.width m e ≤ U)
    (gridFit : Fits w (U + (U + 1) * S.power))
    (posPower : 0 < S.power) (posResolution : 0 < S.resolution)
    (widthRoom : NativePreparedWidthScan.Room w (preparedWidthTables T v visitBase)
      S.resolution S.power widthBase (Prefix + Party) Party Motifs)
    (widthApart : NativePreparedWidthScan.Apart (preparedWidthTables T v visitBase)
      widthBase (Prefix + Party) Party Motifs)
    (rawApartWidth : ∀ q ∈ requests(h,bits,T,mem),
      q.src + q.old ≤ widthBase ∨ widthBase + Count ≤ q.src)
    (widthAfter : output(h,bits) + (layout(h,bits)).extent ≤ widthBase)
    (offAfter : widthBase + Count ≤ offsetBase)
    (framesFit : Fits w (frames + 11 * Count)) (offFit : Fits w (offsetBase + Count))
    (one : Fits w 1) :
    let visitTicks := (24 * Child + 2) + ((56 * Old + 2) + (38 * Party + 2))
    let widthTicks := 67 * (Prefix + Party) + 2
    let gatherTicks := 23 * Count + 5 + (24 * Count + 2 + (36 * Count + 2 +
      (ticks (requests(h,bits,T,mem)) + (7 * (layout(h,bits)).extent + 36 * Count + 7))))
    ∃ y, ExecWithin w NativePreparedLevelComputedGather.code
      (NativePreparedLevelComputedGather.initial (out := out) T v visitBase compactBase frames
        widthBase offsetBase S.resolution S.power mem) y (visitTicks + (widthTicks + gatherTicks)) ∧
      (∀ (key : step.Records site) (b : Fin ((layout(h,bits)).width key)),
        y.mem ((eval).gatheredAddress site h bits (order) key + b.val) =
          ((eval).sourceWords site h bits (order) key b).toNat) ∧
      (∀ i : Fin Count, y.mem (offsetBase + i.val) = ((layout(h,bits)).numberedSlice i).start) ∧
      y.regs NativePreparedLevelComputedGather.measuredExtent = (layout(h,bits)).extent ∧
      ∀ a, 3 * Count ≤ a → (a < output(h,bits) ∨ output(h,bits) + (layout(h,bits)).extent ≤ a) →
        (a < offsetBase ∨ offsetBase + Count ≤ a) →
        (a < widthBase ∨ widthBase + Count ≤ a) →
        (a < visitBase ∨ visitBase + 3 * Count ≤ a) →
        (a < frames ∨ frames + 11 * Count ≤ a) →
        (a < compactBase ∨ compactBase + 4 * Count ≤ a) →
        (∀ q ∈ requests(h,bits,T,mem), a < q.dst ∨ q.dst + q.padded ≤ a) → y.mem a = mem a := by
  intro visitTicks widthTicks gatherTicks
  have coord : Fits w Count := offFit.of_le (Nat.le_add_left ..)
  have visitFit : Fits w (visitBase + 3 * Count) := framesFit.of_le (by omega)
  obtain ⟨a, enum, atVisit, enumFrame⟩ := NativePreparedLevelVisits.exec step N (child) T v mem
    childInverse childWidths ownerAt oldInverse oldWidths sortedAt romAt before lookupRoom
    visitFit coord
  have unchanged (d : ℕ) (hd : d < visitBase) := enumFrame d (.inl hd)
  have rom' := romAt.congr_prefix before.party.rom unchanged
  have sorted' (i : Fin Party) :
      a.mem (T.party.party.sorted + 2 * (v.val * Party + i.val) + 1) =
        (step.partySortedOrdinal v i).val := by
    have low :=
      (NativePreparedPartyVisits.sorted_entry_bounds _ v i).2.trans_le before.party.sorted
    exact (unchanged _ low).trans (sortedAt i)
  have image' : NativePreparedPartyVisits.WidthImage step N term T.party a.mem := by
    refine ⟨fun m => ?_, fun m => ?_, fun m e => ?_⟩
    · exact (unchanged _ (before.party.descriptor_lt m (by decide : 1 < 4))).trans (image.ab m)
    · exact (unchanged _ (before.party.descriptor_lt m (by decide : 3 < 4))).trans (image.cd m)
    · exact (unchanged _ (before.party.supply_lt m
        (NativeAdmission.supplyOrder.symm e).isLt)).trans (image.supply m e)
  have partyVisit (i : Fin Party) :
      a.mem (visitBase + 3 * (Prefix + i.val) + 2) =
        NativePreparedPartyVisits.words step T.party v mem i 2 := by
    have read := atVisit (.inr (.inr (step.orderedPartyRows v i))) 2
    rw [step.allPreparedRecords_party v i] at read
    change _ = NativePreparedPartyVisits.words step T.party v mem
      ((step.orderedPartyRows v).symm (step.orderedPartyRows v i)) 2 at read
    rw [Equiv.symm_apply_apply] at read
    exact read
  have fitGrid := step.preparedWidthGridFits N term v T visitBase mem a.mem partyVisit
    sorted' image' image oldBound newBound gridFit
  obtain ⟨b, runWidth, widths', frameWidth⟩ := step.preparedWidthScan_exec N term S grid v h bits
    T visitBase widthBase mem a.mem (fun key => atVisit key 2) sorted' rom' image' image
    widthRoom widthApart posPower posResolution fitGrid
  have frameWidth' d (gap : d < widthBase ∨ widthBase + Count ≤ d) : b.mem d = a.mem d :=
    frameWidth d (by simpa only [Nat.add_assoc] using gap)
  have ready' := ready.congr_apart enumFrame rawApartVisit
  have ready'' := ready'.congr_apart frameWidth' rawApartWidth
  have actual (i : Fin Count) (j : Fin 3) :
      b.mem (visitBase + 3 * i.val + j.val) =
        ![i.val, (request(h,bits,T,mem) ((order).symm i)).src,
          (request(h,bits,T,mem) ((order).symm i)).old] j := by
    rw [frameWidth' _ (.inr (by omega))]
    have words := step.levelVisitRequest_words N term S grid v h bits T mem image ((order).symm i)
    simpa only [Equiv.apply_symm_apply] using (atVisit ((order).symm i) j).trans (congrFun words j)
  have writes := step.levelVisitRequest_writes N term S grid v h bits T mem
  obtain ⟨g, run, read, offsets, extentAt, gatherFrame⟩ :=
    (eval).orderedSource_fromWidths_exec site h bits (order) (Equiv.refl _)
      (request(h,bits,T,mem)) visitBase compactBase frames widthBase offsetBase b.mem writes ready''
      (fun i => actual i 0) (fun i => actual i 1) (fun i => actual i 2)
      visitAfter visitBefore compactBefore rawAfter rawApartOffset rawApartCompact rawApartFrames
      widths' widthAfter offAfter framesFit offFit one
  obtain ⟨c, rest, tailRegs, gView⟩ := NativeOrdered.followedBy_exec_right runWidth run
  obtain ⟨y, full, regs, yMem⟩ := NativeOrdered.followedBy_exec_right enum rest
  have final : y.mem = g.mem := yMem.trans gView
  have live : y.regs NativePreparedLevelComputedGather.measuredExtent = (layout(h,bits)).extent :=
    (regs _).trans ((tailRegs _).trans extentAt)
  refine ⟨y, full, fun key i => (congrFun final _).trans (read key i),
    fun i => (congrFun final _).trans (offsets i), live, ?_⟩
  intro a above outGap offGap widthGap visitGap frameGap compactGap writesGap
  rw [final, gatherFrame a above outGap offGap frameGap compactGap writesGap,
    frameWidth' a widthGap, enumFrame a visitGap]

/-- The extra width producer adds one linear pass to the exact typed gather clock. -/
theorem levelSource_computedGather_clock_le (h : step.PreparedHidden N term site)
    (bits : (a : Arc Nodes out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (mem : ℕ → ℕ)
    (W : ℕ) (bounded : ∀ key, (layout(h,bits)).width key ≤ W) :
    ((24 * Child + 2) + ((56 * Old + 2) + (38 * Party + 2))) +
      ((67 * (Prefix + Party) + 2) +
      (23 * Count + 5 + (24 * Count + 2 + (36 * Count + 2 +
        (ticks (requests(h,bits,T,mem)) + (7 * (layout(h,bits)).extent + 36 * Count + 7)))))) ≤
      (14 * W + 274) * Count + 26 := by
  have bound := step.levelSource_gather_clock_le N term S grid v h bits T mem W bounded
  have ideal := Nat.add_le_add_left bound (67 * (Prefix + Party) + 2)
  calc
    _ ≤ (67 * (Prefix + Party) + 2) + ((14 * W + 207) * Count + 24) := by
      omega
    _ = _ := by ring

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
