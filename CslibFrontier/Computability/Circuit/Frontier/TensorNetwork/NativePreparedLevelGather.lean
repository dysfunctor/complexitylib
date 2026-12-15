/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedLevelInputs
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedDescriptors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedFromWidths

/-!
# The actual selected shrinking level feeds the native mixed gather

A fixed three-bank traversal emits the ready requests in the actual
canonical order. The mixed field producer and typed gather run on those
same live rows and the same chosen raw assignment.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout SixPartyLayout.NativeMotifInput WordRAM PlacementTable
open Cslib.RotationMap.NativeRefreshPadding.Tape

namespace NativePreparedLevelGather

local notation "visitRegs" => 17 + (35 + 27)
local notation "gatherRegs" => 22 + (14 + (11 + (15 + 32)))

/-- Fixed native enumeration, source construction and typed gather for one shrinking level. -/
def code : Code .exact (visitRegs + gatherRegs) :=
  NativeOrdered.followedBy NativePreparedLevelVisits.code
    (NativeOrdered.followedBy NativePreparedDescriptors.withOffsets
      PreparedContraction.orderedSourceCode)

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
    (visitBase compactBase frames widthBase offsetBase : ℕ) (mem : ℕ → ℕ) :
    Data (visitRegs + gatherRegs) :=
  let gather := NativePreparedDescriptors.gatherInitial widthBase offsetBase Count mem
  let execute := NativeOrdered.banks (Cslib.RotationMap.NativeRefreshPadding.Tape.initial
    frames Count mem) gather.regs
  let expand := NativeOrdered.banks (NativePreparedRequestFrames.initial compactBase frames
    Count mem) execute.regs
  let lookup := NativeOrdered.banks (NativePreparedRequestLookup.initial visitBase compactBase
    Count mem) expand.regs
  let prepared := NativeOrdered.banks (NativePreparedDescriptors.withOffsetsInitial widthBase
    offsetBase Count mem) lookup.regs
  NativeOrdered.banks (NativePreparedLevelVisits.initial (out := out) T v visitBase mem)
    prepared.regs

end NativePreparedLevelGather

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
theorem levelSource_gather_exec {w : ℕ} (h : step.PreparedHidden N term site)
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
    (widths : ∀ i : Fin Count, mem (widthBase + i.val) = (layout(h,bits)).lengths i)
    (widthAfter : output(h,bits) + (layout(h,bits)).extent ≤ widthBase)
    (offAfter : widthBase + Count ≤ offsetBase)
    (framesFit : Fits w (frames + 11 * Count)) (offFit : Fits w (offsetBase + Count))
    (one : Fits w 1) :
    let visitTicks := (24 * Child + 2) + ((56 * Old + 2) + (38 * Party + 2))
    let gatherTicks := 23 * Count + 5 + (24 * Count + 2 + (36 * Count + 2 +
      (ticks (requests(h,bits,T,mem)) + (7 * (layout(h,bits)).extent + 36 * Count + 7))))
    ∃ y, ExecWithin w NativePreparedLevelGather.code
      (NativePreparedLevelGather.initial (out := out) T v visitBase compactBase frames
        widthBase offsetBase mem) y (visitTicks + gatherTicks) ∧
      (∀ (key : step.Records site) (b : Fin ((layout(h,bits)).width key)),
        y.mem ((eval).gatheredAddress site h bits (order) key + b.val) =
          ((eval).sourceWords site h bits (order) key b).toNat) ∧
      (∀ i : Fin Count, y.mem (offsetBase + i.val) = ((layout(h,bits)).numberedSlice i).start) ∧
      ∀ a, 3 * Count ≤ a → (a < output(h,bits) ∨ output(h,bits) + (layout(h,bits)).extent ≤ a) →
        (a < offsetBase ∨ offsetBase + Count ≤ a) →
        (a < visitBase ∨ visitBase + 3 * Count ≤ a) →
        (a < frames ∨ frames + 11 * Count ≤ a) →
        (a < compactBase ∨ compactBase + 4 * Count ≤ a) →
        (∀ q ∈ requests(h,bits,T,mem), a < q.dst ∨ q.dst + q.padded ≤ a) → y.mem a = mem a := by
  intro visitTicks gatherTicks
  have coord : Fits w Count := offFit.of_le (Nat.le_add_left ..)
  have visitFit : Fits w (visitBase + 3 * Count) := framesFit.of_le (by omega)
  obtain ⟨a, enum, atVisit, enumFrame⟩ := NativePreparedLevelVisits.exec step N (child) T v mem
    childInverse childWidths ownerAt oldInverse oldWidths sortedAt romAt before lookupRoom
    visitFit coord
  have widths' (i : Fin Count) : a.mem (widthBase + i.val) = (layout(h,bits)).lengths i :=
    (enumFrame _ (Or.inl ((Nat.add_lt_add_left i.isLt _).trans_le
      (offAfter.trans ((Nat.le_add_right ..).trans visitAfter))))).trans (widths i)
  have ready' := ready.congr_apart enumFrame rawApartVisit
  have actual (i : Fin Count) (j : Fin 3) :
      a.mem (visitBase + 3 * i.val + j.val) =
        ![i.val, (request(h,bits,T,mem) ((order).symm i)).src,
          (request(h,bits,T,mem) ((order).symm i)).old] j := by
    have words := step.levelVisitRequest_words N term S grid v h bits T mem image ((order).symm i)
    simpa only [Equiv.apply_symm_apply] using (atVisit ((order).symm i) j).trans (congrFun words j)
  have writes := step.levelVisitRequest_writes N term S grid v h bits T mem
  obtain ⟨g, run, read, offsets, _, gatherFrame⟩ :=
    (eval).orderedSource_fromWidths_exec site h bits (order) (Equiv.refl _)
      (request(h,bits,T,mem)) visitBase compactBase frames widthBase offsetBase a.mem writes ready'
      (fun i => actual i 0) (fun i => actual i 1) (fun i => actual i 2)
      visitAfter visitBefore compactBefore rawAfter rawApartOffset rawApartCompact rawApartFrames
      widths' widthAfter offAfter framesFit offFit one
  obtain ⟨y, full, final⟩ := NativeOrdered.followedBy_exec enum run
  refine ⟨y, full, fun key i => (congrFun final _).trans (read key i),
    fun i => (congrFun final _).trans (offsets i), ?_⟩
  intro a above outGap offGap visitGap frameGap compactGap writesGap
  rw [final, gatherFrame a above outGap offGap frameGap compactGap writesGap, enumFrame a visitGap]

/-- Full enumeration and gather cost is linear in the record count and maximum padded width. -/
theorem levelSource_gather_clock_le (h : step.PreparedHidden N term site)
    (bits : (a : Arc Nodes out r) → BitString ((child).width a))
    (T : NativePreparedLevelVisits.Tables) (mem : ℕ → ℕ)
    (W : ℕ) (bounded : ∀ key, (layout(h,bits)).width key ≤ W) :
    ((24 * Child + 2) + ((56 * Old + 2) + (38 * Party + 2))) +
      (23 * Count + 5 + (24 * Count + 2 + (36 * Count + 2 +
        (ticks (requests(h,bits,T,mem)) + (7 * (layout(h,bits)).extent + 36 * Count + 7))))) ≤
      (14 * W + 207) * Count + 24 := by
  have visit : (24 * Child + 2) + ((56 * Old + 2) + (38 * Party + 2)) ≤ 56 * Count + 6 := by
    omega
  have gather := (eval).orderedSource_fromWidths_clock_le site h bits (order)
    (Equiv.refl _) (request(h,bits,T,mem)) W
    (step.levelVisitRequest_writes N term S grid v h bits T mem) bounded
  exact (Nat.add_le_add visit gather).trans_eq (by ring)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
