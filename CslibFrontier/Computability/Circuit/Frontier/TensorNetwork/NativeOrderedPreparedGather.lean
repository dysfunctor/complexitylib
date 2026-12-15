/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedRequestLookup
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedDescriptors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedRequestOrder

/-!
# Read the actual visited records and run the mixed prepared gather

The visit table contains the chosen typed record index and the raw input
interval. The fixed lookup, expansion, source and gather passes use the same
physical memory and charge each visited record.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open WordRAM SixPartyLayout.NativeMotifInput BinaryLane.PlacementTable
open Cslib.RotationMap.NativeRefreshPadding.Tape

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {N : WidthNetwork src dst K}
  {M : WidthNetwork src' dst' K} {place : V → W} {Address : W → Type}
  (eval : PreparedContraction N M place Address) (v : W) (h : eval.Hidden v)
  (bits : (a : F) → BitString (M.width a)) {count : ℕ} (order : Address v ≃ Fin count)
  (schedule : Equiv.Perm (Fin count)) (request : Address v → Request)

local notation "layout" => eval.sourceLayout v h bits order
local notation "output" => eval.outputBase v h bits order
local notation "source" => eval.sourceAddress v h bits order
local notation "rowsAt" => fun i => request (order.symm (schedule i))
local notation "requests" => requestsIn v order schedule request

/-- The ordered prepared program derives every target pointer and padded width from the
actual canonical record, then produces the physical tape at all typed gather addresses. -/
theorem orderedSource_gather_exec {w : ℕ} (visitBase compactBase frames widthBase offsetBase : ℕ)
    (mem : ℕ → ℕ) (writes : ∀ key, eval.WritesRecord v h bits order (request key) key)
    (image : TerminalRecordGather.RowImage (layout) 0 (output) mem (source))
    (ready : Ready w (requests) mem)
    (ordinalAt : ∀ i : Fin count, mem (visitBase + 3 * i.val) = (schedule i).val)
    (rawAt : ∀ i : Fin count, mem (visitBase + 3 * i.val + 1) = ((rowsAt) i).src)
    (oldAt : ∀ i : Fin count, mem (visitBase + 3 * i.val + 2) = ((rowsAt) i).old)
    (visitAfter : 3 * count ≤ visitBase) (visitBefore : visitBase + 3 * count ≤ compactBase)
    (compactBefore : compactBase + 4 * count ≤ frames)
    (rawApartCompact : ∀ q ∈ (requests),
      q.src + q.old ≤ compactBase ∨ compactBase + 4 * count ≤ q.src)
    (rawApartFrames : ∀ q ∈ (requests), q.src + q.old ≤ frames ∨ frames + 11 * count ≤ q.src)
    (widths : ∀ i : Fin count, mem (widthBase + i.val) = (layout).lengths i)
    (widthAfter : output + (layout).extent ≤ widthBase) (offAfter : widthBase + count ≤ offsetBase)
    (widthBefore : widthBase + count ≤ compactBase)
    (framesFit : Fits w (frames + 11 * count)) (offFit : Fits w (offsetBase + count))
    (one : Fits w 1) :
    let gather := NativePreparedDescriptors.gatherInitial widthBase offsetBase count mem
    let execute := NativeOrdered.banks (initial frames count mem) gather.regs
    let expand := NativeOrdered.banks (NativePreparedRequestFrames.initial compactBase frames
      count mem) execute.regs
    ∃ y, ExecWithin w (NativeOrdered.followedBy NativePreparedRequestLookup.code
        (NativeOrdered.followedBy NativePreparedRequestFrames.code
          (NativeOrdered.followedBy code NativePreparedDescriptors.gatherCode)))
      (NativeOrdered.banks (NativePreparedRequestLookup.initial visitBase compactBase count mem)
        expand.regs) y
        (24 * count + 2 + (36 * count + 2 + (ticks (requests) +
          (7 * (layout).extent + 36 * count + 7)))) ∧
      (∀ (key : Address v) (b : Fin ((layout).width key)),
        y.mem (eval.gatheredAddress v h bits order key + b.val) =
          (eval.sourceWords v h bits order key b).toNat) ∧
      (∀ i : Fin count, y.mem (offsetBase + i.val) = ((layout).numberedSlice i).start) ∧
      ∀ a, 3 * count ≤ a → (a < output ∨ output + (layout).extent ≤ a) →
        (a < offsetBase ∨ offsetBase + count ≤ a) →
        (a < frames ∨ frames + 11 * count ≤ a) →
        (a < compactBase ∨ compactBase + 4 * count ≤ a) →
        (∀ q ∈ (requests), a < q.dst ∨ q.dst + q.padded ≤ a) → y.mem a = mem a := by
  intro gather execute expand
  let xs := requests
  have length : xs.length = count := List.length_ofFn
  have atDst (i : Fin count) : mem (3 * (schedule i).val) = ((rowsAt) i).dst := by
    rw [(writes (order.symm (schedule i))).address, Equiv.apply_symm_apply]
    simpa only [Nat.zero_add] using image.sourceWord (schedule i)
  have atPadded (i : Fin count) : mem (3 * (schedule i).val + 2) = ((rowsAt) i).padded := by
    rw [(writes (order.symm (schedule i))).width, Equiv.apply_symm_apply]
    simpa only [Nat.zero_add] using image.widthWord (schedule i)
  obtain ⟨a, lookup, rows, frame⟩ := NativePreparedRequestLookup.exec visitBase compactBase mem
    schedule (rowsAt) ordinalAt rawAt oldAt atDst atPadded visitAfter visitBefore
    (framesFit.of_le (compactBefore.trans (Nat.le_add_right ..)))
  have ready' := ready.congr_apart frame rawApartCompact
  have widths' (i : Fin count) : a.mem (widthBase + i.val) = (layout).lengths i :=
    (frame _ (Or.inl ((Nat.add_lt_add_left i.isLt _).trans_le widthBefore))).trans (widths i)
  have framesAfter : widthBase + count ≤ frames :=
    widthBefore.trans ((Nat.le_add_right ..).trans compactBefore)
  have raw' (q : Request) (hq : q ∈ xs) :
      q.src + q.old ≤ frames ∨ frames + 11 * xs.length ≤ q.src := by
    rw [length]
    exact rawApartFrames q hq
  have compactRows (i : Fin xs.length) (j : Fin 4) :
      a.mem (compactBase + 4 * i.val + j.val) =
        NativePreparedRequestFrames.compact xs[i.val] j := by
    have here : xs[i.val] = (rowsAt) (Fin.cast length i) := List.getElem_ofFn i.isLt
    rw [here]
    exact rows (Fin.cast length i) j
  have ends (q : Request) (hq : q ∈ xs) : q.dst + q.padded ≤ widthBase :=
    (eval.requestsIn_end v h bits order schedule request writes q hq).trans
      ((Nat.le_add_right ..).trans widthAfter)
  have disjoint := eval.requestsIn_pairwise v h bits order schedule request writes
  have coverage := eval.requestsIn_cover v h bits order schedule request writes
  obtain ⟨g, consume, read, offsets, other⟩ := eval.compactSource_gather_exec v h bits order
    compactBase frames widthBase offsetBase xs a.mem ready' (length.symm ▸ compactBefore)
    (length.symm ▸ framesFit) one raw' compactRows disjoint coverage ends widths'
    widthAfter offAfter framesAfter offFit
  have consume' : ExecWithin w (NativeOrdered.followedBy NativePreparedRequestFrames.code
        (NativeOrdered.followedBy code NativePreparedDescriptors.gatherCode))
      ⟨expand.regs, a.mem⟩ g
      (36 * count + 2 + (ticks xs + (7 * (layout).extent + 36 * count + 7))) := by
    rw [length] at consume
    exact consume
  obtain ⟨y, run, outMem⟩ := NativeOrdered.followedBy_exec lookup consume'
  refine ⟨y, run, ?_, ?_, ?_⟩
  · rw [outMem]
    exact read
  · rw [outMem]
    exact offsets
  · intro addr above outputGap offsetGap frameGap compactGap writesGap
    rw [outMem, other addr above outputGap offsetGap (length.symm ▸ frameGap) writesGap,
      frame addr compactGap]

/-- Including descriptor lookup, the complete ordered program has a per-record linear clock. -/
theorem orderedSource_clock_le (W : ℕ)
    (writes : ∀ key, eval.WritesRecord v h bits order (request key) key)
    (bounded : ∀ key, (layout).width key ≤ W) :
    24 * count + 2 + (36 * count + 2 + (ticks (requests) +
      (7 * (layout).extent + 36 * count + 7))) ≤ (14 * W + 128) * count + 13 := by
  have limit := eval.requestsIn_clock_le v h bits order schedule request writes W bounded
  have length : (requests).length = count := List.length_ofFn
  dsimp only at limit
  rw [length] at limit
  exact (Nat.add_le_add_left limit (24 * count + 2)).trans_eq (by ring)

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction
