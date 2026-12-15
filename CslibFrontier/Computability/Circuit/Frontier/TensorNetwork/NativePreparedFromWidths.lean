/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedPreparedGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedDescriptors

/-!
# Start the ordered prepared program from the actual field widths

The initial prefix scan creates the canonical descriptor rows from the
supplied width bank. The subsequent lookup uses those same native rows.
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
local notation "rowsAt" => fun i => request (order.symm (schedule i))
local notation "requests" => requestsIn v order schedule request

/-- Fixed lookup, request expansion, source write and typed gather code. -/
abbrev orderedSourceCode : Code .exact (14 + (11 + (15 + 32))) :=
  NativeOrdered.followedBy NativePreparedRequestLookup.code
    (NativeOrdered.followedBy NativePreparedRequestFrames.code
      (NativeOrdered.followedBy code NativePreparedDescriptors.gatherCode))

/-- The fixed producer starts from literal field widths and the three-column visit tape,
makes the canonical descriptors natively and returns all typed gathered words. -/
theorem orderedSource_fromWidths_exec {w : ℕ}
    (visitBase compactBase frames widthBase offsetBase : ℕ)
    (mem : ℕ → ℕ) (writes : ∀ key, eval.WritesRecord v h bits order (request key) key)
    (ready : Ready w (requests) mem)
    (ordinalAt : ∀ i : Fin count, mem (visitBase + 3 * i.val) = (schedule i).val)
    (rawAt : ∀ i : Fin count, mem (visitBase + 3 * i.val + 1) = ((rowsAt) i).src)
    (oldAt : ∀ i : Fin count, mem (visitBase + 3 * i.val + 2) = ((rowsAt) i).old)
    (visitAfter : offsetBase + count ≤ visitBase)
    (visitBefore : visitBase + 3 * count ≤ compactBase)
    (compactBefore : compactBase + 4 * count ≤ frames)
    (rawAfter : ∀ q ∈ (requests), 3 * count ≤ q.src)
    (rawApartOffset : ∀ q ∈ (requests),
      q.src + q.old ≤ offsetBase ∨ offsetBase + count ≤ q.src)
    (rawApartCompact : ∀ q ∈ (requests),
      q.src + q.old ≤ compactBase ∨ compactBase + 4 * count ≤ q.src)
    (rawApartFrames : ∀ q ∈ (requests), q.src + q.old ≤ frames ∨ frames + 11 * count ≤ q.src)
    (widths : ∀ i : Fin count, mem (widthBase + i.val) = (layout).lengths i)
    (widthAfter : output + (layout).extent ≤ widthBase) (offAfter : widthBase + count ≤ offsetBase)
    (framesFit : Fits w (frames + 11 * count)) (offFit : Fits w (offsetBase + count))
    (one : Fits w 1) :
    let gather := NativePreparedDescriptors.gatherInitial widthBase offsetBase count mem
    let execute := NativeOrdered.banks (initial frames count mem) gather.regs
    let expand := NativeOrdered.banks (NativePreparedRequestFrames.initial compactBase frames
      count mem) execute.regs
    let lookup := NativeOrdered.banks (NativePreparedRequestLookup.initial visitBase compactBase
      count mem) expand.regs
    ∃ y, ExecWithin w
      (NativeOrdered.followedBy NativePreparedDescriptors.withOffsets orderedSourceCode)
      (NativeOrdered.banks (NativePreparedDescriptors.withOffsetsInitial widthBase offsetBase
        count mem) lookup.regs) y
        (23 * count + 5 + (24 * count + 2 + (36 * count + 2 + (ticks (requests) +
          (7 * (layout).extent + 36 * count + 7))))) ∧
      (∀ (key : Address v) (b : Fin ((layout).width key)),
        y.mem (eval.gatheredAddress v h bits order key + b.val) =
          (eval.sourceWords v h bits order key b).toNat) ∧
      (∀ i : Fin count, y.mem (offsetBase + i.val) = ((layout).numberedSlice i).start) ∧
      y.regs (NativePreparedDescriptors.measuredExtent.castAdd _) = (layout).extent ∧
      ∀ a, 3 * count ≤ a → (a < output ∨ output + (layout).extent ≤ a) →
        (a < offsetBase ∨ offsetBase + count ≤ a) →
        (a < frames ∨ frames + 11 * count ≤ a) →
        (a < compactBase ∨ compactBase + 4 * count ≤ a) →
        (∀ q ∈ (requests), a < q.dst ∨ q.dst + q.padded ≤ a) → y.mem a = mem a := by
  intro gather execute expand lookup
  have after : 3 * count + (layout).extent + (layout).extent ≤ widthBase := widthAfter
  have widthLower : 3 * count ≤ widthBase := by omega
  have bound : Fits w (3 * count + (layout).extent + (layout).extent) := offFit.of_le (by omega)
  obtain ⟨a, runDesc, image, _, extentAt, descFrame⟩ :=
    NativePreparedDescriptors.withOffsets_exec (layout) widthBase offsetBase mem widths
      widthLower offAfter offFit bound
  have ready' : Ready w (requests) a.mem := ready.congr_outside
    (fun k => 3 * count ≤ k ∧ (k < offsetBase ∨ offsetBase + count ≤ k))
    (fun a ha => descFrame a ha.1 ha.2) (fun q hq j => by
      have low := rawAfter q hq
      have sep := rawApartOffset q hq
      have jLt := j.isLt
      omega)
  have widthRead (i : Fin count) : a.mem (widthBase + i.val) = (layout).lengths i :=
    (descFrame _ (by omega) (.inl (by omega))).trans (widths i)
  have visitFrame (a' : ℕ) (ha : visitBase ≤ a') : a.mem a' = mem a' :=
    descFrame _ (by omega) (.inr (by omega))
  obtain ⟨g, run, read, offsets, other⟩ := eval.orderedSource_gather_exec v h bits order
    schedule request visitBase compactBase frames widthBase offsetBase a.mem writes image ready'
    (fun i => (visitFrame _ (Nat.le_add_right ..)).trans (ordinalAt i))
    (fun i => (visitFrame _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..))).trans (rawAt i))
    (fun i => (visitFrame _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..))).trans (oldAt i))
    (by omega) visitBefore compactBefore
    rawApartCompact rawApartFrames widthRead widthAfter offAfter (by omega) framesFit offFit one
  obtain ⟨y, total, final, left⟩ := NativeOrdered.followedBy_exec_banks runDesc run
  have outMem : y.mem = g.mem := congrArg Data.mem final
  have live := (congrFun left NativePreparedDescriptors.measuredExtent).trans extentAt
  refine ⟨y, total, outMem.symm ▸ read, outMem.symm ▸ offsets, live, ?_⟩
  intro addr above outGap offGap frameGap compactGap writesGap
  rw [outMem, other addr above outGap offGap frameGap compactGap writesGap,
    descFrame addr above offGap]

/-- The native prefix and descriptor initialization adds one linear pass. -/
theorem orderedSource_fromWidths_clock_le (W : ℕ)
    (writes : ∀ key, eval.WritesRecord v h bits order (request key) key)
    (bounded : ∀ key, (layout).width key ≤ W) :
    23 * count + 5 + (24 * count + 2 + (36 * count + 2 + (ticks (requests) +
      (7 * (layout).extent + 36 * count + 7)))) ≤ (14 * W + 151) * count + 18 :=
  (Nat.add_le_add_left
    (eval.orderedSource_clock_le v h bits order schedule request W writes bounded)
    (23 * count + 5)).trans_eq (by ring)

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction
