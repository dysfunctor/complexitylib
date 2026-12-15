/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedRequestFrames
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedDescriptors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSourceLoop
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshPaddingTape

/-!
# Run the packed prepared source requests and gather the actual values

The compact four-column requests need no supplied register frames. A fixed
native scan expands them, the source loop executes them and the typed gather
reads exactly the newly produced data.
-/

public section

namespace Cslib.RotationMap.NativeRefreshPadding.Tape

open Cslib.WordRAM

/-- Updating scratch away from every raw source preserves the whole current-memory plan. -/
theorem Ready.congr_outside {w : ℕ} {xs : List Request} {mem next : ℕ → ℕ}
    (ready : Ready w xs mem) (kept : ℕ → Prop)
    (same : ∀ a, kept a → next a = mem a)
    (raw : ∀ q ∈ xs, ∀ i : Fin q.old, kept (q.src + i.val)) :
    Ready w xs next := by
  induction ready generalizing next with
  | nil => exact .nil _
  | cons q xs mem apart srcFit dstFit read tail ih =>
    refine .cons q xs next apart srcFit dstFit ?_ ?_
    · intro i
      exact (same _ (raw q List.mem_cons_self i)).trans (read i)
    · apply ih
      · intro a ha
        unfold Request.outputMemory
        by_cases owns : q.dst ≤ a ∧ a < q.dst + q.padded
        · simp only [dite_eq_left owns]
        · simp only [dite_eq_right owns, same a ha]
      · intro q h i
        exact raw q (List.mem_cons_of_mem _ h) i

/-- A pass writing one scratch interval preserves readiness if every source avoids it. -/
theorem Ready.congr_apart {w base size : ℕ} {xs : List Request} {mem next : ℕ → ℕ}
    (ready : Ready w xs mem)
    (frame : ∀ a, a < base ∨ base + size ≤ a → next a = mem a)
    (apart : ∀ q ∈ xs, q.src + q.old ≤ base ∨ base + size ≤ q.src) :
    Ready w xs next := by
  apply ready.congr_outside (fun a => a < base ∨ base + size ≤ a) frame
  intro q hq i
  have := apart q hq
  omega

/-- Every live request's destination endpoint fits the native word. -/
theorem Ready.dest_fits {w : ℕ} {xs : List Request} {mem : ℕ → ℕ}
    (ready : Ready w xs mem) (q : Request) (h : q ∈ xs) : Fits w (q.dst + q.padded) := by
  induction ready with
  | nil => exact (List.not_mem_nil h).elim
  | cons q' xs mem apart srcFit dstFit read tail ih =>
    rcases List.mem_cons.mp h with h | h
    · subst q'
      exact dstFit
    · exact ih h

end Cslib.RotationMap.NativeRefreshPadding.Tape

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open WordRAM SixPartyLayout.NativeMotifInput BinaryLane.PlacementTable
open Cslib.RotationMap.NativeRefreshPadding.Tape

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {N : WidthNetwork src dst K}
  {M : WidthNetwork src' dst' K} {place : V → W} {Address : W → Type}
  (eval : PreparedContraction N M place Address) (v : W) (h : eval.Hidden v)
  (bits : (a : F) → BitString (M.width a)) {count : ℕ} (order : Address v ≃ Fin count)

local notation "layout" => eval.sourceLayout v h bits order
local notation "output" => eval.outputBase v h bits order

/-- The fixed three-stage program needs only the actual compact request words and field widths. -/
theorem compactSource_gather_exec {w : ℕ} (base frames widthBase offsetBase : ℕ)
    (xs : List Request) (mem : ℕ → ℕ) (ready : Ready w xs mem)
    (compactBefore : base + 4 * xs.length ≤ frames)
    (framesFit : Fits w (frames + 11 * xs.length)) (one : Fits w 1)
    (rawApart : ∀ q ∈ xs, q.src + q.old ≤ frames ∨ frames + 11 * xs.length ≤ q.src)
    (compactRows : ∀ (i : Fin xs.length) (j : Fin 4),
      mem (base + 4 * i.val + j.val) = NativePreparedRequestFrames.compact xs[i.val] j)
    (apart : xs.Pairwise (fun q t => q.dst + q.padded ≤ t.dst ∨ t.dst + t.padded ≤ q.dst))
    (cover : eval.CoversSource v h bits order xs)
    (beforeWidth : ∀ q ∈ xs, q.dst + q.padded ≤ widthBase)
    (widths : ∀ i : Fin count, mem (widthBase + i.val) = (layout).lengths i)
    (widthAfter : output + (layout).extent ≤ widthBase) (offAfter : widthBase + count ≤ offsetBase)
    (framesAfter : widthBase + count ≤ frames) (room : Fits w (offsetBase + count)) :
    let gather := NativePreparedDescriptors.gatherInitial widthBase offsetBase count mem
    let execute := NativeOrdered.banks (initial frames xs.length mem) gather.regs
    ∃ y, ExecWithin w (NativeOrdered.followedBy NativePreparedRequestFrames.code
        (NativeOrdered.followedBy code NativePreparedDescriptors.gatherCode))
      (NativeOrdered.banks (NativePreparedRequestFrames.initial base frames xs.length mem)
        execute.regs) y
        (36 * xs.length + 2 + (ticks xs + (7 * (layout).extent + 36 * count + 7))) ∧
      (∀ (key : Address v) (b : Fin ((layout).width key)),
        y.mem (eval.gatheredAddress v h bits order key + b.val) =
          (eval.sourceWords v h bits order key b).toNat) ∧
      (∀ i : Fin count, y.mem (offsetBase + i.val) = ((layout).numberedSlice i).start) ∧
      ∀ a, 3 * count ≤ a → (a < output ∨ output + (layout).extent ≤ a) →
        (a < offsetBase ∨ offsetBase + count ≤ a) →
        (a < frames ∨ frames + 11 * xs.length ≤ a) →
        (∀ q ∈ xs, a < q.dst ∨ q.dst + q.padded ≤ a) → y.mem a = mem a := by
  intro gather execute
  obtain ⟨a, expand, rows, frame⟩ := NativePreparedRequestFrames.exec base frames xs mem
    compactBefore framesFit compactRows ready.dest_fits
  have ready' := ready.congr_apart frame rawApart
  have widths' (i : Fin count) : a.mem (widthBase + i.val) = (layout).lengths i :=
    (frame _ (Or.inl ((Nat.add_lt_add_left i.isLt _).trans_le framesAfter))).trans (widths i)
  have frameApart (q : Request) (hq : q ∈ xs) :
      frames + 11 * xs.length ≤ q.dst ∨ q.dst + q.padded ≤ frames :=
    Or.inr ((beforeWidth q hq).trans ((Nat.le_add_right ..).trans framesAfter))
  obtain ⟨g, run, read, offsets, other⟩ := eval.sourceLoop_gather_exec v h bits order
    frames widthBase offsetBase xs a.mem ready' framesFit one frameApart rows apart cover
    beforeWidth widths' widthAfter offAfter room
  obtain ⟨y, total, outputMem⟩ := NativeOrdered.followedBy_exec expand run
  refine ⟨y, total, ?_, ?_, ?_⟩
  · rw [outputMem]
    exact read
  · rw [outputMem]
    exact offsets
  · intro addr above outside offsetOutside frameOutside requestOutside
    rw [outputMem, other addr above outside offsetOutside requestOutside, frame addr frameOutside]

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction
