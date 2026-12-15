/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSourceLoop
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedMixedGather
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedDescriptors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedMixedGather

/-!
# Run the prepared source loop and its typed gather together

A cover of the actual positive-width addresses makes the native request loop
produce the complete source payload. The gather then reads that same memory.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open WordRAM SixPartyLayout SixPartyLayout.NativeMotifInput BinaryLane.PlacementTable
open Cslib.RotationMap.NativeRefreshPadding.Tape

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {N : WidthNetwork src dst K}
  {M : WidthNetwork src' dst' K} {place : V → W} {Address : W → Type}
  (eval : PreparedContraction N M place Address) (v : W) (h : eval.Hidden v)
  (bits : (a : F) → BitString (M.width a)) {count : ℕ} (order : Address v ≃ Fin count)

local notation "layout" => eval.sourceLayout v h bits order
local notation "output" => eval.outputBase v h bits order
local notation "source" => eval.sourceAddress v h bits order

/-- A request places its padded result in exactly this typed field interval. -/
structure WritesRecord (q : Request) (key : Address v) : Prop where
  /-- Actual source-side address of the prepared record. -/
  address : q.dst = (source) (order key)
  /-- Exact number of bits read by the output gather. -/
  width : q.padded = (layout).lengths (order key)
  /-- The selected hidden assignment gives this precise request result. -/
  word : ∀ j : Fin q.padded, (BitString.zeroExtend q.bits j).toNat =
    eval.sourceMemory v h bits order (q.dst + j.val)

/-- The finite request tape covers every field with at least one physical bit. -/
def CoversSource (xs : List Request) : Prop :=
  ∀ key, 0 < (layout).lengths (order key) →
    ∃ q ∈ xs, eval.WritesRecord v h bits order q key

/-- Pairwise-separated writes give the exact mixed payload at all of its typed keys. -/
theorem fold_readsKey (xs : List Request) (mem : ℕ → ℕ)
    (apart : xs.Pairwise (fun q t => q.dst + q.padded ≤ t.dst ∨ t.dst + t.padded ≤ q.dst))
    (cover : eval.CoversSource v h bits order xs) (key : Address v) :
    eval.ReadsKey v h bits order (xs.foldl (fun mem q => q.outputMemory mem) mem) key := by
  unfold ReadsKey
  intro b
  obtain ⟨q, member, writes⟩ := cover key (Nat.zero_lt_of_lt b.isLt)
  let i := Fin.cast writes.width.symm b
  change xs.foldl (fun mem q => q.outputMemory mem) mem ((source) (order key) + i.val) = _
  rw [← writes.address]
  exact (fold_reads xs mem apart q member i).trans (writes.word i)

/-- Execute the fixed source loop followed by the full typed gather on the same records. -/
theorem sourceLoop_gather_exec {w : ℕ} (frames widthBase offsetBase : ℕ)
    (xs : List Request) (mem : ℕ → ℕ) (ready : Ready w xs mem)
    (framesFit : Fits w (frames + 11 * xs.length)) (one : Fits w 1)
    (frameApart : ∀ q ∈ xs, frames + 11 * xs.length ≤ q.dst ∨ q.dst + q.padded ≤ frames)
    (rows : ∀ (i : Fin xs.length) (j : Fin 11),
      mem (frames + 11 * i.val + j.val) = xs[i.val].words j)
    (apart : xs.Pairwise (fun q t => q.dst + q.padded ≤ t.dst ∨ t.dst + t.padded ≤ q.dst))
    (cover : eval.CoversSource v h bits order xs)
    (beforeWidth : ∀ q ∈ xs, q.dst + q.padded ≤ widthBase)
    (widths : ∀ i : Fin count, mem (widthBase + i.val) = (layout).lengths i)
    (widthAfter : output + (layout).extent ≤ widthBase) (offAfter : widthBase + count ≤ offsetBase)
    (room : Fits w (offsetBase + count)) :
    let gather := NativePreparedDescriptors.gatherInitial widthBase offsetBase count mem
    ∃ y, ExecWithin w (NativeOrdered.followedBy code NativePreparedDescriptors.gatherCode)
      (NativeOrdered.banks (initial frames xs.length mem) gather.regs) y
        (ticks xs + (7 * (layout).extent + 36 * count + 7)) ∧
      (∀ (key : Address v) (b : Fin ((layout).width key)),
        y.mem (eval.gatheredAddress v h bits order key + b.val) =
          (eval.sourceWords v h bits order key b).toNat) ∧
      (∀ i : Fin count, y.mem (offsetBase + i.val) = ((layout).numberedSlice i).start) ∧
      ∀ a, 3 * count ≤ a → (a < output ∨ output + (layout).extent ≤ a) →
        (a < offsetBase ∨ offsetBase + count ≤ a) →
        (∀ q ∈ xs, a < q.dst ∨ q.dst + q.padded ≤ a) → y.mem a = mem a := by
  intro gather
  obtain ⟨x, run, memory⟩ := exec_current frames xs mem ready framesFit frameApart rows
  have keepWidths (i : Fin count) : x.mem (widthBase + i.val) = (layout).lengths i := by
    rw [memory, fold_frame xs mem _ (fun q hq => Or.inr
      ((beforeWidth q hq).trans (Nat.le_add_right ..)))]
    exact widths i
  have payload (i : Fin count) (b : Fin ((layout).lengths i)) :
      x.mem ((source) i + b.val) = eval.sourceMemory v h bits order ((source) i + b.val) := by
    rw [memory]
    have reads := eval.fold_readsKey v h bits order xs mem apart cover (order.symm i)
    unfold ReadsKey at reads
    rw [Equiv.apply_symm_apply] at reads
    exact reads b
  obtain ⟨g, gatherRun, read, offsets, frame⟩ := eval.gather_prepared_exec v h bits order
    widthBase offsetBase x.mem keepWidths payload widthAfter offAfter room one
  have gatherRun' : ExecWithin w NativePreparedDescriptors.gatherCode
      ⟨gather.regs, x.mem⟩ g (7 * (layout).extent + 36 * count + 7) := by
    exact gatherRun
  obtain ⟨y, total, outputMem⟩ := NativeOrdered.followedBy_exec run gatherRun'
  refine ⟨y, total, ?_, ?_, ?_⟩
  · rw [outputMem]
    exact read
  · rw [outputMem]
    exact offsets
  · intro a above outside off sourceOutside
    rw [outputMem, frame a above outside off, memory, fold_frame xs mem a sourceOutside]

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction
