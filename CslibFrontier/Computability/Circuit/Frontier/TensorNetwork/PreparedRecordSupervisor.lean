/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedDescriptors
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedDescriptors

/-!
# Feed physically prepared source fields to the fixed private gather

The prepared source cells and numeric width words are enough to run the
fixed supervisor. It computes the entire descriptor and offset tapes, then
returns each gathered field at its actual typed key.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction

open WordRAM SixPartyLayout.NativeMotifInput TerminalRecordGather

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {place : V → W} {Address : W → Type} (eval : PreparedContraction N M place Address)

/-- The supervisor takes the literal widths and physical source bits of the same hidden assignment.
It produces the private gather input in the existing typed gatheredAddress convention. -/
theorem gather_prepared_exec {w count : ℕ} (v : W) (h : eval.Hidden v)
    (bits : (a : F) → BitString (M.width a)) (order : Address v ≃ Fin count)
    (widthBase offsetBase : ℕ) (mem : ℕ → ℕ) :
    let layout := eval.sourceLayout v h bits order
    let words := eval.sourceWords v h bits order
    let output := eval.outputBase v h bits order
    (∀ i : Fin count, mem (widthBase + i.val) = layout.lengths i) →
    (∀ (i : Fin count) (b : Fin (layout.lengths i)),
      mem (eval.sourceAddress v h bits order i + b.val) =
        (eval.sourceMemory v h bits order (eval.sourceAddress v h bits order i + b.val))) →
    output + layout.extent ≤ widthBase → widthBase + count ≤ offsetBase →
    Fits w (offsetBase + count) → Fits w 1 →
    ∃ y, ExecWithin w NativePreparedDescriptors.gatherCode
        (NativePreparedDescriptors.gatherInitial widthBase offsetBase count mem) y
        (7 * layout.extent + 36 * count + 7) ∧
      (∀ (key : Address v) (b : Fin (layout.width key)),
        y.mem (eval.gatheredAddress v h bits order key + b.val) = (words key b).toNat) ∧
      (∀ i : Fin count, y.mem (offsetBase + i.val) = (layout.numberedSlice i).start) ∧
      ∀ a, 3 * count ≤ a → (a < output ∨ output + layout.extent ≤ a) →
        (a < offsetBase ∨ offsetBase + count ≤ a) → y.mem a = mem a := by
  intro layout words output widths payload after separate room unit
  have sourceBits : NativePreparedDescriptors.SourceBits layout words mem := by
    intro i b
    exact (payload i b).trans (eval.sourceMemory_bits v h bits order i b)
  obtain ⟨y, run, _, read, offsets, frame⟩ := NativePreparedDescriptors.gather_exec layout words
    widthBase offsetBase mem widths sourceBits after separate room unit
  refine ⟨y, run, ?_, offsets, frame⟩
  intro key b
  let i := order key
  have eq : layout.order.symm i = key := order.symm_apply_apply key
  have bLt : b.val < layout.lengths i := by
    change b.val < layout.width (layout.order.symm i)
    rw [eq]
    exact b.isLt
  let j : Fin (layout.lengths i) := ⟨b.val, bLt⟩
  have readWord (a : Address v) (same : a = key) (q : Fin (layout.width a))
      (index : q.val = b.val) : words a q = words key b := by
    subst a
    exact congrArg (words key) (Fin.ext index)
  exact (read i j).trans (congrArg Bool.toNat (readWord _ eq j rfl))

end Cslib.Circuits.Frontier.ShrinkPacking.PreparedContraction
