/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingForms
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeComputedFrameSuffix
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeComputedFrameSuffix
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeComputedRefreshRow
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Native generation of a complete public register frame

The first program writes the shrinking prefix from the public cursor. The refresh and graph
program consumes that prefix and writes the rest of the row.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
namespace CompleteFrame

open WordRAM Geometry ShrinkVertexStep LayoutExpression

variable {K D : Type} [Fintype D]

@[expose] def initial (T : BlockTables K D) (i t : Params) (scratch : ℕ) (x : FrameLayout)
    (next suffix base : ℕ) (mem : ℕ → ℕ) :=
  let low := Row.initial (LayoutForms.inputs x) scratch base mem
  let dst := base + registers i t T.degrees.tail
  let high := ComputedSuffix.initial T x.n x.suffix x.cursor.base x.raw dst next suffix mem
  NativeOrdered.banks low high.regs

/-- Each complete linked or final row is emitted in a constant number of native ticks
for fixed block tables. Every address outside this row keeps its original value. -/
theorem writer_for_outputs (T : BlockTables K D) (i t : Params) :
    ∃ (scratch ticks : ℕ) (p : Code .exact (((11 + scratch) + 2) + (82 + 21))),
      ∀ (x : FrameLayout) next suffix base (mem : ℕ → ℕ) w,
        let j := T.degrees.headD T.port
        let r := laneBits T.port suffix T.degrees.tail
        let actual := if next = 0 then x.lastWords T i t else x.linkWords T i t next suffix
        (∀ j, Fits w (x.shrinkWords T i t j)) →
        Fits w (2 ^ (T.port + x.suffix)) → Fits w (x.frontier T) →
        Fits w r → Fits w (base + rowSize i t T) →
        (0 < next → Fits w (x.frontier T + 5 * (next * 2 ^ j) + next + next) ∧
          Fits w (2 ^ shrinkBits j r)) →
        ∃ y, ExecWithin w p (initial T i t scratch x next suffix base mem) y ticks ∧
          (InputWords.mk (rowSize i t T) actual).At base y.mem ∧
          ∀ a, a < base ∨ base + rowSize i t T ≤ a → y.mem a = mem a := by
  obtain ⟨scratch, ticks, core, build⟩ := LayoutForms.shrinking_writer_for_outputs T i t
  refine ⟨scratch, ticks + 423, NativeOrdered.followedBy core ComputedSuffix.code, ?_⟩
  intro x next suffix base mem w j r actual coreFit span space rFit room rest
  let size := registers i t T.degrees.tail
  have full : rowSize i t T = size + 157 := rfl
  have enough : Fits w (base + size) := room.of_le (by rw [full]; omega)
  obtain ⟨z, first, bytes⟩ := build x base mem w coreFit enough
  have holds : (InputWords.mk size (x.shrinkWords T i t)).At base z.mem := by
    intro a
    rw [bytes, ScratchInput.installPrefix_read (show a.val < size from a.isLt)]
    exact ofFn_getD _ a
  obtain ⟨u, second, row, frame⟩ := ComputedSuffix.exec T i t x next suffix base z.mem
    holds span space rFit (room.of_le (by rw [full]; dsimp only [size]; omega)) rest
  obtain ⟨y, run, same⟩ := NativeOrdered.followedBy_exec first second
  refine ⟨y, run, same.symm ▸ row, ?_⟩
  intro a ha
  have ha' : a < base ∨ base + size + 157 ≤ a := by simpa only [full, Nat.add_assoc] using ha
  rw [same, frame a (by dsimp only [size] at ha'; omega), bytes]
  exact ScratchInput.installPrefix_outside (by dsimp only [size] at ha'; omega)

/-- The fixed program admits a scalar envelope on the actual output row. -/
theorem exists_writer (T : BlockTables K D) (i t : Params) :
    ∃ (scratch ticks : ℕ) (p : Code .exact (((11 + scratch) + 2) + (82 + 21)))
        (bound : FrameLayout → ℕ),
      ∀ (x : FrameLayout) next suffix base (mem : ℕ → ℕ) w,
        let j := T.degrees.headD T.port
        let r := laneBits T.port suffix T.degrees.tail
        let actual := if next = 0 then x.lastWords T i t else x.linkWords T i t next suffix
        Fits w (bound x) → Fits w (2 ^ (T.port + x.suffix)) → Fits w (x.frontier T) →
        Fits w r → Fits w (base + rowSize i t T) →
        (0 < next → Fits w (x.frontier T + 5 * (next * 2 ^ j) + next + next) ∧
          Fits w (2 ^ shrinkBits j r)) →
        ∃ y, ExecWithin w p (initial T i t scratch x next suffix base mem) y ticks ∧
          (InputWords.mk (rowSize i t T) actual).At base y.mem ∧
          ∀ a, a < base ∨ base + rowSize i t T ≤ a → y.mem a = mem a := by
  obtain ⟨scratch, ticks, p, run⟩ := writer_for_outputs T i t
  refine ⟨scratch, ticks, p, fun x => Finset.univ.sup (x.shrinkWords T i t), ?_⟩
  intro x next suffix base mem w j r actual fit
  exact run x next suffix base mem w (fun a => fit.of_le
    (Finset.le_sup (f := x.shrinkWords T i t) (Finset.mem_univ a)))

end CompleteFrame
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
