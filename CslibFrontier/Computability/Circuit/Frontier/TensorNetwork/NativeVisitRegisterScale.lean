/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkRegisterGrowth
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitRoomBounds
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkRegisterGrowth
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationLink
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedSequence
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockEntry
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLabeledChild
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextShrinkLabels
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryWeightedBlock

/-!
# A common scale for the physical shrinking registers

The width and graph pointers stay below the current allocation frontier. The initial input
reservations bound the two private cursors. Together with the live number of positions and
the width recurrence these inequalities bound every input to the shrinking row writer.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Capacity

open WordRAM Geometry ShrinkVertexStep ForbiddenRows

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- Addresses of the numbered widths and all persistent graph arrays. -/
structure CursorAllocated (c : Cursor) : Prop where
  widths : c.widths ≤ c.base
  colors : c.graph.colors ≤ c.base
  offsets : c.graph.offsets ≤ c.base
  targets : c.graph.targets ≤ c.base
  shifts : c.graph.shifts ≤ c.base

theorem entry_allocated (n j base widths guesses cap : ℕ) (hw : widths ≤ base) :
    CursorAllocated (entryCursor n j base widths guesses cap) := by
  constructor <;> dsimp only [entryCursor, NativeChildGraph.rawGraph, NativeNextLabels.output,
    NativeNextLabels.labelBase, NativeNextLabels.frontier, NativeNextLabels.scratchBase,
    Arrays.toTables] <;> omega

theorem next_allocated (x : FrameLayout) (n : ℕ) : CursorAllocated (x.nextCursor T n) := by
  apply entry_allocated
  dsimp only [FrameLayout.frontier, FrameLayout.work, workspace]
  omega

theorem layout_allocated (suffix shapes depth n : ℕ) (c : Cursor) (raw : ℕ)
    (hc : CursorAllocated c) (pos : 0 < n) : ∀ x ∈ publicLayouts T suffix shapes depth n c raw,
      CursorAllocated x.cursor ∧ c.base ≤ x.cursor.base ∧ 0 < x.n := by
  induction depth generalizing n c raw with
  | zero => simp [publicLayouts]
  | succ k ih =>
    let x : FrameLayout := ⟨n, T.inputLanes suffix k, c, raw, shapes⟩
    have mono : c.base ≤ (x.nextCursor T (T.nextBases n)).base := by
      rw [Visit.Address.step_eq]
      change c.base ≤ c.base + _ + _ + _
      omega
    intro y hy
    rcases List.mem_cons.mp hy with rfl | tail
    · exact ⟨hc, le_rfl, pos⟩
    · obtain ⟨safe, base, hn⟩ := ih (T.nextBases n) _ _ (next_allocated T x _)
        (Visit.Schedule.positive_next T pos) y tail
      exact ⟨safe, mono.trans base, hn⟩

/-- This scale depends only on the root reservations and physical dimensions. -/
def visitScale (T : BlockTables K D) (suffix depth n : ℕ) (c : Cursor) :=
  let V := n * 2 ^ T.inputLanes suffix depth
  c.base + 2 * V * Visit.Address.unit T + V + width T depth c.widthBound

private theorem vec_le {k a b : ℕ} {f : Fin k → ℕ} (h : a ≤ b) (tail : ∀ j, f j ≤ b) :
    ∀ j, Matrix.vecCons a f j ≤ b := Fin.cases h tail

theorem registerScale_le [Field K] [DecidableEq D] (v : T.Valid) (suffix shapes depth n : ℕ)
    (c : Cursor) (raw : ℕ) (hc : CursorAllocated c) (pos : 0 < n)
    (shapeEnd : shapes ≤ c.base) (guessEnd : c.guesses + guessSize T suffix depth n ≤ c.base) :
    ∀ x ∈ publicLayouts T suffix shapes depth n c raw,
      registerScale x ≤ visitScale T suffix depth n c := by
  let V := n * 2 ^ T.inputLanes suffix depth
  let W := width T depth c.widthBound
  intro x hx
  obtain ⟨safe, first, xp⟩ := layout_allocated T suffix shapes depth n c raw hc pos x hx
  obtain ⟨vol, _, guesses, _, _, sh⟩ :=
    Visit.Address.layout_ranges T v suffix shapes depth n c raw x hx
  have addr := Visit.Address.schedule_le T v suffix shapes depth n c raw pos x hx
  change _ ≤ c.base + 2 * V * Visit.Address.unit T at addr
  have base : x.cursor.base ≤ c.base + 2 * V * Visit.Address.unit T := by
    rw [Visit.Address.step_eq] at addr
    omega
  have nV := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans vol
  have bits : x.suffix ≤ laneBits T.port x.suffix T.degrees := by rw [laneBits_eq]; omega
  have span : 2 ^ x.suffix ≤ V := (Nat.pow_le_pow_right Nat.two_pos bits).trans
    ((Nat.le_mul_of_pos_left _ xp).trans vol)
  have size := (Nat.lt_two_pow_self (n := x.suffix)).le.trans span
  have widthBound := widths_le T suffix shapes depth n c raw x hx
  have growth : 0 < T.fieldGrowth := by unfold BlockTables.fieldGrowth; positivity
  have small := (Nat.le_mul_of_pos_left (x.cursor.widthBound + 1) growth).trans widthBound
  let bound := visitScale T suffix depth n c
  change x.cursor.widthBound + 1 ≤ W at small
  change x.n ≤ V at nV
  have cursor : x.cursor.base ≤ bound :=
    (base.trans (Nat.le_add_right _ V)).trans (Nat.le_add_right _ W)
  have shape : x.shapes ≤ bound := sh ▸ shapeEnd.trans (first.trans cursor)
  have guess : x.cursor.guesses ≤ bound := (Nat.le_add_right ..).trans
    (guesses.trans (guessEnd.trans (first.trans cursor)))
  have vroom : V ≤ bound := by
    unfold bound visitScale
    change _ ≤ _ + V + W
    omega
  have wroom : x.cursor.widthBound ≤ bound := by
    unfold bound visitScale
    change _ ≤ _ + V + W
    omega
  unfold registerScale
  apply max_le _ (span.trans vroom)
  apply Finset.sup_le
  intro j _
  change LayoutForms.inputs x j ≤ bound
  have within : ∀ a, LayoutForms.inputs x a ≤ bound :=
    vec_le (nV.trans vroom) (vec_le (size.trans vroom) (vec_le shape (vec_le cursor
      (vec_le (safe.widths.trans cursor) (vec_le guess (vec_le wroom (vec_le
        (safe.colors.trans cursor)
        (vec_le (safe.offsets.trans cursor) (vec_le (safe.targets.trans cursor)
          (vec_le (safe.shifts.trans cursor) (fun z => z.elim0)))))))))))
  exact within j

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Capacity
