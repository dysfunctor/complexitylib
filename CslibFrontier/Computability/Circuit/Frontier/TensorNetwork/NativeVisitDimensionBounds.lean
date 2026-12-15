/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitAddressBounds
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedInput
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeWeightedSequence
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockEntry
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePublicFrames
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage

/-!
# Dimensions and private tape ranges of all public layouts

The input volume decreases along the list of visits. Both private tape cursors advance
exactly by the consumed words, so their endpoints stay inside the root reservations.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit.Address

open WordRAM Geometry ShrinkVertexStep

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (T : BlockTables K D)

/-- The full shrinking input volume and both half-open tape intervals at any traversal depth. -/
theorem layout_ranges (v : T.Valid) (suffix shapes depth n : ℕ) (c : Cursor) (raw : ℕ) :
    ∀ x ∈ publicLayouts T suffix shapes depth n c raw,
      x.n * 2 ^ laneBits T.port x.suffix T.degrees ≤ n * 2 ^ T.inputLanes suffix depth ∧
      c.guesses ≤ x.cursor.guesses ∧
      x.cursor.guesses + x.guessWords T ≤ c.guesses + guessSize T suffix depth n ∧
      raw ≤ x.raw ∧ x.raw + x.indexWords T ≤ raw + indexSize T suffix depth n ∧
      x.shapes = shapes := by
  induction depth generalizing n c raw with
  | zero => simp [publicLayouts]
  | succ k ih =>
    let r := T.inputLanes suffix k
    let s : FrameLayout := ⟨n, r, c, raw, shapes⟩
    let next := T.nextBases n
    have nodes : s.nodes T = beforeRefresh T.degrees n := by
      rw [degrees_cons v]
      rfl
    have gs : guessSize T suffix (k + 1) n = s.guessWords T + guessSize T suffix k next := rfl
    have ix : indexSize T suffix (k + 1) n = s.indexWords T + indexSize T suffix k next := by
      dsimp only [FrameLayout.indexWords]
      rw [nodes]
      rfl
    have child : next * 2 ^ r ≤ n * 2 ^ T.inputLanes suffix (k + 1) :=
      (Nat.le_mul_of_pos_right _ (Nat.zero_lt_two.trans v.positions)).trans_eq
        (T.positions_eq n r).symm
    intro x hx
    rcases List.mem_cons.mp hx with rfl | tail
    · rw [gs, ix]
      exact ⟨le_rfl, le_rfl, Nat.add_le_add_left (Nat.le_add_right ..) _,
        le_rfl, Nat.add_le_add_left (Nat.le_add_right ..) _, rfl⟩
    · obtain ⟨vol, gl, gh, rl, rh, sh⟩ := ih next (s.nextCursor T next)
        (raw + s.indexWords T) x tail
      change c.guesses + s.guessWords T ≤ _ at gl
      change _ ≤ c.guesses + s.guessWords T + _ at gh
      rw [gs, ix]
      exact ⟨vol.trans child, (Nat.le_add_right ..).trans gl, gh.trans_eq (Nat.add_assoc ..),
        (Nat.le_add_right ..).trans rl, rh.trans_eq (Nat.add_assoc ..), sh⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.Visit.Address
