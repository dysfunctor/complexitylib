/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeScheduleCapacity
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Bound the actual private shrinking guesses and raw refresh indices

Each eight-word entry is an admitted payload length. Each raw refresh index is a summand
of the restored width of a specific internal dart.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep RefreshNumbering BitString

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D} {v : T.Valid}

theorem Stage.guesses_le (s : Stage T v) (bounded : ∀ a, s.N.width a ≤ s.cursor.widthBound) :
    ∀ j, s.guesses.get j ≤ T.fieldGrowth * (s.cursor.widthBound + 1) := by
  intro j
  let pair := finProdFinEquiv.symm j
  have h := guessWord_le T.grid (.cons s.step s.after) s.N s.M s.tape s.matched
    s.cursor.widthBound bounded pair.1 pair.2
  have len := congrArg List.length (degrees_cons v)
  change s.tape pair.1 pair.2 ≤ _
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [← len]
  exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ T.portFieldFactor)

theorem Stage.indices_le (s : Stage T v) (e : D ≃ Fin (Fintype.card D)) {cap : ℕ}
    (bounded : ∀ a, s.network.width a ≤ cap) : ∀ j, (s.indices e).get j ≤ cap := by
  intro j
  let halves := finProdFinEquiv.symm j
  let vg := (regionIndex s.nodes s.suffix).symm halves.1
  let cd := finProdFinEquiv.symm halves.2
  let d := e.symm cd.2
  refine (s.indexed.payload_eq vg (cd.1, d)).le.trans ?_
  have hi := bounded (restoredDart T.slots (vg.1, cd.1) vg.2 (.inr (.inl d)))
  change (termNetwork s.Z s.M v.portOrder v.loopless T.slots s.term).width _ ≤ cap at hi
  have eq := restoredWidth_internal s.Z T.graph v.portOrder v.loopless T.slots s.M s.term
    vg.1 cd.1 vg.2 d
  exact (Nat.le_add_left ..).trans (eq.symm.le.trans hi)

theorem stageWords_fits (xs : List (Stage T v)) (f : Stage T v → InputWords) {w : ℕ}
    (fit : ∀ s ∈ xs, ∀ a, Fits w ((f s).get a)) : ∀ j, Fits w ((stageWords f xs).get j) := by
  induction xs with
  | nil => exact fun j => Fin.elim0 j
  | cons s ss ih =>
    exact NativeOrdered.fits_append (fit s (.head _))
      (ih fun t ht => fit t (List.mem_cons_of_mem s ht))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
