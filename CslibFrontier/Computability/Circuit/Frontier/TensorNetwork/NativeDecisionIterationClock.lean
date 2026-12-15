/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecisionFrameClock
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationClock

/-!
# Linear-volume runtime for the fixed-register iteration decider

The divisor pays for the sequence of shrinking graphs, the dependent refresh checks,
the route initializers, and the loaded register words of every visit.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (T : BlockTables K D)

/-- Charge of one deciding visit in physical volume units, including its row loader. -/
@[expose] def visitUnit (i t : Params) :=
  unitClock T i t + (nextGraphTime 1 (T.degrees.headD T.port) + 3) + (2 * rowSize T i t + 8)

-- The fixed register count is indexed by the public degree list.
/-- The clock bound is uniform over the iteration depth and over every input tape. -/
theorem iterationClock_le (i t : Params) (r shapes depth n : ℕ) (hn : 0 < n)
    (divide : 2 ≤ divisor T.degrees) (c : Cursor) (raw : ℕ) :
    iterationClock T i t r shapes depth n c raw + (2 * rowSize T i t + 8) * depth + 2 ≤
      n * 2 ^ T.inputLanes r depth * (visitUnit T i t + 2) := by
  suffices main : iterationClock T i t r shapes depth n c raw + (2 * rowSize T i t + 8) * depth ≤
      n * 2 ^ T.inputLanes r depth * visitUnit T i t by
    have pos := Nat.mul_pos hn (Nat.two_pow_pos (T.inputLanes r depth))
    rw [Nat.mul_add _ (visitUnit T i t) 2]
    exact Nat.add_le_add main (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right 2 pos)
  induction depth generalizing n c raw with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    let nodes := T.nextBases n
    let count := nodes * 2 ^ f.suffix
    let j := T.degrees.headD T.port
    have grow : n ≤ nodes := T.le_nextBases n
    have pos := hn.trans_le grow
    have small : nodes ≤ count := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos f.suffix)
    have fixed (a : ℕ) : a ≤ count * a := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right a (pos.trans_le small)
    have block : fullClock T i t f ≤ count * unitClock T i t :=
      (fullClock_le T i t f hn).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ grow))
    have labels : (if k = 0 then 0 else nextGraphTime nodes j + 3) ≤
        count * (nextGraphTime 1 j + 3) := by
      rw [Nat.mul_add]
      split
      · exact Nat.zero_le _
      · exact Nat.add_le_add ((graphTime_le nodes j pos).trans (Nat.mul_le_mul_right _ small))
          (fixed 3)
    have head := Nat.add_le_add (Nat.add_le_add block labels) (fixed (2 * rowSize T i t + 8))
    rw [← Nat.mul_add, ← Nat.mul_add] at head
    change _ ≤ count * visitUnit T i t at head
    have rest := ih nodes pos (f.nextCursor T nodes) (raw + f.indexWords T)
    change _ ≤ count * visitUnit T i t at rest
    have size : n * 2 ^ T.inputLanes r (k + 1) = count * divisor T.degrees :=
      T.positions_eq n f.suffix
    rw [size, Nat.mul_succ]
    change fullClock T i t f + (if k = 0 then 0 else nextGraphTime nodes j + 3) +
      iterationClock T i t r shapes k nodes (f.nextCursor T nodes) (raw + f.indexWords T) +
      ((2 * rowSize T i t + 8) * k + (2 * rowSize T i t + 8)) ≤ _
    have double := Nat.add_le_add head rest
    rw [← Nat.add_mul, ← Nat.mul_two] at double
    exact Eq.trans_le (by ac_rfl)
      (double.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left count divide)))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
