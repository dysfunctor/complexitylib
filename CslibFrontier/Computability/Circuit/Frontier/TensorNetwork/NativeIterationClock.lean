/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockClock
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIteratedNetworks

/-!
# Total shrinking, refresh and graph initialization time along an iteration

The position divisor pays for all later blocks. The coefficient of the total budget depends
only on the fixed block tables and the native public programs.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open Geometry ShrinkVertexStep ForbiddenRows

/-- Cost of producing the next labeled input graph from a refreshed route tape. -/
def nextGraphTime (n j : ℕ) := (15 * (n * 2 ^ j) + 2) + NativeNextLabels.time n j

private theorem graphTime_le (n j : ℕ) (hn : 0 < n) :
    nextGraphTime n j ≤ n * nextGraphTime 1 j := by
  have eqn : nextGraphTime n j + n * 8 = n * nextGraphTime 1 j + 8 := by
    simp only [nextGraphTime, NativeNextLabels.time]
    ring
  have h : 8 ≤ n * 8 := by simpa using Nat.mul_le_mul_right 8 hn
  omega

variable {K D : Type} [Fintype D] (B : BlockTables K D)

/-- Sum over the actual evolution of the lane and base counts. The linking pass is charged
only when another nonempty block follows. -/
def iterationTime (i t : Params) (suffix : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | depth + 1, n =>
    let j := B.degrees.headD B.port
    blockTime i t B.port B.degree (Fintype.card D) (B.inputLanes suffix depth) B.degrees.tail n j +
      (if depth = 0 then 0 else nextGraphTime (B.nextBases n) j) +
      iterationTime i t suffix depth (B.nextBases n)

/-- Public coefficient for all depths of the iteration. -/
def iterationUnit (i t : Params) : ℕ :=
  let j := B.degrees.headD B.port
  blockTime i t B.port B.degree (Fintype.card D) 0 B.degrees.tail 1 j + nextGraphTime 1 j

/-- The sum of all combined block clocks and the intervening graph initialization clocks is
linear in the original number of positions, uniformly over the iteration depth. -/
theorem iterationTime_le (i t : Params) (suffix depth n : ℕ) (hn : 0 < n)
    (divide : 2 ≤ divisor B.degrees) :
    iterationTime B i t suffix depth n ≤
      n * 2 ^ B.inputLanes suffix depth * iterationUnit B i t := by
  induction depth generalizing n with
  | zero => exact Nat.zero_le _
  | succ depth ih =>
    let j := B.degrees.headD B.port
    let r := B.inputLanes suffix depth
    let nodes := B.nextBases n
    let count := nodes * 2 ^ r
    let unit := blockTime i t B.port B.degree (Fintype.card D) 0 B.degrees.tail 1 j
    have grow : n ≤ nodes := B.le_nextBases n
    have hn' := hn.trans_le grow
    have block := blockTime_le i t B.port B.degree (Fintype.card D) r B.degrees.tail n j hn
    have stage : blockTime i t B.port B.degree (Fintype.card D) r B.degrees.tail n j ≤
        count * unit := block.trans (Nat.mul_le_mul_right unit (Nat.mul_le_mul_right _ grow))
    have small : nodes ≤ count := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos r)
    have link : (if depth = 0 then 0 else nextGraphTime nodes j) ≤ count * nextGraphTime 1 j := by
      split
      · exact Nat.zero_le _
      · exact (graphTime_le nodes j hn').trans (Nat.mul_le_mul_right _ small)
    have combined := Nat.add_le_add stage link
    rw [← Nat.mul_add] at combined
    have rest := ih nodes hn'
    change _ ≤ count * iterationUnit B i t at rest
    have double := Nat.add_le_add combined rest
    change _ ≤ count * iterationUnit B i t + count * iterationUnit B i t at double
    have size : n * 2 ^ B.inputLanes suffix (depth + 1) = count * divisor B.degrees :=
      B.positions_eq n r
    apply double.trans
    rw [size, ← Nat.add_mul, ← Nat.mul_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left count divide)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
