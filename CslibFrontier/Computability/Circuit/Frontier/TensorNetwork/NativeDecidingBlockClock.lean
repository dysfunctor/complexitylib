/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockClock
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingSchedule

/-!
# Clock charge for the guarded shrinking schedule

Each level pays five more ticks in its successful bound for the guarded slot and numbering
passes. The recursive guard adds three ticks per interior level to the uniform upper bound.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open Geometry SixPartyLayout ShrinkVertexStep NativeBlock

private theorem terminal_cost (p : Params) (n j r out : ℕ) :
    Terminal.cost p.admission p.ranking n j r out true = terminalTime p n j r out + 5 := by
  simp only [Terminal.cost, NativeDecidingGraph.time, admissionTime, terminalTime, levelTime,
    NativeDecidingSlots.count, NativeDecidingSlots.arcs, ite_true]
  omega

private theorem interior_cost (p : Params) (n j next tail : ℕ) :
    Interior.cost p.admission p.ranking n j next tail true = interiorTime p n j next tail + 5 := by
  simp only [Interior.cost, NativeDecidingGraph.time, admissionTime, interiorTime, levelTime,
    NativeDecidingSlots.count, NativeDecidingSlots.arcs, ite_true]
  omega

/-- The uniform deciding bound exceeds the old successful shrinking clock by a fixed
additive amount depending only on the public degree list. -/
theorem ticks_eq (i t : Params) (port suffix : ℕ) (js : List ℕ) (n j : ℕ) :
    ticks i t port suffix js n j = NativeBlock.time i t port suffix js n j + js.length * 8 + 5 := by
  induction js generalizing n j with
  | nil => simpa only [ticks, NativeBlock.time, List.length_nil, Nat.zero_mul, Nat.add_zero] using
      terminal_cost t n j (port + suffix) (2 ^ port)
  | cons next js ih =>
    rw [ticks, NativeBlock.time, interior_cost, ih, List.length_cons]
    omega

/-- The complete deciding clock scales linearly in the starting vertices and free lane words
at fixed public degrees. -/
theorem ticks_le (i t : Params) (port suffix : ℕ) (js : List ℕ) (n j : ℕ) (hn : 0 < n) :
    ticks i t port suffix js n j ≤ n * 2 ^ suffix * ticks i t port 0 js 1 j := by
  rw [ticks_eq, ticks_eq, Nat.mul_add, Nat.mul_add]
  have scaled := time_scale i t port suffix n hn js 1 j
  rw [Nat.mul_one] at scaled
  have positive := Nat.mul_pos hn (Nat.two_pow_pos suffix)
  have fixed (v : ℕ) : v ≤ n * 2 ^ suffix * v := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right v positive
  exact Nat.add_le_add (Nat.add_le_add scaled (fixed _)) (fixed _)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
