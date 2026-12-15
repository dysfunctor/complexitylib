/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyWidthNetwork
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIteratedNetworks

/-!
# Match the butterfly lane width to the selected recursive depth

The positive-depth block uses a known fixed number of lane bits per
iteration. Any remaining lane bits become the suffix. A nonempty expander
port type and the block's slot capacity provide two distinct butterfly slots.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open Geometry

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}

/-- A valid block with at least one expander slot accommodates both initial butterfly ports. -/
theorem butterfly_input_degree [Nonempty D] (valid : B.Valid) : 2 ≤ B.degree := by
  change 2 ≤ 2 ^ B.degrees.headD B.port
  have card : 0 < Fintype.card D := Fintype.card_pos
  exact (show 2 ≤ 1 + Fintype.card D by omega).trans valid.slotsFit

/-- Reserve the required first-stage coordinates and the full recursive lane
budget inside the original butterfly. Only the numerical depth budget is
required beyond positive depth and a valid block. -/
theorem exists_butterfly_lane_suffix (valid : B.Valid) {h depth : ℕ} (positive : 0 < depth)
    (budget : depth * laneBits B.port 0 B.degrees ≤ h) :
    ∃ j tail suffix, B.degrees = j :: tail ∧ B.degree = 2 ^ j ∧
      B.inputLanes suffix depth = h ∧
      h = shrinkBits j (laneBits B.port (B.inputLanes suffix (depth - 1)) tail) ∧ 2 ≤ h := by
  cases degrees : B.degrees with
  | nil =>
    have hDiv := valid.positions
    simp only [degrees, divisor] at hDiv
    omega
  | cons j tail =>
    let suffix := h - depth * laneBits B.port 0 B.degrees
    have hSuffix : B.inputLanes suffix depth = h := by
      rw [B.inputLanes_eq]
      exact Nat.add_sub_of_le budget
    have hFirst : h = shrinkBits j (laneBits B.port (B.inputLanes suffix (depth - 1)) tail) := by
      cases depth with
      | zero => omega
      | succ depth =>
        rw [← hSuffix, BlockTables.inputLanes, degrees]
        rfl
    have hSize : 2 ≤ laneBits B.port 0 B.degrees := by
      rw [degrees, laneBits]
      have hPos : 1 ≤ 2 ^ j := Nat.two_pow_pos _
      omega
    have hTwo : 2 ≤ h := hSize.trans ((Nat.le_mul_of_pos_left _ positive).trans budget)
    exact ⟨j, tail, suffix, rfl, by simp only [BlockTables.degree, degrees, List.headD_cons],
      hSuffix, hFirst, hTwo⟩

/-- Positive-depth iteration of a valid block has room for both butterfly cursors. -/
theorem inputLanes_two_le (valid : B.Valid) (suffix depth : ℕ) (positive : 0 < depth) :
    2 ≤ B.inputLanes suffix depth := by
  have budget : depth * laneBits B.port 0 B.degrees ≤ B.inputLanes suffix depth := by
    rw [B.inputLanes_eq]
    exact Nat.le_add_right _ _
  obtain ⟨_, _, _, _, _, _, _, size⟩ := exists_butterfly_lane_suffix valid positive budget
  exact size

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Butterfly.Layers Butterfly.NativeWeightedBucket

/-- The actual clock is an admissible initial network for the weighted
iteration. Every numbered arc has at most the physical port width. -/
theorem exists_paddedButterflyIterationInput [Nonempty D] (valid : B.Valid)
    {h depth low t r k w : ℕ} (positive : 0 < depth)
    (budget : depth * laneBits B.port 0 B.degrees ≤ h)
    (pre : List (BitString (EventOutput.outputWidth w))) (cap : pre.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : RowAdjacency.Row r k) (g : Result r → K) :
    ∃ (suffix : ℕ) (L : Level h B.degree (B.inputLanes suffix depth)) (N : L.Network K),
      N.value = (Butterfly.Clock.physicalNetwork pre cap cmp control alu p start g).contraction ∧
      ∀ a, N.width a ≤ inputPortSize h low r k w := by
  obtain ⟨_, _, suffix, _, _, lanes, _, hh⟩ := exists_butterfly_lane_suffix valid positive budget
  have hd := butterfly_input_degree valid
  refine ⟨suffix, ?_⟩
  have transport (size : ℕ) (eq : size = h) :
      ∃ (L : Level h B.degree size) (N : L.Network K),
        N.value = (Butterfly.Clock.physicalNetwork pre cap cmp control alu p start g).contraction ∧
        ∀ a, N.width a ≤ inputPortSize h low r k w := by
    subst size
    refine ⟨paddedButterflyLevel hh B.degree,
      paddedButterflyPhysicalNetwork hh hd pre cap cmp control alu p start g,
      paddedButterflyPhysicalNetwork_value hh hd pre cap cmp control alu p start g, ?_⟩
    exact paddedButterflyWidth_le _
  exact transport _ lanes

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
