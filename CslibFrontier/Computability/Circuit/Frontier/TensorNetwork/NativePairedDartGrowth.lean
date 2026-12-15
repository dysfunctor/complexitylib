/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePairedDartBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLayout

/-!
# Growth of the paired-dart word envelope

When the paired-dart program starts at the rank array of the native shrinking arena, all
of its address and key bounds are affine in the current number of suffix positions.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry ShrinkVertexStep

/-- Linear coefficient including the arena's rank offset and both dart workspaces. -/
def pairedDartRate (j out : ℕ) :=
  let nodes := 2 ^ tagBits (2 ^ j)
  let span := 2 ^ shrinkBits j 0
  let arcs := 2 ^ j * span
  (ArenaSetup.scales j out).rankBase + 16 * nodes * out + 2 * nodes + 24 + out +
    arcs + 2 * span + 9 * arcs * out

theorem pairedDartEnvelope_le (n j r out base : ℕ) (pos : 0 < n) :
    NativePairedDarts.wordEnvelope n j r out (arena n j r out base).rankBase ≤
      base + (n * 2 ^ r) * pairedDartRate j out := by
  let V := n * 2 ^ r
  let nodes := 2 ^ tagBits (2 ^ j)
  let span := 2 ^ shrinkBits j 0
  let arcs := 2 ^ j * span
  have Vpos : 0 < V := Nat.mul_pos pos (Nat.two_pow_pos _)
  have lanes : 2 ^ r ≤ V := Nat.le_mul_of_pos_left _ pos
  have eq : shrinkBits j r = shrinkBits j 0 + r := by simp [shrinkBits, Nat.add_assoc]
  have input : arcCount n j r = V * arcs := by
    change n * 2 ^ j * 2 ^ shrinkBits j r = _
    rw [eq, pow_add]
    dsimp only [V, arcs, span]
    ring
  have child : NativePairedDarts.childPositions n j r = V * nodes := by
    dsimp only [NativePairedDarts.childPositions, V, nodes]
    ring
  have fixed := Nat.le_mul_of_pos_left (24 + out) Vpos
  have tail := Nat.mul_le_mul_right span lanes
  rw [NativePairedDarts.wordEnvelope, NativePairedDarts.endAddress_eq,
    NativePairedDarts.childArcs, child, input, eq, pow_add, ← ArenaSetup.layout_eq]
  change base + V * (ArenaSetup.scales j out).rankBase + 16 + 16 * (V * nodes * out) +
    2 * (V * nodes) + 2 + 6 + out + V * arcs + n * (span * 2 ^ r) +
    span * 2 ^ r + 9 * (V * arcs) * out ≤ _
  have positions : n * (span * 2 ^ r) = V * span := by dsimp only [V]; ring
  rw [positions, Nat.mul_comm span (2 ^ r)]
  calc
    _ ≤ base + V * (ArenaSetup.scales j out).rankBase + 16 * (V * nodes * out) +
        2 * (V * nodes) + V * (24 + out) + V * arcs + V * span + V * span +
        9 * (V * arcs) * out := by omega
    _ = _ := by dsimp only [pairedDartRate, V, nodes, span, arcs]; ring

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
