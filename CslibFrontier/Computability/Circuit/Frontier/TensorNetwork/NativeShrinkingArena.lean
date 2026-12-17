/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLayout
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLayout
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildDartTable
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Compute all seven workspace fields of one shrinking level

For fixed degree and output arity, the counts and address increments are affine functions of
the suffix volume. The two rankings each contribute one sentinel beyond the initial 16 words.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.ArenaSetup

open WordRAM Geometry ShrinkVertexStep

/-- Coefficients per suffix position, before adding the alignment and sentinel words. -/
def scales (j out : ℕ) : Arena :=
  let d := 2 ^ j
  let nodes := 2 ^ tagBits d
  let src := d * 2 ^ shrinkBits j 0
  let bundles := d * nodes
  let motifs := bundles * (3 * quarter d)
  let desc := 6 * src + bundles
  let slots := desc + 12 * motifs
  let count := nodes * out
  let rankBase := slots + 6 * count
  let widths := rankBase + 16 * count + 2 * nodes
  ⟨motifs, desc, slots, count, rankBase, widths, widths + count⟩

def layout (a : Arena) (volume base : ℕ) : Arena :=
  ⟨volume * a.motifs, base + volume * a.desc, base + volume * a.slots + 16,
    volume * a.count, base + volume * a.rankBase + 16, base + volume * a.widths + 18,
    (base + volume * a.widths + 18) + volume * a.count⟩

theorem layout_eq (n j r out base : ℕ) :
    layout (scales j out) (n * 2 ^ r) base = arena n j r out base := by
  have bits : shrinkBits j r = shrinkBits j 0 + r := by simp [shrinkBits, Nat.add_assoc]
  have src : arcCount n j r = (n * 2 ^ r) * (2 ^ j * 2 ^ shrinkBits j 0) := by
    change n * 2 ^ j * 2 ^ shrinkBits j r = _
    rw [bits, pow_add]
    ring
  simp only [layout, scales, arena, src, bundleCount, NativeChildDartTable.dartBase,
    NativeChildRankProducer.rankBase]
  congr 1 <;> ring

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.ArenaSetup
