/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBundleWidths
public import CslibFrontier.Foundations.Data.Fin.BalancedBlocks

/-!
# Offsets of balanced bundle pieces

The closed form used by the native reader agrees with the prefix sum in the packing.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Cslib.ForMathlib.Fin

/-- First bit of balanced piece number i in a concatenation of length total. -/
@[expose] def pieceStart (total pieces i : ℕ) := i * (total / pieces) + min i (total % pieces)

/-- The first bit of a balanced piece is the sum of all preceding piece widths. -/
theorem pieceStart_eq_sum (total pieces : ℕ) (i : Fin pieces) :
    pieceStart total pieces i.val = ∑ t : Fin i.val,
      balancedBlockSize total pieces ⟨t.val, t.isLt.trans i.isLt⟩ := by
  unfold pieceStart balancedBlockSize
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Finset.sum_boole, Nat.cast_id, Fin.card_filter_val_lt]

/-- The end of a balanced piece fits in the original bundle. -/
theorem pieceOffset_add_le (total : ℕ) {pieces : ℕ} (i : Fin pieces) :
    Packing.offset (balancedBlockSize total pieces) id i +
      balancedBlockSize total pieces i ≤ total :=
  (Packing.offset_add_le_sum _ id i).trans_eq (sum_balancedBlockSize total i.pos)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
