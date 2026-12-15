/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionTotals
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePrivateWordBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshGuessBits
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockClock

/-!
# Binary guess charge over the whole shrinking and refresh schedule

Each successive block can need more bits per word. The geometrically decreasing number of
positions bounds the sum using the root width and one fixed table constant at every depth.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open Geometry ShrinkVertexStep BlockTables WordRAM

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- Fixed additional bits sufficient for one public field-growth step. -/
def growthBits := Nat.clog 2 (T.fieldGrowth + 1)

/-- The physical input width of one binary word of either kind at a block. -/
def stageBits (W : ℕ) := growthBits T + Nat.clog 2 (W + 1)

theorem nextWidth_fit (W : ℕ) : Fits (stageBits T W) (T.fieldGrowth * (W + 1)) := by
  change _ < 2 ^ (growthBits T + Nat.clog 2 (W + 1))
  rw [pow_add]
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self T.fieldGrowth) (Nat.zero_lt_succ W)).trans_le
    (Nat.mul_le_mul (Nat.le_pow_clog one_lt_two _) (Nat.le_pow_clog one_lt_two _))

theorem stageBits_next (W : ℕ) :
    stageBits T (T.fieldGrowth * (W + 1)) ≤ stageBits T W + growthBits T := by
  have cap := nextWidth_fit T W
  have bits := Nat.clog_le_of_le_pow (Nat.succ_le_of_lt cap)
  change growthBits T + Nat.clog 2 (T.fieldGrowth * (W + 1) + 1) ≤ _
  simpa only [Nat.add_comm (growthBits T) (stageBits T W)] using
    Nat.add_le_add_left bits (growthBits T)

/-- Private words at one visit, in physical shrinking and refresh order. -/
def headWords (suffix n : ℕ) :=
  guessRows T.port suffix ((T.degrees.headD T.port) :: T.degrees.tail) n * 8 +
    beforeRefresh T.degrees n * 2 ^ suffix * (2 ^ T.port * Fintype.card D)

theorem headWords_eq (suffix n : ℕ) :
    headWords T suffix n = (n * 2 ^ suffix) * (guessUnit T + indexUnit T) := by
  have gs := guessRows_scale T.port suffix n ((T.degrees.headD T.port) :: T.degrees.tail) 1
  have rs := beforeRefresh_scale T.degrees n 1
  rw [Nat.mul_one] at gs rs
  simp only [headWords, gs, rs, guessUnit, indexUnit]
  ring

/-- Exact length of a stage-dependent fixed-width representation of both full input tapes. -/
def guessBitCharge (r : ℕ) : (depth n W : ℕ) → ℕ
  | 0, _, _ => 0
  | k + 1, n, W =>
    headWords T (T.inputLanes r k) n * stageBits T W +
      guessBitCharge r k (T.nextBases n) (T.fieldGrowth * (W + 1))

variable [Field K] [DecidableEq D]

/-- At fixed tables the total charge is linear in the root volume times the root width's
bit length plus a table constant. The bound is uniform over the number of iterations. -/
theorem guessBitCharge_le (v : T.Valid) (r depth n W : ℕ) :
    guessBitCharge T r depth n W ≤ (n * 2 ^ T.inputLanes r depth) *
      (2 * (guessUnit T + indexUnit T)) * (stageBits T W + growthBits T) := by
  induction depth generalizing n W with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let suffix := T.inputLanes r k
    let V := n * 2 ^ T.inputLanes r (k + 1)
    let child := T.nextBases n * 2 ^ suffix
    let U := guessUnit T + indexUnit T
    let b := stageBits T W
    let g := growthBits T
    have half : child * 2 ≤ V :=
      (Nat.mul_le_mul_left child v.positions.le).trans_eq (T.positions_eq n suffix).symm
    have enough : suffix ≤ laneBits T.port suffix T.degrees := by rw [laneBits_eq]; omega
    have sub : n * 2 ^ suffix ≤ V :=
      Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) enough)
    have first := Nat.mul_le_mul_right b (Nat.mul_le_mul_right U sub)
    have suffixBound := ih (T.nextBases n) (T.fieldGrowth * (W + 1))
    have tails : child * (2 * U) ≤ V * U := by
      simpa only [← Nat.mul_assoc] using Nat.mul_le_mul_right U half
    have rest := suffixBound.trans (Nat.mul_le_mul tails
      (Nat.add_le_add_right (stageBits_next T W) g))
    change headWords T suffix n * b + _ ≤ _
    rw [headWords_eq]
    exact (Nat.add_le_add first rest).trans_eq (by dsimp only [b, g, U, V]; ring)

/-- Every word emitted by a selected stage fits its charged number of bits. -/
theorem stageWords_fit (e : D ≃ Fin (Fintype.card D)) {v : T.Valid} (s : Stage T v)
    (old : ∀ a, s.N.width a ≤ s.cursor.widthBound)
    (child : ∀ a, s.network.width a ≤ T.fieldGrowth * (s.cursor.widthBound + 1)) :
    (∀ j, Fits (stageBits T s.cursor.widthBound) (s.guesses.get j)) ∧
      ∀ j, Fits (stageBits T s.cursor.widthBound) ((s.indices e).get j) :=
  ⟨fun j => (nextWidth_fit T _).of_le (s.guesses_le old j),
    fun j => (nextWidth_fit T _).of_le (s.indices_le e child j)⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
