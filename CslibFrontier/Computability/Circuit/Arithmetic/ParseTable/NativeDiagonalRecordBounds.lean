/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalJobRoom
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalDimensionBounds

/-! # Bounds on the base records and halo words at each output -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

/-- A single choice of local depth controls both record lengths, the network and directory
widths, the number of claim copies and the total storage across all outputs. -/
structure DiagonalRecordBounds {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (C n wc m depth h W hdrBound : ℕ) : Prop where
  depth_le : depth ≤ m.log2 + 1
  size : W.size ≤ m.log2 + 1
  width : Capacity.width T depth W ≤ m
  directory : Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1) ≤ m.log2 + 1
  copies : localCopyBound T depth W < 2 ^ m.log2
  halo : (unionLengthBound T depth W : ℝ) ≤ 3 * (C : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ)
  base :
    let q := Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)
    (diagonalBaseLength T depth W (clockRoot m) m (localPadded T depth W) q wc hdrBound : ℝ) ≤
      (600 * (C : ℝ) + 1800) * (m : ℝ) ^ (13 / 400 : ℝ)
  tables :
    let q := Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)
    let base := diagonalBaseLength T depth W (clockRoot m) m (localPadded T depth W) q wc hdrBound
    2 ^ (depth * T.degrees.length) * T.outputBases depth h * (base + unionLengthBound T depth W) ≤
      (wc + 1) * n

/-- The encoded head and the halo both fit the power needed for the short clock. -/
theorem diagonal_record_sizes {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) {m depth W0 C_T A : ℕ}
    (hm1 : (1 : ℝ) ≤ m) (hW0_le_m : W0 + 1 ≤ m) (hDepth_le_log : depth ≤ m.log2 + 1)
    (hAR : (A : ℝ) ≤ (m : ℝ) ^ (1 / 800 : ℝ))
    (hLog5 : ((m.log2 + 1 : ℕ) : ℝ) ^ 5 ≤ (m : ℝ) ^ (1 / 80 : ℝ))
    (hUnionB : unionLengthBound T depth W0 ≤ C_T * A ^ 3 * (W0.size + depth + 1))
    (hHeadB : compactHeadSizeBound T depth W0 ≤ C_T * A ^ 16 * (W0.size + depth + 1) ^ 4) :
    (unionLengthBound T depth W0 : ℝ) ≤ 3 * (C_T : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ) ∧
    ((compactHeadSizeBound T depth W0 * (W0.size + 1) : ℕ) : ℝ) ≤
      243 * (C_T : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ) := by
  have hw : W0.size ≤ m.log2 + 1 :=
    Nat.size_le.mpr ((show W0 < m from hW0_le_m).trans Nat.lt_log2_self)
  let L : ℝ := ((m.log2 + 1 : ℕ) : ℝ)
  let S : ℝ := ((W0.size + depth + 1 : ℕ) : ℝ)
  have hS : S ≤ 3 * L := by
    dsimp only [S, L]
    exact_mod_cast (by omega : W0.size + depth + 1 ≤ 3 * (m.log2 + 1))
  -- Both records have at most sixteen factors of A and five logarithmic factors.
  have bound (k : ℕ) (hk : k ≤ 16) {s c : ℝ} (hs : 0 ≤ s)
      (hc : s ≤ c * (m : ℝ) ^ (1 / 80 : ℝ)) :
      (C_T : ℝ) * (A : ℝ) ^ k * s ≤ c * C_T * (m : ℝ) ^ (13 / 400 : ℝ) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (Nat.cast_nonneg _) hAR k).trans
      (pow_le_pow_right₀ (Real.one_le_rpow hm1 (by norm_num)) hk)) (Nat.cast_nonneg C_T)) hc hs
      (by positivity)).trans_eq <| by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (13 / 400 : ℝ) = 1 / 800 * (16 : ℕ) + 1 / 80 by norm_num,
        Real.rpow_add (zero_lt_one.trans_le hm1)]
      ring
  refine ⟨le_trans (show (unionLengthBound T depth W0 : ℝ) ≤ (C_T : ℝ) * (A : ℝ) ^ 3 * S by
      dsimp only [S]
      exact_mod_cast hUnionB)
    (bound 3 (by decide) (by positivity)
      (hS.trans (mul_le_mul_of_nonneg_left ((le_self_pow₀
        (Nat.one_le_cast.mpr (Nat.succ_pos m.log2)) (by decide : 5 ≠ 0)).trans hLog5)
        (by norm_num)))), ?_⟩
  have hSize : S ^ 4 * ((W0.size + 1 : ℕ) : ℝ) ≤ 243 * (m : ℝ) ^ (1 / 80 : ℝ) := by
    have hWord : ((W0.size + 1 : ℕ) : ℝ) ≤ 3 * L :=
      (Nat.cast_le.mpr (by omega : W0.size + 1 ≤ W0.size + depth + 1)).trans hS
    calc _ ≤ (3 * L) ^ 4 * (3 * L) := by gcongr
      _ = 243 * L ^ 5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLog5 (by norm_num)
  refine le_trans ?_ (bound 16 le_rfl (by positivity) hSize)
  rw [Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by
      dsimp only [S]
      exact_mod_cast hHeadB) (by positivity)

/-- The base, including machine headers and the seed table, has the same exponent as
the compact head. This estimate covers both the local processor and the global scan. -/
theorem diagonal_base_length {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) {wc hdrBound m depth W0 C_T padded qDir : ℕ}
    (hm : (1 : ℝ) ≤ m)
    (hdiv : ((BinaryLane.divisor T.degrees ^ depth : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 800 : ℝ))
    (hLog : ((m.log2 + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 80 : ℝ))
    (hw : ((wc + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 80 : ℝ))
    (hp : padded ≤ m) (hq : qDir ≤ m.log2 + 1)
    (hh : ((4 * hdrBound + 8 : ℕ) : ℝ) ≤ (m : ℝ) ^ (13 / 400 : ℝ))
    (hHead : ((compactHeadSizeBound T depth W0 * (W0.size + 1) : ℕ) : ℝ) ≤
      243 * (C_T : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ)) :
    (diagonalBaseLength T depth W0 (clockRoot m) m padded qDir wc hdrBound : ℝ) ≤
      (600 * (C_T : ℝ) + 1800) * (m : ℝ) ^ (13 / 400 : ℝ) := by
  let z := (m : ℝ) ^ (13 / 400 : ℝ)
  have hz : 1 ≤ z := Real.one_le_rpow hm (by norm_num)
  have grow : (m : ℝ) ^ (1 / 80 : ℝ) ≤ z := Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
  have hroot : (clockRoot m : ℝ) ≤ z + z := (clockRoot_le m).trans
    (add_le_add (Real.rpow_le_rpow_of_exponent_le hm (by norm_num)) hz)
  have hSz : ((m.size + padded.size + qDir : ℕ) : ℝ) ≤ ((3 * (m.log2 + 1) : ℕ) : ℝ) := by
    have := Nat.size_le.mpr (Nat.lt_log2_self (n := m))
    have := Nat.size_le_size hp
    exact_mod_cast (by omega : m.size + padded.size + qDir ≤ 3 * (m.log2 + 1))
  have hSeeds : ((BinaryLane.divisor T.degrees ^ depth : ℕ) : ℝ) *
      (2 * (2 * ((wc : ℝ) + 1) + 1 + ((wc : ℝ) + 1)) + 1) ≤ 15 * z := by
    push_cast at hw
    refine (mul_le_mul hdiv (show 2 * (2 * ((wc : ℝ) + 1) + 1 + ((wc : ℝ) + 1)) + 1 ≤
          15 * (m : ℝ) ^ (1 / 80 : ℝ) by
        linarith only [hw, Real.one_le_rpow hm (by norm_num : (0 : ℝ) ≤ 1 / 80)])
      (by positivity) (by positivity)).trans ?_
    rw [mul_left_comm, ← Real.rpow_add (zero_lt_one.trans_le hm)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm (by norm_num))
      (by norm_num)
  unfold diagonalBaseLength
  push_cast at hSz hLog hw hh hHead hSeeds ⊢
  linarith only [hroot, hSz, hLog, hw, hh, hHead, hSeeds, grow, hz,
    show 0 ≤ (C_T : ℝ) * z by positivity]

/-- Charge the base records and their halos together. The two powers of the growth
factor account for the number of layouts and the number of outputs per layout. -/
theorem diagonal_table_bound {n m wc C A layouts outB base halo : ℕ}
    (hm : (1 : ℝ) ≤ m) (hmn : m ≤ n) (hl : layouts ≤ A) (ho : outB ≤ (wc + 1) * A)
    (hA : (A : ℝ) ^ 2 ≤ (m : ℝ) ^ ((2 : ℝ) / 800))
    (hb : (base : ℝ) ≤ (600 * (C : ℝ) + 1800) * (m : ℝ) ^ (13 / 400 : ℝ))
    (hh : (halo : ℝ) ≤ 3 * (C : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ))
    (hRoom : (603 * (C : ℝ) + 1800) * (m : ℝ) ^ (1 / 5 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ)) :
    layouts * outB * (base + halo) ≤ (wc + 1) * n := by
  have hVolume : A ^ 2 * (base + halo) ≤ m := (Nat.cast_le (α := ℝ)).mp <| by
    rw [Nat.cast_mul, Nat.cast_pow]
    refine (mul_le_mul hA (show ((base + halo : ℕ) : ℝ) ≤
        (603 * (C : ℝ) + 1800) * (m : ℝ) ^ (13 / 400 : ℝ) by
      rw [Nat.cast_add]
      linarith only [hb, hh]) (by positivity) (by positivity)).trans ?_
    rw [mul_left_comm, ← Real.rpow_add (zero_lt_one.trans_le hm)]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm (by norm_num))
      (by positivity)).trans (hRoom.trans (Real.rpow_le_self_of_one_le hm (by norm_num)))
  calc _ ≤ A * ((wc + 1) * A) * (base + halo) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hl ho)
    _ = (wc + 1) * (A ^ 2 * (base + halo)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (hVolume.trans hmn)

/-- The table budget bounds both indices and the full padded store, including seeds and
the fixed per-output fields. -/
theorem DiagonalRecordBounds.static_bounds {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} {C n wc m depth h W hdrBound M pad : ℕ}
    (records : DiagonalRecordBounds T C n wc m depth h W hdrBound)
    (hh : 0 < h) (hn : n ≤ M) (hw : wc ≤ M)
    (hpad : 4 * ((T.degree + 20) * (M + 1) ^ 2) ≤ pad / 4) :
    let q := Nat.clog 2 (T.fieldGrowth ^ depth * (W + 1) + 1)
    let base := diagonalBaseLength T depth W (clockRoot m) m (localPadded T depth W) q wc hdrBound
    let halo := unionLengthBound T depth W
    let layouts := 2 ^ (depth * T.degrees.length)
    let outB := T.outputBases depth h
    0 < outB ∧ layouts ≤ n ∧ outB ≤ n ∧
      layouts * (1 + outB * (4 * base + 2 * BinaryLane.divisor T.degrees ^ depth +
        3 * halo + 2 * (T.degree + T.degree) + 10)) ≤ pad / 4 := by
  intro q base halo layouts outB
  have ho : 0 < outB := hh.trans_le (T.le_outputBases depth h)
  have ht : layouts * outB * (base + halo) ≤ (wc + 1) * n := records.tables
  have hCount : layouts * outB ≤ n :=
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ (show wc + 1 ≤ base + halo by
      unfold base diagonalBaseLength
      omega)).trans (ht.trans_eq (Nat.mul_comm _ _))) (Nat.succ_pos wc)
  refine ⟨ho, (Nat.le_mul_of_pos_right _ ho).trans hCount,
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans hCount, le_trans ?_ hpad⟩
  let X := (M + 1) ^ 2
  have hX : layouts * outB * base + layouts * outB * halo ≤ X :=
    Nat.mul_add (layouts * outB) base halo ▸ ht.trans
      ((Nat.mul_le_mul (Nat.succ_le_succ hw) (Nat.le.step hn)).trans_eq (sq (M + 1)).symm)
  have h1 : layouts * outB ≤ X :=
    (Nat.le_mul_of_pos_right _ (by
      unfold base diagonalBaseLength
      omega)).trans ((Nat.le_add_right ..).trans hX)
  have h2 : layouts ≤ X := (Nat.le_mul_of_pos_right _ ho).trans h1
  have h3 : layouts * outB * BinaryLane.divisor T.degrees ^ depth ≤ X :=
    (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_add_left ..).trans (Nat.le_add_right ..)))).trans ((Nat.le_add_right ..).trans hX)
  have h4 := Nat.mul_le_mul_left (4 * T.degree + 10) h1
  calc _ = layouts + 4 * (layouts * outB * base) +
        2 * (layouts * outB * BinaryLane.divisor T.degrees ^ depth) +
        3 * (layouts * outB * halo) + (4 * T.degree + 10) * (layouts * outB) := by ring
    _ ≤ X + 4 * X + 2 * X + 3 * X + (4 * T.degree + 10) * X := by omega
    _ ≤ _ := by
      rw [show X + 4 * X + 2 * X + 3 * X + (4 * T.degree + 10) * X =
            (4 * T.degree + 20) * X by ring,
        show 4 * ((T.degree + 20) * X) = (4 * T.degree + 80) * X by ring]
      exact Nat.mul_le_mul_right X (by omega)

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
