/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalGrowthBounds

/-! # Finite word bounds at the diagonal parameters -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open RecordWords RecordWords.NativeLinked

/-- The iteration stage and all its growth bits are covered by the logarithmic margin. -/
theorem diagonal_stage_width {K D : Type} [Field K] [Fintype D]
    (T : BlockTables K D) {n m W0 depth wc : ℕ}
    (hm_le_n : m ≤ n) (hW0_size : W0.size ≤ m.log2 + 1) (hDepth_le_log : depth ≤ m.log2 + 1)
    (h : (n.log2 + 1) * (growthBits T + 1) + (T.fieldGrowth + 20) ≤ wc) :
    stageBits T W0 + depth * growthBits T + 2 ≤ wc := by
  have hmlog : m.log2 ≤ n.log2 := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right hm_le_n
  have hs := stageBits_le_size_add T W0
  have hd := Nat.mul_le_mul_right (growthBits T) (by omega : depth ≤ n.log2 + 1)
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

/-- Collect the actual word bounds after the output clock estimate is available. -/
theorem diagonal_suffix_fits {K D : Type} [Field K] [Fintype D]
    (T : BlockTables K D)
    {n R wc s clock m low depth h W0 qDir digits Rc J E outB C_adm e_adm descM : ℕ}
    (hFit : Fits wc (2048 * (n * R) ^ 2)) (hn4096 : 4096 ≤ n) (hR_pos : 1 ≤ R)
    (hm_le_n : m ≤ n) (h2low : 2 ^ low ≤ n) (hLane : 2 ^ h * 2 ^ low ≤ 4 * (n * R) ^ 2)
    (hClk_le_nR : clock ≤ n * R) (hWc1_n : wc + 1 ≤ n)
    (hlay : 2 ^ (depth * T.degrees.length) ≤ n)
    (hqDir : qDir ≤ digits + 1) (h2d : 2 ^ digits ≤ n) (hParts : Rc ≤ clock ∧ J ≤ clock)
    (hE : E = J * T.degree) (hDeg_R : T.degree ≤ R)
    (hh : h ≤ wc + 1) (hdepth : depth ≤ m.log2 + 1)
    (hcap : Capacity.width T depth W0 ≤ m) (hout : outB ≤ n)
    (hBig : C_adm * (5 * n) ^ e_adm * ((wc + 1) ^ 2 + 1) ≤ R)
    (hCol_R : columnParameterBudget (s + n + wc) ≤ R)
    (hs_R : s ≤ R) (hDesc_R : descM ≤ R) (hOp_n : operandBound ≤ n) :
    let M := s + n + wc
    Fits wc (C_adm * (n * R * (wc + 1) ^ 2 + 1) *
      (h + depth + Capacity.width T depth W0 + outB + 10) ^ e_adm) ∧
    Fits wc (2 ^ h * 2 ^ low + 2 ^ low) ∧
    Fits wc (R * (2 * n - 1) * 6 + R * n + columnParameterBudget M + 2 ^ low + 7) ∧
    Fits wc (2 ^ (depth * T.degrees.length)) ∧
    Fits wc (2 ^ qDir) ∧ Fits wc (E * 2 ^ qDir) ∧ Fits wc (J * 2 ^ digits) ∧
    Fits wc Rc ∧
    Fits wc (NativeVerifier.space s n (2 * n - 1) R + R * (2 * n - 1) + R +
      6 * ((2 * n - 1) + 1) + s + 2 * n + 2) ∧
    Fits wc operandBound ∧ Fits wc (4 * (descM + clock)) := by
  intro M
  change columnParameterBudget M ≤ R at hCol_R
  have hdl : m.log2 ≤ m := Nat.log2_le_self _
  let size := h + depth + Capacity.width T depth W0 + outB + 10
  have hS : size ≤ 5 * n := by unfold size; omega
  have hColSpan : counterSpan (n * 2) s n ≤ columnParameterBudget M := by
    rw [counterSpan_eq_card]
    exact card_signedColumnParam_le (by unfold M; omega) (by unfold M; omega)
  have hn1 : 1 ≤ n := by omega
  have hsq := Nat.le_self_pow (by decide : 2 ≠ 0) (n * R)
  have h2q : 2 ^ qDir ≤ n * 2 := by
    refine (Nat.pow_le_pow_right (by decide) hqDir).trans ?_
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ h2d
  have hRn1 : R ≤ n * R := Nat.le_mul_of_pos_left R hn1
  have hnr1 : n ≤ n * R := Nat.le_mul_of_pos_right n hR_pos
  have hR2n : R * (2 * n - 1) ≤ 2 * (n * R) := by
    calc R * (2 * n - 1) ≤ R * (2 * n) := Nat.mul_le_mul_left R (by omega)
      _ = 2 * (n * R) := by ring
  have hJ := hParts.2.trans hClk_le_nR
  have hJobs : J * 2 ^ digits ≤ (n * R) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hJ (h2d.trans hnr1)
  have hDirectory : E * 2 ^ qDir ≤ 2 * (n * R) ^ 2 := by
    rw [hE]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hJ hDeg_R) h2q).trans_eq (by ring)
  have hRn := Nat.mul_comm R n
  have hSpace : NativeVerifier.space s n (2 * n - 1) R ≤
      100 * (n * R) + 10 * columnParameterBudget M + 100 := by
    dsimp only [NativeVerifier.space, NativeVerifier.stackBase, NativeVerifier.packedLayout]
    omega
  have hAdmission : C_adm * (n * R * (wc + 1) ^ 2 + 1) * size ^ e_adm ≤ (n * R) ^ 2 := by
    have hCost : n * R * (wc + 1) ^ 2 + 1 ≤ n * R * ((wc + 1) ^ 2 + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    calc
      _ ≤ C_adm * (n * R * ((wc + 1) ^ 2 + 1)) * (5 * n) ^ e_adm :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hCost) (Nat.pow_le_pow_left hS _)
      _ = (n * R) * (C_adm * (5 * n) ^ e_adm * ((wc + 1) ^ 2 + 1)) := by ring
      _ ≤ (n * R) ^ 2 := by rw [sq (n * R)]; exact Nat.mul_le_mul_left _ (hBig.trans hRn1)
  refine ⟨hFit.of_le (hAdmission.trans (by omega)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact hFit.of_le (by omega)

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
