/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalGrowthBounds
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalGrowthBounds
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalClockBounds
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalRecordBounds
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.LogRpow

/-! # Combining the time and storage estimates for an output schedule -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Real Filter RecordWords.NativeLinked
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Fetch
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot

/-- The admission estimate is polynomial in the principal description size. -/
theorem diagonal_admission_estimate {M n wc C_adm e_adm R : ℕ} (hn : n ≤ M) (hw : wc ≤ M)
    (hCoef : 1000 * (C_adm + 1) * 5 ^ e_adm * (M + 1) ^ (e_adm + 6) ≤ R) :
    C_adm * (5 * n) ^ e_adm * ((wc + 1) ^ 2 + 1) ≤ R := by
  have hp : (wc + 1) ^ 2 ≤ (M + 1) ^ 6 :=
    (Nat.pow_le_pow_left (Nat.succ_le_succ hw) 2).trans
      (Nat.pow_le_pow_right (Nat.succ_pos M) (by decide))
  have h1 : 1 ≤ (M + 1) ^ 6 := Nat.one_le_pow 6 _ (Nat.succ_pos M)
  calc
    _ ≤ C_adm * (5 * (M + 1)) ^ e_adm * (2 * (M + 1) ^ 6) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left 5 (by omega)) _)) (by omega)
    _ = (2 * C_adm) * 5 ^ e_adm * (M + 1) ^ (e_adm + 6) := by rw [mul_pow, pow_add]; ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega :
      2 * C_adm ≤ 1000 * (C_adm + 1)))).trans hCoef

/-- Recover a fractional power of the original input after rounding the local clock. -/
theorem diagonal_rounding_saving {n m : ℕ} {ε x : ℝ}
    (h2m : (n : ℝ) ^ ε ≤ 2 * (m : ℝ)) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 / 2 : ℝ) * (n : ℝ) ^ (ε * x) ≤ (m : ℝ) ^ x := by
  have h := Real.rpow_le_rpow (by positivity) h2m hx
  rw [← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)] at h
  have ht : (2 : ℝ) ^ x ≤ 2 := by
    exact Real.rpow_le_self_of_one_le (by norm_num) hx1
  linarith only [h.trans (mul_le_mul_of_nonneg_right ht (by positivity))]

/-- The floor in the local clock gives m^(d+1) ≤ n. Once m covers the fixed coefficient,
even the larger input m costs at most n steps, within the private clock. -/
private theorem local_processor_time {n m c d : ℕ} (hm : 1 ≤ m) (hc : c ≤ m) (hmn : m ≤ n)
    (hfloor : (m : ℝ) ≤ (n : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ))) :
    (c : ℝ) * ((m : ℝ) ^ (1 / 4 : ℝ)) ^ d ≤ (n : ℝ) ^ (20 : ℕ) := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  calc
    _ ≤ (m : ℝ) * (m : ℝ) ^ d := mul_le_mul (Nat.cast_le.mpr hc)
      (pow_le_pow_left₀ (by positivity) (Real.rpow_le_self_of_one_le hm1 (by norm_num)) d)
      (by positivity) (by positivity)
    _ = (m : ℝ) ^ (d + 1) := (pow_succ' _ _).symm
    _ ≤ ((n : ℝ) ^ (1 / ((d + 1 : ℕ) : ℝ))) ^ (d + 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor _
    _ = (n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div,
        inv_mul_cancel₀ (by positivity), Real.rpow_one]
    _ ≤ _ := le_self_pow₀ (Nat.one_le_cast.mpr (hm.trans hmn)) (by decide)

private theorem growth_and_offset {A m : ℕ} (hm : 1 ≤ m) (hA : A ^ 40 ≤ 2 ^ (m.log2 / 20)) :
    ((2 ^ (m.log2 / 20) : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 20 : ℝ) ∧
    (A : ℝ) ≤ (m : ℝ) ^ (1 / 800 : ℝ) := by
  have hpow : (2 ^ (m.log2 / 20) : ℕ) ^ 20 ≤ m := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ 20)).trans
      (Nat.log2_self_le (Nat.ne_of_gt hm))
  have ha : A ^ 800 ≤ m := by
    rw [show 800 = 40 * 20 by decide, pow_mul]
    exact (Nat.pow_le_pow_left hA _).trans hpow
  constructor
  · rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num),
      show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hpow
  · rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num),
      show (800 : ℝ) = ((800 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast ha

/-- Choose the structural constant and depth divisor before the border exponents.
Every permitted clock leaves room for the local jobs, the records and the static tables. -/
theorem exists_localRoom_schedule {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) [IndexedTables T]
    (v : T.Valid) (threshold c_loc d_loc rV hdrBound : ℕ) :
    let ε : ℝ := 1 / ((d_loc + 1 : ℕ) : ℝ)
    ∃ C_T divisor : ℕ, 0 < divisor ∧ ∃ η : ℝ, 0 < η ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ᶠ n : ℕ in atTop,
        let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let wc := ⌈20 * logb 2 ((n : ℝ) * (R : ℝ))⌉₊
        let m := ⌊(n : ℝ) ^ ε⌋₊
        let low := m.log2 / 20
        let depth := ⌈logb 2 (m : ℝ) / (divisor : ℝ)⌉₊
        (n : ℝ) ^ ε ≤ (m : ℝ) + 1 ∧ m ≤ n ∧
        ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ aux : ℕ,
          let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
          let h := RecordWords.NativeLinked.laneBits (2 * U) low
          let clock := U - aux
          let kBus := RowAdjacency.busWidth 115 wc 0 clock
          let W0 := NativeWeightedBucket.inputPortSize h low 115 kBus wc
          threshold ≤ m ∧ 0 < depth ∧ 2 ≤ h ∧ 2 ≤ T.degree ∧
          (∃ suffix, T.inputLanes suffix depth = h) ∧
          (m : ℝ) ^ (divisor : ℝ)⁻¹ ≤ (2 : ℝ) ^ depth ∧
          BorderBucketBounds m R h low clock kBus wc (T.contractionGrowth ^ depth)
            (T.kernelGrowth ^ depth) ∧
          DiagonalJobRoom T depth W0 rV wc m hdrBound c_loc d_loc n ∧
          DiagonalRecordBounds T C_T n wc m depth h W0 hdrBound := by
  intro ε
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos d_loc) (by positivity)
  have hMult : 4 ≤ localScheduleMult T := le_max_left ..
  obtain ⟨divisor, hDiv, η₀, hη₀, hSched⟩ :=
    T.exists_local_border_bucket_schedule_mul v threshold (localScheduleMult T) hMult hε
  obtain ⟨C_T, hCT1, hStruct⟩ := exists_local_structural_bounds T
  obtain ⟨η₁, hη₁, hWordCost⟩ := exists_word_cost_threshold (b := ε / 80) (by positivity)
    (cost := fun w => w + 1) (by fun_prop)
  have hGrowM : Tendsto (fun n : ℕ => ⌊(n : ℝ) ^ ε⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop)
  -- Fixed large constant absorbing all `T, rV, K` prefactors
  let K_job : ℕ := 5000 * C_T * (rV + ScalarIndex.size K + T.degree + 200)
  have hMass := hGrowM.eventually
    (eventually_mul_rpow_le_rpow (a := 1 / 5) (b := 1 / 4) (by norm_num) K_job)
  have hHalf := hGrowM.eventually
    (eventually_mul_rpow_le_rpow (a := 1 / 4) (b := 1 / 2) (by norm_num) 2)
  have hLog := hGrowM.eventually (Nat.eventually_mul_log_add_pow_le_rpow Nat.one_lt_two 0 1 5
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 80))
  have hHeader := hGrowM.eventually
    (eventually_mul_rpow_le_rpow (a := 0) (b := 13 / 400) (by norm_num) (4 * hdrBound + 8 : ℕ))
  refine ⟨C_T, divisor, hDiv, min η₀ η₁, lt_min hη₀ hη₁, fun ρ hρ hη => ?_⟩
  filter_upwards [hSched ρ hρ (hη.trans_le (min_le_left ..)),
    hWordCost ρ hρ (hη.trans_le (min_le_right ..)), hMass, hHalf, hLog, hHeader,
    hGrowM.eventually_ge_atTop (max 1 c_loc)] with n hSc hWc hKM hHalfN hLogN hHdr hLarge
  intro R wc m low depth
  have hfl := floor_rpow_localClock hε hε1 n
  have hm : 1 ≤ m := (le_max_left ..).trans hLarge
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hm0 := zero_lt_one.trans_le hm1
  have hSqrt : (m : ℝ) ^ (1 / 4 : ℝ) ≤ (n.sqrt : ℝ) := by
    refine le_of_add_le_add_right (a := (1 : ℝ)) ?_
    rw [two_mul, ← Real.sqrt_eq_rpow] at hHalfN
    exact (add_le_add_right (Real.one_le_rpow hm1 (by norm_num)) _).trans
      (hHalfN.trans ((Real.sqrt_le_sqrt (Nat.cast_le.mpr hfl.2)).trans
        Real.real_sqrt_le_nat_sqrt_succ))
  have hCloc := local_processor_time hm ((le_max_right ..).trans hLarge) hfl.2
    (d := d_loc) (Nat.floor_le (by positivity))
  have hLog5 : ((m.log2 + 1 : ℕ) : ℝ) ^ 5 ≤ (m : ℝ) ^ (1 / 80 : ℝ) := by
    simpa only [Nat.log2_eq_log_two, Nat.add_zero, Nat.cast_add, Nat.cast_one, one_mul] using hLogN
  have hLog1 := (le_self_pow₀ (Nat.one_le_cast.mpr (Nat.succ_pos m.log2))
    (by decide : 5 ≠ 0)).trans hLog5
  rw [Real.rpow_zero, mul_one] at hHdr
  have hWc_m : ((wc + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ (1 / 80 : ℝ) := by
    have hnm : (n : ℝ) ^ ε ≤ 2 * (m : ℝ) := by linarith only [hfl.1, hm1]
    have h := diagonal_rounding_saving hnm (by norm_num : (0 : ℝ) ≤ 1 / 80) (by norm_num)
    rw [show ε * (1 / 80 : ℝ) = ε / 80 by ring] at h
    exact hWc.trans (by linarith only [h])
  refine ⟨hfl.1, hfl.2, fun b hb0 hb1 aux => ?_⟩
  intro U h clock kBus W0
  let root := clockRoot m
  let padded := localPadded T depth W0
  let qDir := Nat.clog 2 (T.fieldGrowth ^ depth * (W0 + 1) + 1)
  let digits := m.log2
  obtain ⟨hTh, hDepth, hh2, hDeg2, _, hSuf, hAmp, hSav, hPort, _, hProf⟩ :=
    hSc m hfl.1 hfl.2 b hb0 hb1 aux
  have hPortW : ((W0 + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (8 : ℝ)⁻¹ := hPort
  set A := localGrowthBase T ^ depth
  have hA40 : A ^ 40 ≤ 2 ^ low := by
    have := localGrowthBase_pow_le T depth
    rw [Nat.mul_comm 40 depth, pow_mul] at this
    exact this.trans hAmp
  obtain ⟨h2low, hA_real⟩ := growth_and_offset hm hA40
  have hApow : ∀ k : ℕ, (A ^ k : ℝ) ≤ (m : ℝ) ^ ((k : ℝ) / 800) := fun k => by
    calc (A ^ k : ℝ) ≤ ((m : ℝ) ^ (1 / 800 : ℝ)) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hA_real k
      _ = (m : ℝ) ^ ((k : ℝ) / 800) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; ring
  have growth := hStruct depth W0
  have hProd : (A : ℝ) * ((W0 + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 / 8 + 1 / 800 : ℝ) := by
    rw [add_comm (1 / 8 : ℝ), Real.rpow_add hm0, one_div (8 : ℝ)]
    exact mul_le_mul hA_real hPortW (by positivity) (by positivity)
  have hScaled : A * (W0 + 1) ≤ m := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    exact hProd.trans (Real.rpow_le_self_of_one_le hm1 (by norm_num))
  obtain ⟨hW0, hCapacity, hqDir_le⟩ := diagonal_dimension_bounds T hScaled
  have hSize : W0.size ≤ m.log2 + 1 :=
    Nat.size_le.mpr ((show W0 < m from hW0).trans Nat.lt_log2_self)
  have hDepth_le_log : depth ≤ m.log2 + 1 := by
    have h1 : logb 2 (m : ℝ) / (divisor : ℝ) ≤ logb 2 (m : ℝ) :=
      div_le_self (Real.logb_nonneg (by norm_num) hm1) (by exact_mod_cast hDiv)
    have h2 : logb 2 (m : ℝ) < ((m.log2 + 1 : ℕ) : ℝ) := by
      apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hm0).mpr
      rw [Real.rpow_natCast]
      exact_mod_cast Nat.lt_log2_self (n := m)
    exact Nat.ceil_le.mpr (h1.trans h2.le)
  have hExpMono : ∀ {x y : ℝ}, x ≤ y → (m : ℝ) ^ x ≤ (m : ℝ) ^ y := fun hxy =>
    Real.rpow_le_rpow_of_exponent_le hm1 hxy
  have h2CT : 2 * (C_T : ℝ) ≤ K_job := by
    have : 2 * C_T ≤ K_job :=
      (Nat.mul_le_mul_right _ (by decide : 2 ≤ 5000)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    exact_mod_cast this
  have hQuarterM : (m : ℝ) ^ (1 / 4 : ℝ) ≤ m :=
    Real.rpow_le_self_of_one_le hm1 (by norm_num)
  -- The compiler, padding and copy counts use at most four powers of the same base.
  have small {x k : ℕ} (hk : k ≤ 4) (hx : x ≤ C_T * A ^ k * (W0 + 1)) :
      (x : ℝ) ≤ (C_T : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ) := by
    calc
      (x : ℝ) ≤ (C_T : ℝ) * (A ^ k : ℝ) * ((W0 + 1 : ℕ) : ℝ) := by exact_mod_cast hx
      _ ≤ (C_T : ℝ) * (m : ℝ) ^ ((k : ℝ) / 800) * (m : ℝ) ^ (8 : ℝ)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hApow k) (Nat.cast_nonneg _)) hPortW
          (Nat.cast_nonneg _) (by positivity)
      _ ≤ (C_T : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hm0]
        exact mul_le_mul_of_nonneg_left
          (hExpMono (by linarith only [show (k : ℝ) ≤ 4 by exact_mod_cast hk])) (Nat.cast_nonneg _)
  have hRoom : 2 * ((C_T : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ)) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h2CT (by positivity)).trans hKM
  have hQuarter := (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans hRoom
  have hCeilR := (small (by decide : 2 ≤ 4) growth.compile).trans hQuarter
  have hPad_15 := small le_rfl growth.padded
  have hPadR := hPad_15.trans hQuarter
  have hCopyLt : localCopyBound T depth W0 < 2 ^ digits := by
    have hTwice : 2 * localCopyBound T depth W0 ≤ m := by
      have hle := mul_le_mul_of_nonneg_left (small (by decide : 3 ≤ 4) growth.copies)
        (by norm_num : (0 : ℝ) ≤ 2)
      exact_mod_cast hle.trans (hRoom.trans hQuarterM)
    have hlt := Nat.lt_log2_self (n := m)
    rw [pow_succ'] at hlt
    exact Nat.lt_of_mul_lt_mul_left (hTwice.trans_lt hlt)
  have h2low_root : 2 ^ low ≤ root ^ 10 :=
    le_clockRoot_pow_ten (h2low.trans (hExpMono (by norm_num)))
  have h2qDirR : ((2 ^ qDir : ℕ) : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 8 + 1 / 800 : ℝ) := by
    have hq : 2 ^ qDir ≤ 2 * (A * (W0 + 1) + 1) :=
      (Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _)).trans
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.mul_le_mul_right _ growth.field)))
    have hcast := (Nat.cast_le (α := ℝ)).mpr hq
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hcast
    linarith only [hcast, hProd, Real.one_le_rpow hm1
      (by norm_num : (0 : ℝ) ≤ 1 / 8 + 1 / 800)]
  have hdivR := ((Nat.cast_le (α := ℝ)).mpr growth.divisor_le).trans hA_real
  obtain ⟨hUnionR, hHeadR⟩ := diagonal_record_sizes T hm1 hW0 hDepth_le_log hA_real hLog5
    growth.halo growth.head
  have hBaseR := diagonal_base_length T hm1 hdivR hLog1 hWc_m
    (Nat.cast_le.mp (hPadR.trans hQuarterM)) hqDir_le hHdr hHeadR
  have hTableRoom : (603 * (C_T : ℝ) + 1800) * (m : ℝ) ^ (1 / 5 : ℝ) ≤
      (m : ℝ) ^ (1 / 4 : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hKM
    unfold K_job
    push_cast
    nlinarith only [show (1 : ℝ) ≤ C_T by exact_mod_cast hCT1, Nat.cast_nonneg (α := ℝ) rV,
      Nat.cast_nonneg (α := ℝ) (ScalarIndex.size K), Nat.cast_nonneg (α := ℝ) T.degree]
  have hh_le : h ≤ wc + 1 := (Nat.le_add_right h low).trans hProf.clockWidth
  have hPad := le_clockRoot_pow_ten hPadR
  refine ⟨hTh, hDepth, hh2, hDeg2, hSuf, hSav, hProf, ?_, ?_⟩
  · exact ⟨le_clockRoot_pow_ten hCeilR, le_clockRoot_pow m, hPad, h2low_root,
      diagonal_job_budget T hm1 hCT1 h2low hWc_m hdivR hUnionR hPad hPad_15 hBaseR
        hLog1 hqDir_le h2qDirR hKM hSqrt hCloc⟩
  · exact ⟨hDepth_le_log, hSize, hCapacity, hqDir_le, hCopyLt, hUnionR, hBaseR,
      diagonal_table_bound hm1 hfl.2 growth.layouts
        ((growth.outputs h).trans (Nat.mul_le_mul_right A hh_le))
        (hApow 2) hBaseR hUnionR hTableRoom⟩

/-- The short clock bounds both the record count and the number of vertices. -/
theorem diagonal_clock_parts {J X Y G Rc E wc extra clock : ℕ} (hX : 1 ≤ X)
    (hc : extra + 1000 * (wc + 1) ^ 4 * (J * X + Y + G + Rc + E + 1) ≤ clock / 4) :
    Rc ≤ clock ∧ J ≤ clock := by
  have hh := (Nat.le_mul_of_pos_left (J * X + Y + G + Rc + E + 1)
    (by positivity : 0 < 1000 * (wc + 1) ^ 4)).trans ((Nat.le_add_left ..).trans hc)
  have hj := Nat.le_mul_of_pos_right J hX
  omega

/-- The public clock covers all positions, including the directory and payload. -/
theorem diagonal_schedule_time_le
    {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) (iDec tDec : Params) (perDec : ℕ)
    {n R wc clock U m h depth r W0 Rc qDir baseLenB haloLenB C_adm C_T C_tpp hdrBound extra : ℕ}
    {ε δ : ℝ} {energy : ℕ}
    (hr : T.inputLanes r depth = h) (_hh : 2 ≤ h) (hw : h ≤ wc + 1)
    (hnR0 : (0 : ℝ) < n) (hm1 : (1 : ℝ) ≤ m) (_hR : 1 ≤ R) (hd : m.log2 ≤ wc)
    (h2h_m20 : ((2 ^ h : ℕ) : ℝ) ≤ 16 * (U : ℝ) / (m : ℝ) ^ (1 / 20 : ℝ))
    (hM_400_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (7 * ε / 400) ≤ (m : ℝ) ^ (7 / 400 : ℝ))
    (hW0_size : W0.size ≤ m.log2 + 1) (hqDir_le : qDir ≤ 2 * (m.log2 + 1))
    (hUnionR : (haloLenB : ℝ) ≤ 3 * (C_T : ℝ) * (m : ℝ) ^ (13 / 400 : ℝ))
    (hBaseR : (baseLenB : ℝ) ≤ (600 * (C_T : ℝ) + 1800) * (m : ℝ) ^ (13 / 400 : ℝ))
    (hTpp : ∀ W, DecisionRoot.ticksPerPosition T iDec tDec perDec W ≤ C_tpp * (stageBits T W + 1))
    (hRc : (Rc : ℝ) ≤ 1 + (U : ℝ) * (n : ℝ) ^ (-δ) *
      ((8 * (wc + 6) ^ 4 * (257 * T.degree + energy) : ℕ) : ℝ))
    (hissue : ∀ ticks : ℕ, (ticks : ℝ) ≤
      ((U : ℝ) * ((n : ℝ) ^ (-δ) + (n : ℝ) ^ (-(7 * ε / 400))) + R) *
        diagonalIssueCost T.degree (ScalarIndex.size K) C_adm C_T C_tpp hdrBound
          (guessUnit T) (indexUnit T) (growthBits T) T.fieldGrowth energy wc →
      8 * ticks ≤ clock)
    (hPE : extra ≤ clock / 16) :
    let outB := T.outputBases depth h
    let J := outB * 2 ^ r
    let E := outB * T.degree * 2 ^ r
    let G := guessBitCharge T r depth h W0
    extra + 1000 * (wc + 1) ^ 4 *
      (J * (baseLenB + haloLenB + (wc + 1) + (T.degree + 1) * (qDir + 1) +
        ScalarIndex.size K * (m.log2 + 1) + 1) +
        h * 2 ^ h * (DecisionRoot.ticksPerPosition T iDec tDec perDec W0 + C_adm + wc + 1) +
        G + Rc + E * qDir + 1) ≤ clock / 4 := by
    intro outB J E G
    have hJ_le : J ≤ h * 2 ^ h := by
      have hj := outputBases_mul_two_pow_le T v depth r h
      rwa [hr] at hj
    have hStageB : stageBits T W0 ≤ m.log2 + 1 + T.fieldGrowth + 10 :=
      (stageBits_le_size_add T W0).trans (by omega)
    have hG_le : G ≤ (h * 2 ^ h) * (2 * (guessUnit T + indexUnit T) *
        (m.log2 + 1 + T.fieldGrowth + growthBits T + 10)) := by
      have hg := guessBitCharge_le T v r depth h W0
      rw [hr] at hg
      calc G ≤ h * 2 ^ h * (2 * (guessUnit T + indexUnit T)) * (stageBits T W0 + growthBits T) := hg
        _ = h * 2 ^ h * (2 * (guessUnit T + indexUnit T) * (stageBits T W0 + growthBits T)) := by
            ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    have hE_le : E ≤ (h * 2 ^ h) * T.degree := by
      have h1 : E = J * T.degree := by dsimp only [E, J]; ring
      rw [h1]; exact Nat.mul_le_mul_right _ hJ_le
    have hTppW : DecisionRoot.ticksPerPosition T iDec tDec perDec W0 ≤
        C_tpp * (m.log2 + 1 + T.fieldGrowth + 11) :=
      (hTpp W0).trans (Nat.mul_le_mul_left C_tpp (by omega))
    have hbase : 600 * (C_T : ℝ) + 1800 ≤
        (600 * (C_T : ℝ) + 4 * (hdrBound : ℝ) + 2000) * ((wc + 6 : ℕ) : ℝ) :=
      le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) hdrBound])
        (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (by omega)))
    have ht0 := diagonal_issue_bound (Kcard := ScalarIndex.size K) (adm := C_adm) hnR0
      (by omega : h ≤ wc + 6) hd hqDir_le
      h2h_m20 hM_400_ge hUnionR (hBaseR.trans (mul_le_mul_of_nonneg_right hbase (by positivity)))
      hJ_le hE_le hG_le hTppW hRc
    have ht := hissue _ (ht0.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Nat.cast_nonneg R)) (Nat.cast_nonneg _)))
    omega

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
