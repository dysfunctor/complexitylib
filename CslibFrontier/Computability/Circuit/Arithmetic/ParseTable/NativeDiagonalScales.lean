/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BorderClock
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyCapacity
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalScale
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalDiagram
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalExpansion
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalVerifierClock
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalRecordBounds
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalWordBounds
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalScheduleBounds
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalGrowthBounds
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorIssueClock
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.LogRpow

/-! # Simultaneous choices of depth, suffix, record count and polynomial storage -/

public section

open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly (laneBits capacity_laneBits)

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Filter Real
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.NativeWeightedBucket
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open NativeBoundary RecordWords RecordWords.NativeLinked

/-- Choose all public scales before asking for the graph approximation. The same constants
cover the template and every actual query, including the padded verifier program. -/
theorem exists_diagonal_scales
    {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) [IndexedTables T] (v : T.Valid) (eD : D ≃ Fin (Fintype.card D))
    (iDec tDec : Params) (perDec C_adm e_adm rV progLen hdrBound threshold c_loc d_loc : ℕ)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (budget : ℕ → ℕ) (hb : PolynomiallyBounded budget) :
    ∃ (b ρ σ : ℝ) (pad : ℕ → ℕ), b < 1 ∧ ρ < b ∧ 0 < σ ∧ σ < ρ ∧
      PolynomiallyBounded pad ∧ AugmentedGraphReservation b ρ emit addr sel cmp family alu ∧
      ∀ᶠ n : ℕ in atTop,
        let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let wc := ⌈20 * logb 2 ((n : ℝ) * (R : ℝ))⌉₊
        let sz := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
        let M := sz + n + wc
        let clock := ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊
        let lim := diagonalVerifierBudget progLen pad M
        threshold ≤ n ∧ Fits wc (4 * (lim + clock)) ∧
        (∀ len ≤ lim, 100000 * (wc + 1) ^ 4 * ((6 * n + 144) * len) ≤ clock / 16) ∧
        ∃ m clockC r k Rc, threshold ≤ m ∧
          DiagonalScale T iDec tDec perDec C_adm e_adm rV hdrBound c_loc d_loc n R sz wc
            clock clockC m r k Rc (pad M) (budget M) ∧
          DiagonalExpands v eD r k m wc clockC Rc := by
  obtain ⟨C_en, hCen, hexp⟩ := exists_diagonal_expansion T v eD
  let ε : ℝ := 1 / ((d_loc + 1 : ℕ) : ℝ)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨C_T, divSched, hDiv, η_room, hη_room, hRoomSched⟩ :=
    exists_localRoom_schedule T v (max threshold 256) c_loc d_loc rV hdrBound
  let b : ℝ := min (1 / 40 : ℝ) (ε / (4 * (divSched : ℝ) + 200))
  have hb0 : 0 < b := lt_min (by norm_num) (by positivity)
  have hb1 : b < 1 := (min_le_left ..).trans_lt (by norm_num)
  obtain ⟨η_word, hη_word, hWordCost⟩ := exists_word_cost_threshold hb0
    (cost := fun w => 84 * w + 419) (by fun_prop)
  obtain ⟨C_tpp, hTpp⟩ := ticksPerPosition_le_linear T iDec tDec perDec
  -- Fix the polynomial before choosing ρ, uniformly in the public word width.
  let cost := diagonalIssueCost T.degree (ScalarIndex.size K) C_adm C_T C_tpp hdrBound
    (guessUnit T) (indexUnit T) (growthBits T) T.fieldGrowth ⌈C_en⌉₊
  have hcost : PolynomiallyBounded cost := by
    change PolynomiallyBounded (fun w => cost w)
    unfold cost diagonalIssueCost diagonalPositionCost
    fun_prop
  let δ := ε / (divSched : ℝ)
  obtain ⟨hmarg, hz⟩ := diagonal_exponent_margins hε hDiv
    (show b ≤ ε / (4 * (divSched : ℝ) + 200) from min_le_right ..)
  obtain ⟨η_issue, hη_issue, hIssue⟩ := exists_issue_cost_threshold
    (a := 4 * δ / 3) (z := 7 * ε / 400) hb1
    (by unfold δ; linarith only [hmarg, hb0]) (by linarith only [hz, hb0]) hcost
  obtain ⟨ρ, hρ0, hρ_lt, hAugRes⟩ := exists_augmented_reservation_below hb0 hb1
    (lt_min (lt_min hη_room hη_word) hη_issue) emit addr sel cmp family alu
  simp only [lt_min_iff] at hρ_lt
  obtain ⟨hρb, ⟨hρ_room, hρ_word⟩, hρ_issue⟩ := hρ_lt
  have hρ1 : ρ ≤ 1 := (hρb.trans hb1).le
  let σ : ℝ := ρ / 2
  have hσ0 : 0 < σ := half_pos hρ0
  have hσρ : σ < ρ := half_lt_self hρ0
  obtain ⟨pad, hpad, hreserve⟩ :=
    exists_diagonal_padding rV (ScalarIndex.size K) T.degree T.degrees.length hb
  let desc := diagonalVerifierBudget progLen pad
  have hdesc : PolynomiallyBounded desc := polynomiallyBounded_diagonalVerifierBudget progLen hpad
  refine ⟨b, ρ, σ, pad, hb1, hρb, hσ0, hσρ, hpad, hAugRes, ?_⟩
  -- Combined polynomial function bounded by `R` via `eventually_border_resource_le`
  let polyMaster (M : ℕ) : ℕ :=
    budget M + desc M + columnParameterBudget M + M + T.degree +
      1000 * (C_adm + 1) * 5 ^ e_adm * (M + 1) ^ (e_adm + 6)
  have hPolyM : PolynomiallyBounded polyMaster := by
    unfold polyMaster
    fun_prop
  have hMasterR := eventually_border_resource_le hσ0 hσρ
    (polynomiallyBounded_border_wordWidth hρ1) hPolyM 1
  have hCopyR := eventually_copy_le_short_clock hb1 1000
  -- The word width eventually covers the fixed register count and all stage addresses.
  let addrCost := growthBits T + 1 + (T.fieldGrowth + 20 + rV)
  have hLogRho := Nat.eventually_mul_log_add_pow_le_rpow Nat.one_lt_two 0 1 1
    (show (0 : ℝ) < addrCost by unfold addrCost; positivity) hρ0
  have hAdvice := eventually_window_advice_le hb1 hσ0 hσρ
    (polynomiallyBounded_border_wordWidth hρ1) hdesc 100000
  filter_upwards [hAdvice, hRoomSched ρ hρ0 hρ_room, hWordCost ρ hρ0 hρ_word,
    hMasterR, hCopyR, hIssue ρ hρ0 hρ_issue 8, hLogRho,
    eventually_ge_atTop 4096, eventually_ge_atTop operandBound]
    with n hadvice hRoom hWcR hMR hCR hissue hLRho hn4096 hopn
  intro R wc s M clock lim
  have hadv : ∀ len ≤ lim, 100000 * (wc + 1) ^ 4 * ((6 * n + 144) * len) ≤ clock / 16 := by
    unfold lim M wc R
    push_cast
    exact hadvice
  let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
  let m := ⌊(n : ℝ) ^ ε⌋₊
  let low := m.log2 / 20
  let depth := ⌈logb 2 (m : ℝ) / (divSched : ℝ)⌉₊
  let h := Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.laneBits (2 * U) low
  let kBus := RowAdjacency.busWidth 115 wc 0 U
  let W0 := inputPortSize h low 115 kBus wc
  let qDir := Nat.clog 2 (T.fieldGrowth ^ depth * (W0 + 1) + 1)
  let digits := m.log2
  let Rc := ⌈(((h * 2 ^ h : ℕ) : ℝ) * ((T.degree : ℝ) * W0 + C_en)) / (2 : ℝ) ^ depth⌉₊
  have hRoomAt := hRoom.2.2 b hb0.le hb1.le 0
  dsimp only [Nat.sub_zero] at hRoomAt
  obtain ⟨hmTh, hDepthPos, hh2, hDeg2, hSuf, hSav, hProf, jobs, records⟩ := hRoomAt
  have hn1 : 1 ≤ n := le_trans (by decide) hn4096
  have hnR1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
  have hnR0 := zero_lt_one.trans_le hnR1
  have hR_pos : 1 ≤ R := Nat.one_le_two_pow
  have hX4096 : 4096 ≤ n * R := hn4096.trans (Nat.le_mul_of_pos_right n hR_pos)
  obtain ⟨hwc40, _, h4pow, hFit⟩ := NativeVerifier.border_word_estimates
    (n := n) (R := R) ((by decide : 4 ≤ 4096).trans hX4096)
  have hwcM : wc ≤ M := Nat.le_add_left ..
  have hnM : n ≤ M := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hMasterLe : polyMaster M ≤ R := by
    rw [one_mul] at hMR
    unfold M wc R
    push_cast
    exact hMR
  obtain ⟨hPE, hDesc, hcol, hM_R, hdegree, hCoef⟩ :
      budget M ≤ R ∧ desc M ≤ R ∧ columnParameterBudget M ≤ R ∧ M ≤ R ∧
      T.degree ≤ R ∧
      1000 * (C_adm + 1) * 5 ^ e_adm * (M + 1) ^ (e_adm + 6) ≤ R := by
    dsimp only [polyMaster] at hMasterLe
    omega
  have hBig := diagonal_admission_estimate hnM hwcM hCoef
  have h1000R : 1000 * R ≤ clock := hCR R
  have hnc : n ≤ clock := by omega
  have hCeilLeWc : ⌈(n : ℝ) ^ ρ⌉₊ ≤ wc :=
    diagonal_exponent_le_word h4pow (Nat.le_mul_of_pos_left R hn1)
  have hAddr : (n.log2 + 1) * (growthBits T + 1) + (T.fieldGrowth + 20 + rV) ≤ wc := by
    have hprod : addrCost * (n.log2 + 1) ≤ ⌈(n : ℝ) ^ ρ⌉₊ := by
      apply (Nat.cast_le (α := ℝ)).mp
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.log2_eq_log_two, Nat.add_zero,
        pow_one] using hLRho.trans (Nat.le_ceil _)
    unfold addrCost at hprod
    rw [Nat.add_mul, Nat.mul_comm (growthBits T + 1)] at hprod
    exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _).trans
      (hprod.trans hCeilLeWc)
  have hm_le_n : m ≤ n := hRoom.2.1
  have hm_ge256 : 256 ≤ m := (le_max_right ..).trans hmTh
  have hmpos : 1 ≤ m := le_trans (by decide) hm_ge256
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hmpos
  have hm0 := zero_lt_one.trans_le hm1
  have hDigits : 2 ^ digits ≤ n := (Nat.log2_self_le (Nat.ne_of_gt hmpos)).trans hm_le_n
  have hDig_le_wc : digits ≤ wc :=
    diagonal_exponent_le_word h4pow (hDigits.trans (Nat.le_mul_of_pos_right n hR_pos))
  have hWc1_n : wc + 1 ≤ n :=
    (show wc + 1 ≤ 2 * wc + 17 by omega).trans (hProf.wordWidth.trans hm_le_n)
  have hnU : (n : ℝ) ≤ (R : ℝ) * (n : ℝ) ^ (1 + b) :=
    (Real.self_le_rpow_of_one_le hnR1 (le_add_of_nonneg_right hb0.le)).trans
      (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr hR_pos))
  have hU_ge : (R : ℝ) * (n : ℝ) ^ (1 + b) ≤ (U : ℝ) := Nat.le_ceil _
  have hClk_le_nR : clock ≤ n * R := short_clock_le hn1 hb0.le
  have hU_sq : U ≤ (n * R) ^ 2 := large_clock_le_sq hn1 hb1.le
  obtain ⟨hParserU, hCap2U, hR2n_wc⟩ :=
    diagonal_parser_capacity low hn4096 hR_pos hcol hWcR hU_ge h4pow
  have hH_le_wc : h ≤ wc + 1 := Nat.le_trans (Nat.le_add_right h low) hProf.clockWidth
  have hkBus_le : kBus ≤ wc + 5 := hProf.busWidth
  have hW0_cube : W0 + 1 ≤ 257 * 2 ^ low * (wc + 6) ^ 3 :=
    inputPortSize_le_twoLow_cube h low kBus wc hProf.clockWidth hkBus_le
  have hqDir : qDir ≤ digits + 1 := records.directory
  have hn_le_U : n ≤ U := (Nat.cast_le (α := ℝ)).mp (hnU.trans hU_ge)
  have h2low : 2 ^ low ≤ n :=
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_self m.log2 20)).trans hDigits
  -- The same lane capacity controls both the record charge and the word addresses.
  have hLane : 2 ^ h * 2 ^ low ≤ 4 * U := by
    have hc := (capacity_laneBits (2 * U) low).2
    rw [max_eq_left (by omega : 2 ^ low ≤ 2 * U), pow_add, ← Nat.mul_assoc] at hc
    exact hc
  have h2h_real : ((2 ^ h : ℕ) : ℝ) ≤ 4 * (U : ℝ) / ((2 ^ low : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hLane
  have h2h_m20 : ((2 ^ h : ℕ) : ℝ) ≤ 16 * (U : ℝ) / (m : ℝ) ^ (1 / 20 : ℝ) := by
    refine h2h_real.trans ?_
    rw [show 4 * (U : ℝ) / ((2 ^ low : ℕ) : ℝ) = 16 * U / (4 * ((2 ^ low : ℕ) : ℝ)) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (two_pow_low_ge_rpow hmpos)
  have hfloor : (n : ℝ) ^ ε ≤ 2 * (m : ℝ) := by linarith only [hRoom.1, hm1]
  have hM_div_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (ε / (divSched : ℝ)) ≤ (m : ℝ) ^ (divSched : ℝ)⁻¹ := by
    rw [div_eq_mul_inv ε]
    exact diagonal_rounding_saving hfloor (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast hDiv))
  have hM_400_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (7 * ε / 400) ≤ (m : ℝ) ^ (7 / 400 : ℝ) := by
    rw [show 7 * ε / 400 = ε * (7 / 400) by ring]
    exact diagonal_rounding_saving hfloor (by norm_num) (by norm_num)
  have hStageWc : stageBits T W0 + depth * growthBits T + 2 ≤ wc :=
    diagonal_stage_width T hm_le_n records.size records.depth_le (by omega)
  have hRcCharge := diagonal_record_charge (Rc := Rc) (deg := T.degree) hnR0
    (hH_le_wc.trans (Nat.add_le_add_left (by decide) _)) (Nat.le_of_succ_le hW0_cube) h2h_real
    (hM_div_ge.trans hSav) le_rfl
  rw [show 3 * (4 * δ / 3) / 4 = δ by ring] at hissue
  obtain ⟨r, hr⟩ := hSuf
  change T.inputLanes r depth = h at hr
  let outB := T.outputBases depth h
  let E := outB * T.degree * 2 ^ r
  obtain ⟨hW4, hpref⟩ := hreserve M
  have hdepM : depth ≤ M + 1 := records.depth_le.trans
    (Nat.succ_le_succ ((Nat.log2_le_self m).trans (hm_le_n.trans hnM)))
  obtain ⟨hOutBPos, hLayout, hOut_n, hLayWpad⟩ :=
    records.static_bounds (Nat.zero_lt_two.trans_le hh2) hnM hwcM hW4
  have hExtra : 2 * budget M ≤ clock / 16 := by omega
  have hMasterClock := diagonal_schedule_time_le T v iDec tDec perDec hr hh2
    hH_le_wc hnR0 hm1 hR_pos hDig_le_wc h2h_m20 hM_400_ge records.size
    (hqDir.trans (Nat.le_mul_of_pos_left _ (by decide))) records.halo records.base hTpp
    hRcCharge hissue hExtra
  have hParts := diagonal_clock_parts (Nat.succ_pos _) hMasterClock
  have hs_R : s ≤ R := ((Nat.le_add_right _ n).trans (Nat.le_add_right _ wc)).trans hM_R
  obtain ⟨hfadm, hbase, hfirst, hlam, hq, htot, htotals, hrc, hspace, hop, hf⟩ :=
    diagonal_suffix_fits (E := E) (s := s) T hFit hn4096 hR_pos hm_le_n h2low
      (hLane.trans (Nat.mul_le_mul_left _ hU_sq)) hClk_le_nR hWc1_n hLayout hqDir hDigits
      hParts (Nat.mul_right_comm ..) hdegree hH_le_wc records.depth_le records.width hOut_n hBig
      hcol hs_R hDesc hopn
  -- Replace the positive depth by a successor and use the same suffix for every query.
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hDepthPos)
  change depth = k + 1 at hk
  have hmTh' : threshold ≤ m := (le_max_left ..).trans hmTh
  refine ⟨hmTh'.trans hm_le_n, hf, hadv, m, U, r, k, Rc, hmTh', ?_, ?_⟩
  · refine {
      large := hn4096
      word := hwc40
      registers := by omega
      clockMin := (le_trans (by decide) hn4096).trans hnc
      inputTime := hnc
      clockMax := hClk_le_nR
      grid := hR2n_wc
      operand := hop
      space := hspace
      digits := hDig_le_wc
      ambient := hm_ge256
      size := hm_le_n
      lanes := ?_
      degree := hDeg2
      profile := ?_
      parser := hParserU
      tape := ?_
      base := ?_
      first := hfirst
      jobs := ?_
      layout := ?_
      directory := ?_ }
    all_goals simp only [← hk, hr]
    · exact hh2
    · exact hProf
    · exact hCap2U
    · exact hbase
    · exact jobs
    · exact ⟨hOutBPos, hLayWpad, hpref depth wc hdepM hwcM, hMasterClock⟩
    · exact ⟨hStageWc, hfadm, hlam, hq, htot, htotals, hrc⟩
  · intro hh N hN
    have hcopy : localCopyBound T (k + 1) (inputPortSize (T.inputLanes r (k + 1)) low
        115 kBus wc) < 2 ^ digits := by
      rw [← hk, hr]
      exact records.copies
    simpa only [Rc, W0, ← hk, hr] using hexp hh N hN hcopy

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
