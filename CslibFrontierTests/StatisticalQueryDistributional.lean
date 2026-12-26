/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.StatisticalQuery.DistributionalLowerBound
import CslibFrontier.MachineLearning.StatisticalQuery.VStat
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Off-support and threshold boundary tests for distributional SQ and `VSTAT`

Checked boundary witnesses verifying that:
* `discNorm` returns `⊤` and `statDim` returns `0` when the alternative family puts positive mass
  outside `D.support`, and `statDim` returns `0` for negative `κ`;
* `absAvgCorr` and `signedAvgCorr` return `⊤`, `HasSDA` fails, and `sda` / `signedSda` return `0`
  both for disjoint supports and for arbitrarily small `ε`-off-support perturbations, as well as
  for negative `γ`;
* `HasStatDimAtLeast`, `HasSDA`, and `sda` are non-vacuous on a reference distribution without
  full support;
* nonpositive sample budgets (`N = 0`, `N = -1`) give `vstatTol = ⊤` rather than collapsing
  `VSTAT` / `MVSTAT` to an exact zero-error oracle, accept wrong answers, and prevent any algorithm
  from distinguishing disjoint distributions, whereas positive budgets reject wrong answers and
  admit a 1-query distinguisher (including a reply-dependent `ProbOracleComp` `MVSTAT` witness
  realizing infinitely many distinct acceptance probabilities across valid oracles);
* `mvstat_query_lower_bound_of_statDim` is exercised at jointly admitted parameters (`n = 4096`,
  `d = 8`, `κ = 1 / 1024`, `L = 2`) where both `HasStatDimAtLeast` and the `MVSTAT` distinguishing
  premises hold at the theorem's sample budget `t = 1 / (12 * κ ^ 2 * L)`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.StatisticalQueryDistributional

open Cslib.MachineLearning.StatisticalQuery Cslib.Probability Cslib.Probability.PMF Finset
open scoped ENNReal

/-! ### Off-support and negative-threshold boundaries for `discNorm` and `statDim` -/

/-- Disjoint supports have infinite discrimination norm `⊤`. -/
example : discNorm ({PMF.pure true} : Finset (PMF Bool)) (PMF.pure false) = ⊤ := by
  rw [discNorm_eq_top_iff]
  refine ⟨PMF.pure true, mem_singleton_self _, fun hsub => ?_⟩
  have hmem : true ∈ (PMF.pure false).support := hsub (by simp)
  simp at hmem

/-- Disjoint supports have distributional statistical dimension `0` for every threshold `κ`
(including `κ = 0`). -/
example (κ : ℝ) :
    statDim ({PMF.pure true} : Set (PMF Bool)) (PMF.pure false) κ = 0 := by
  by_contra hne
  have hge : ((1 : ℕ) : ℕ∞) ≤ statDim ({PMF.pure true} : Set (PMF Bool)) (PMF.pure false) κ :=
    Order.one_le_iff_ne_zero.mpr hne
  obtain ⟨_, hd1, 𝒟₀, hsub, hne0, hbound⟩ := hasStatDimAtLeast_of_le_statDim le_rfl hge
  obtain ⟨D', hD'⟩ := hne0
  have hEq : D' = PMF.pure true := Set.mem_singleton_iff.mp (hsub hD')
  have hle := hbound 𝒟₀ Subset.rfl ⟨D', hD'⟩
    (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd1))
  have htop : discNorm 𝒟₀ (PMF.pure false) = ⊤ := by
    rw [discNorm_eq_top_iff]
    refine ⟨D', hD', fun hsupp => ?_⟩
    have hmem : true ∈ (PMF.pure false).support := hsupp (by simp [hEq])
    simp at hmem
  rw [htop] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

/-- Negative thresholds yield `statDim = 0` even when `𝒟 = {D}` has `discNorm = 0`. -/
example : statDim ({PMF.pure false} : Set (PMF Bool)) (PMF.pure false) (-1) = 0 := by
  by_contra hne
  have hge : ((1 : ℕ) : ℕ∞) ≤ statDim ({PMF.pure false} : Set (PMF Bool)) (PMF.pure false) (-1) :=
    Order.one_le_iff_ne_zero.mpr hne
  have ⟨hκ, _⟩ := hasStatDimAtLeast_of_le_statDim le_rfl hge
  linarith

/-! ### Off-support and negative-threshold boundaries for `absAvgCorr`, `HasSDA`, `sda` -/

/-- Disjoint supports give `absAvgCorr = ⊤` and refute `HasSDA`. -/
example : absAvgCorr (PMF.pure false) (fun _ : Fin 2 => PMF.pure true) univ = ⊤ := by
  rw [absAvgCorr_eq_top_iff]
  refine ⟨0, mem_univ _, fun hsub => ?_⟩
  have hmem : true ∈ (PMF.pure false).support := hsub (by simp)
  simp at hmem

example : ¬ HasSDA (PMF.pure false) (fun _ : Fin 2 => PMF.pure true) 1 2 := by
  intro h
  have hle := ((hasSDA_iff _ _ _ _).mp h univ (by simp) univ_nonempty).2
  have htop : absAvgCorr (PMF.pure false) (fun _ : Fin 2 => PMF.pure true) univ = ⊤ := by
    rw [absAvgCorr_eq_top_iff]
    refine ⟨0, mem_univ _, fun hsub => ?_⟩
    have hmem : true ∈ (PMF.pure false).support := hsub (by simp)
    simp at hmem
  rw [htop] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

/-- Arbitrarily small `ε`-off-support mass `(1 - ε) δ_false + ε δ_true` against `δ_false` gives
`signedSda = 0` and `sda = 0` for every threshold `γ : ℝ`. -/
example (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (γ : ℝ) :
    let F : Fin 2 → PMF Bool := fun _ => coin ⟨ε, hε0.le, hε1⟩
    sda (PMF.pure false) F γ = 0 ∧ signedSda (PMF.pure false) F γ = 0 := by
  intro F
  have hsigned : signedSda (PMF.pure false) F γ = 0 := by
    by_contra hne
    have h1 : 1 ≤ signedSda (PMF.pure false) F γ := Nat.pos_of_ne_zero hne
    have hle := ((hasSignedSDA_iff _ _ _ _).mp
      (hasSignedSDA_of_le_signedSda h1) univ (by simp) univ_nonempty).2
    have htop : signedAvgCorr (PMF.pure false) F univ = ⊤ := by
      rw [signedAvgCorr_eq_top_iff]
      refine ⟨0, mem_univ _, fun hsub => ?_⟩
      have htrue : true ∈ (F 0).support := by
        rw [PMF.mem_support_iff]
        intro h0
        have : (F 0 true).toReal = 0 := by simp [h0]
        rw [show F 0 = coin ⟨ε, hε0.le, hε1⟩ from rfl, coin_apply_toReal] at this
        simp only [↓reduceIte] at this
        linarith
      have hmem : true ∈ (PMF.pure false).support := hsub htrue
      simp at hmem
    rw [htop] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
  exact ⟨Nat.eq_zero_of_le_zero ((sda_le_signedSda _ _ _).trans_eq hsigned), hsigned⟩

/-- Negative threshold `γ < 0` yields `sda = 0` and `signedSda = 0` even when `F i = D₀`. -/
example : sda (PMF.pure false) (fun _ : Fin 2 => PMF.pure false) (-1) = 0 ∧
    signedSda (PMF.pure false) (fun _ : Fin 2 => PMF.pure false) (-1) = 0 := by
  have hsigned : signedSda (PMF.pure false) (fun _ : Fin 2 => PMF.pure false) (-1) = 0 := by
    by_contra hne
    have h1 : 1 ≤ signedSda (PMF.pure false) (fun _ : Fin 2 => PMF.pure false) (-1) :=
      Nat.pos_of_ne_zero hne
    have hγ := ((hasSignedSDA_iff _ _ _ _).mp
      (hasSignedSDA_of_le_signedSda h1) univ (by simp) univ_nonempty).1
    linarith
  exact ⟨Nat.eq_zero_of_le_zero ((sda_le_signedSda _ _ _).trans_eq hsigned), hsigned⟩

/-! ### Non-vacuous witness without full support on `Fin 3` -/

/-- Lift a Boolean distribution to `Fin 3` supported on `{0, 1}`, putting probability `0` on `2`. -/
private noncomputable def liftFin3 (p : PMF Bool) : PMF (Fin 3) :=
  p.map fun b => if b then (1 : Fin 3) else 0

private lemma liftFin3_apply_zero (p : PMF Bool) : liftFin3 p 0 = p false := by
  simp [liftFin3, PMF.map_apply, tsum_fintype]

private lemma liftFin3_apply_one (p : PMF Bool) : liftFin3 p 1 = p true := by
  simp [liftFin3, PMF.map_apply, tsum_fintype]

private lemma liftFin3_apply_two (p : PMF Bool) : liftFin3 p 2 = 0 := by
  simp [liftFin3, PMF.map_apply, tsum_fintype]

private noncomputable def refFin3 : PMF (Fin 3) :=
  liftFin3 (coin ⟨1 / 2, by norm_num, by norm_num⟩)

private noncomputable def altFin3 : Fin 2 → PMF (Fin 3)
  | 0 => liftFin3 (coin ⟨1 / 4, by norm_num, by norm_num⟩)
  | 1 => liftFin3 (coin ⟨3 / 4, by norm_num, by norm_num⟩)

private lemma refFin3_toReal :
    (refFin3 0).toReal = 1 / 2 ∧ (refFin3 1).toReal = 1 / 2 ∧ (refFin3 2).toReal = 0 := by
  simp only [refFin3, liftFin3_apply_zero, liftFin3_apply_one, liftFin3_apply_two,
    coin_apply_toReal, ENNReal.toReal_zero]
  norm_num

private lemma altFin3_zero_toReal :
    (altFin3 0 0).toReal = 3 / 4 ∧ (altFin3 0 1).toReal = 1 / 4 ∧ (altFin3 0 2).toReal = 0 := by
  simp only [altFin3, liftFin3_apply_zero, liftFin3_apply_one, liftFin3_apply_two,
    coin_apply_toReal, ENNReal.toReal_zero]
  norm_num

private lemma altFin3_one_toReal :
    (altFin3 1 0).toReal = 1 / 4 ∧ (altFin3 1 1).toReal = 3 / 4 ∧ (altFin3 1 2).toReal = 0 := by
  simp only [altFin3, liftFin3_apply_zero, liftFin3_apply_one, liftFin3_apply_two,
    coin_apply_toReal, ENNReal.toReal_zero]
  norm_num

private lemma altFin3_support (i : Fin 2) : (altFin3 i).support ⊆ refFin3.support := by
  intro x hx
  rw [PMF.mem_support_iff] at hx ⊢
  fin_cases x
  · intro h0
    have := refFin3_toReal.1
    change refFin3 0 = 0 at h0
    rw [h0, ENNReal.toReal_zero] at this
    norm_num at this
  · intro h0
    have := refFin3_toReal.2.1
    change refFin3 1 = 0 at h0
    rw [h0, ENNReal.toReal_zero] at this
    norm_num at this
  · fin_cases i
    · exact absurd (liftFin3_apply_two _) hx
    · exact absurd (liftFin3_apply_two _) hx

private lemma abs_pmfExpect_altFin3_sub_le (i : Fin 2) (h : Fin 3 → ℝ)
    (hh : PMF.l2Norm refFin3 h = 1) :
    |PMF.expect (altFin3 i) h - PMF.expect refFin3 h| ≤ 1 / 2 := by
  have hsq : PMF.expect refFin3 (fun x => h x ^ 2) = 1 := (PMF.l2Norm_eq_one_iff refFin3 h).mp hh
  simp only [PMF.expect, Fin.sum_univ_three, refFin3_toReal.1, refFin3_toReal.2.1,
    refFin3_toReal.2.2, zero_mul, add_zero] at hsq ⊢
  have hdiff_bound : |h 0 - h 1| ≤ 2 := by
    have hsq_le : (h 0 - h 1) ^ 2 ≤ 4 := by
      have : (h 0 + h 1) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith
    have := Real.abs_le_sqrt hsq_le
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  match i with
  | 0 =>
    simp only [altFin3_zero_toReal.1, altFin3_zero_toReal.2.1, altFin3_zero_toReal.2.2,
      zero_mul, add_zero]
    have heq : (3 / 4 * h 0 + 1 / 4 * h 1) - (1 / 2 * h 0 + 1 / 2 * h 1) =
        (1 / 4) * (h 0 - h 1) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  | 1 =>
    simp only [altFin3_one_toReal.1, altFin3_one_toReal.2.1, altFin3_one_toReal.2.2,
      zero_mul, add_zero]
    have heq : (1 / 4 * h 0 + 3 / 4 * h 1) - (1 / 2 * h 0 + 1 / 2 * h 1) =
        -(1 / 4) * (h 0 - h 1) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith

/-- Non-vacuous `HasStatDimAtLeast` witness on `Fin 3` where `refFin3 2 = 0` (not full support)
and the ambient family `𝒟` even contains the off-support distribution `PMF.pure 2` outside the
hard subfamily `𝒟₀ = {altFin3 0, altFin3 1}`. -/
example :
    HasStatDimAtLeast ({altFin3 0, altFin3 1, PMF.pure 2} : Set (PMF (Fin 3)))
      refFin3 (1 / 2) 2 := by
  classical
  refine ⟨by norm_num, by omega, {altFin3 0, altFin3 1}, ?_, by simp, ?_⟩
  · intro D' hD'
    simp only [mem_coe, mem_insert, mem_singleton] at hD'
    rcases hD' with rfl | rfl <;> simp
  · intro 𝒟' hsub hne _
    rw [discNorm_le_ofReal_iff (by norm_num)]
    intro h hh
    rw [avgAbsDiff, div_le_iff₀ (Nat.cast_pos.mpr hne.card_pos)]
    calc ∑ D' ∈ 𝒟', |PMF.expect D' h - PMF.expect refFin3 h|
        ≤ ∑ _D' ∈ 𝒟', (1 / 2 : ℝ) := Finset.sum_le_sum fun D' hD' => by
          have hmem := hsub hD'
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact abs_pmfExpect_altFin3_sub_le 0 h hh
          · exact abs_pmfExpect_altFin3_sub_le 1 h hh
      _ = (1 / 2 : ℝ) * (𝒟'.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Non-vacuous `HasSDA` and `sda` witness on `Fin 3` where `refFin3 2 = 0` (no full support):
`HasSDA refFin3 altFin3 (1 / 4) 2` holds and `sda refFin3 altFin3 (1 / 4) = 2`. -/
private theorem hasSDA_altFin3 : HasSDA refFin3 altFin3 (1 / 4) 2 := by
  rw [hasSDA_iff]
  intro A _ hAne
  refine ⟨by norm_num, ?_⟩
  rw [absAvgCorr_eq_ofReal (fun i _ => altFin3_support i),
    ENNReal.ofReal_le_ofReal_iff (by norm_num)]
  have hinner (i j : Fin 2) :
      |PMF.inner refFin3 (PMF.relDensity refFin3 (altFin3 i))
          (PMF.relDensity refFin3 (altFin3 j))| =
        1 / 4 := by
    simp only [PMF.inner, PMF.relDensity, Fin.sum_univ_three, refFin3_toReal.1,
      refFin3_toReal.2.1, refFin3_toReal.2.2, zero_mul, add_zero]
    match i, j with
    | 0, 0 =>
      simp only [altFin3_zero_toReal.1, altFin3_zero_toReal.2.1]
      norm_num
    | 0, 1 =>
      simp only [altFin3_zero_toReal.1, altFin3_zero_toReal.2.1,
        altFin3_one_toReal.1, altFin3_one_toReal.2.1]
      norm_num
    | 1, 0 =>
      simp only [altFin3_zero_toReal.1, altFin3_zero_toReal.2.1,
        altFin3_one_toReal.1, altFin3_one_toReal.2.1]
      norm_num
    | 1, 1 =>
      simp only [altFin3_one_toReal.1, altFin3_one_toReal.2.1]
      norm_num
  have hcard : (0 : ℝ) < (A.card : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hAne.card_pos)
  rw [div_le_iff₀ hcard]
  simp_rw [hinner, sum_const, nsmul_eq_mul]
  linarith [show (A.card : ℝ) * ((A.card : ℝ) * (1 / 4 : ℝ)) = 1 / 4 * (A.card : ℝ) ^ 2 by ring]

example : sda refFin3 altFin3 (1 / 4) = 2 :=
  le_antisymm (by simpa using sda_le_card refFin3 altFin3 (1 / 4))
    (le_sda (by simp) hasSDA_altFin3)

/-! ### Nonpositive sample-budget boundaries for `vstatTol`, `VSTAT`, and `MVSTAT` -/

/-- Indicator query `false ↦ 0, true ↦ 1` on `Bool`. -/
private def boolIndicatorQuery : VStatQuery Bool where
  toFun b := if b then 1 else 0
  mem_Icc' b := by cases b <;> norm_num

/-- `vstatTol` evaluates to `⊤` at `N = 0` and `N = -1` (never collapsing to `0`), and to a finite
positive tolerance at `N = 1`. -/
example :
    vstatTol (1 / 2) 0 = ⊤ ∧ vstatTol (1 / 2) (-1) = ⊤ ∧
      vstatTol (1 / 2) 1 = ENNReal.ofReal 1 := by
  refine ⟨vstatTol_of_nonpos le_rfl, vstatTol_of_nonpos (by norm_num), ?_⟩
  rw [vstatTol_of_pos zero_lt_one]
  congr 1
  have hsq : Real.sqrt (1 / 2 * (1 - 1 / 2) / 1) ≤ 1 :=
    Real.sqrt_le_one.mpr (by norm_num)
  simpa using max_eq_left hsq

/-- At `N = 0` and `N = -1`, `VSTAT(N)` and Bernoulli `VSTAT(N)` admit an arbitrarily wrong answer
(`v = 2` when the true expectation is `0`), whereas `N = 1` rejects it. -/
example :
    vstatValid (PMF.pure false) 0 boolIndicatorQuery 2 ∧
    vstatValid (PMF.pure false) (-1) boolIndicatorQuery 2 ∧
    vstatBernoulliValid (PMF.pure false) 0 boolIndicatorQuery 2 ∧
    vstatBernoulliValid (PMF.pure false) (-1) boolIndicatorQuery 2 ∧
    ¬ vstatValid (PMF.pure false) 1 boolIndicatorQuery 2 ∧
    ¬ vstatBernoulliValid (PMF.pure false) 1 boolIndicatorQuery 2 := by
  have hexp : PMF.expect (PMF.pure false) boolIndicatorQuery = 0 := by
    simp [PMF.expect, boolIndicatorQuery]
  have hvar : PMF.variance (PMF.pure false) boolIndicatorQuery = 0 := by
    simp [PMF.variance, PMF.expect, boolIndicatorQuery]
  refine ⟨vstatValid_iff.mpr fun h => absurd h (lt_irrefl 0),
    vstatValid_iff.mpr fun h => absurd h (by norm_num), ?_, ?_, ?_, ?_⟩
  · rw [vstatBernoulliValid_iff, vstatTol_of_nonpos le_rfl]
    exact le_top
  · rw [vstatBernoulliValid_iff, vstatTol_of_nonpos (by norm_num)]
    exact le_top
  · intro hv
    have hle := (vstatValid_iff.mp hv) zero_lt_one
    rw [hexp, hvar] at hle
    norm_num at hle
  · intro hv
    have hle := (ofReal_le_vstatTol_iff.mp (vstatBernoulliValid_iff.mp hv)) zero_lt_one
    rw [hexp] at hle
    norm_num at hle

/-- No algorithm can distinguish even disjoint point masses `PMF.pure false` and `PMF.pure true`
under `VSTAT(N)` or Bernoulli `VSTAT(N)` for `N = 0` or `N = -1`. -/
example (A : VStatAlgorithm Bool) :
    ¬ DistinguishesVStat A (PMF.pure false) (fun _ : Unit => PMF.pure true) 0 ∧
    ¬ DistinguishesVStat A (PMF.pure false) (fun _ : Unit => PMF.pure true) (-1) ∧
    ¬ DistinguishesVStatBernoulli A (PMF.pure false) (fun _ : Unit => PMF.pure true) 0 ∧
    ¬ DistinguishesVStatBernoulli A (PMF.pure false) (fun _ : Unit => PMF.pure true) (-1) :=
  ⟨not_distinguishesVStat_of_nonpos A _ _ le_rfl,
   not_distinguishesVStat_of_nonpos A _ _ (by norm_num),
   not_distinguishesVStatBernoulli_of_nonpos A _ _ le_rfl,
   not_distinguishesVStatBernoulli_of_nonpos A _ _ (by norm_num)⟩

/-- Positive-budget contrast: at `N = 3`, a 1-query threshold algorithm distinguishes
`PMF.pure true` from `PMF.pure false` under both `VSTAT(3)` and Bernoulli `VSTAT(3)`. -/
example :
    ∃ A : VStatAlgorithm Bool,
      DistinguishesVStat A (PMF.pure false) (fun _ : Unit => PMF.pure true) 3 ∧
      DistinguishesVStatBernoulli A (PMF.pure false) (fun _ : Unit => PMF.pure true) 3 := by
  classical
  let A : Cslib.ProbOracleComp (VStatSpec Bool) Bool :=
    Cslib.OracleComp.query (Sum.inr boolIndicatorQuery) >>= fun v => pure (decide (1 / 2 < v))
  have hexpF : PMF.expect (PMF.pure false) boolIndicatorQuery = 0 := by
    simp [PMF.expect, boolIndicatorQuery]
  have hexpT : PMF.expect (PMF.pure true) boolIndicatorQuery = 1 := by
    simp [PMF.expect, boolIndicatorQuery]
  have hacc (ans : VStatQuery Bool → ℝ) :
      acceptProbVStat ans A = if 1 / 2 < ans boolIndicatorQuery then 1 else 0 := by
    dsimp only [A]
    rw [acceptProbVStat_query_bind, acceptProbVStat_eq, Cslib.OracleComp.evalWith_pure]
    by_cases h : 1 / 2 < ans boolIndicatorQuery
    · rw [ite_eq_left h, decide_eq_true h]
      simp
    · rw [ite_eq_right h, decide_eq_false h]
      simp
  have hbern :
      DistinguishesVStatBernoulli A (PMF.pure false) (fun _ : Unit => PMF.pure true) 3 := by
    rw [distinguishesVStatBernoulli_iff]
    refine ⟨fun ans hans => ?_, fun _ ans hans => ?_⟩
    · have hle := (ofReal_le_vstatTol_iff.mp (vstatBernoulliValid_iff.mp (hans boolIndicatorQuery)))
        (by norm_num)
      rw [hexpF] at hle
      norm_num at hle
      rw [hacc, ite_eq_right (by linarith [(abs_le.mp hle).2])]
      norm_num
    · have hle := (ofReal_le_vstatTol_iff.mp (vstatBernoulliValid_iff.mp (hans boolIndicatorQuery)))
        (by norm_num)
      rw [hexpT] at hle
      norm_num at hle
      rw [hacc, ite_eq_left (by linarith [(abs_le.mp hle).1])]
      norm_num
  refine ⟨A, distinguishesVStat_iff.mpr ?_, hbern⟩
  exact ⟨fun ans hans => (distinguishesVStatBernoulli_iff.mp hbern).1 ans
      fun f => (hans f).toBernoulli,
    fun i ans hans => (distinguishesVStatBernoulli_iff.mp hbern).2 i ans
      fun f => (hans f).toBernoulli⟩

/-- At `t = 0` and `t = -1`, `MVSTAT(t, 2)` accepts an arbitrarily wrong response vector and
admits the constant-zero oracle for both `PMF.pure false` and `PMF.pure true`, so no randomized
`MVStatAlgorithm` can distinguish them, whereas `t = 1` rejects the wrong vector. -/
example :
    let h : Bool → Fin 2 := fun b => if b then 1 else 0
    MVStatValid 0 2 (PMF.pure false) h {univ} (fun _ => 5) ∧
    MVStatValid (-1) 2 (PMF.pure false) h {univ} (fun _ => 5) ∧
    ¬ MVStatValid 1 2 (PMF.pure false) h {univ} (fun _ => 5) := by
  intro h
  refine ⟨fun Z _ => (vstatTol_of_nonpos (t := 0) le_rfl).symm ▸ le_top,
    fun Z _ => (vstatTol_of_nonpos (t := -1) (by norm_num)).symm ▸ le_top, fun hv => ?_⟩
  have hle := (ofReal_le_vstatTol_iff.mp (hv univ (mem_singleton_self _))) zero_lt_one
  have hprob : mvstatProb 2 (PMF.pure false) h univ = 1 := by
    simp [mvstatProb]
  rw [hprob] at hle
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  norm_num at hle

/-- No randomized adaptive `MVStatAlgorithm` can distinguish `PMF.pure false` from `PMF.pure true`
against `MVSTAT(t, 2)` for `t ≤ 0` (including `t = 0` and `t = -1`). -/
example (A : MVStatAlgorithm Bool 2) {t : ℝ} (ht : t ≤ 0)
    (href : ∀ O, IsValidMVStatOracle t 2 (PMF.pure false) O → acceptProbMVStat O A ≤ 1 / 3)
    (hplanted : ∀ O, IsValidMVStatOracle t 2 (PMF.pure true) O →
      (2 / 3 : ℝ) ≤ acceptProbMVStat O A) :
    False := by
  let O0 : (Bool → Fin 2) → Finset (Finset (Fin 2)) → (Fin 2 → ℝ) := fun _ _ _ => 0
  have hvalid (D : PMF Bool) : IsValidMVStatOracle t 2 D O0 := fun _ _ _ _ => by
    rw [vstatTol_of_nonpos ht]
    exact le_top
  linarith [href O0 (hvalid (PMF.pure false)), hplanted O0 (hvalid (PMF.pure true))]

/-- Query for the reply-dependent `MVSTAT(4, 2)` witness. -/
private def boolBitQuery : MVStatQuery Bool 2 :=
  ⟨fun b => if b then 1 else 0, {{1}}⟩

/-- Adaptive `1`-query `ProbOracleComp` algorithm that draws a uniform sample over
`Fin (⌊1 / v 1⌋₊ + 4)` whose range depends on the oracle reply `v 1`. -/
private noncomputable def replyDependentMVStatAlg : MVStatAlgorithm Bool 2 :=
  Cslib.OracleComp.query (Sum.inr boolBitQuery) >>= fun v =>
    if 2 / 3 < v 1 then pure true
    else if v 1 ≤ 0 then pure false
    else Cslib.OracleComp.query (Sum.inl (Nat.floor (1 / v 1) + 3)) >>= fun r =>
      pure (decide ((0 : Fin _) = r))

/-- Evaluation of the reply-dependent uniform draw branch in `replyDependentMVStatAlg`. -/
private theorem acceptProbMVStat_replyBranch
    (O : (Bool → Fin 2) → Finset (Finset (Fin 2)) → (Fin 2 → ℝ)) (k : ℕ) :
    acceptProbMVStat O
        (Cslib.OracleComp.query (Sum.inl (k + 3)) >>= fun r => pure (decide ((0 : Fin _) = r))) =
      1 / ((k : ℝ) + 4) := by
  rw [acceptProbMVStat_eq]
  simp only [Cslib.OracleComp.evalWith_bind, Cslib.OracleComp.evalWith_query,
    Cslib.OracleComp.evalWith_pure, Cslib.ProbComp.unifOracle,
    uniformOfFintype_bind_decide_eq_apply_true, Fintype.card_fin,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
  push_cast
  ring

/-- `replyDependentMVStatAlg` makes at most `1` oracle query and distinguishes `PMF.pure false`
from `PMF.pure true` against every valid `MVSTAT(4, 2)` oracle. -/
example :
    replyDependentMVStatAlg.IsQueryBounded 1 ∧
    (∀ O, IsValidMVStatOracle 4 2 (PMF.pure false) O →
      acceptProbMVStat O replyDependentMVStatAlg ≤ 1 / 3) ∧
    (∀ O, IsValidMVStatOracle 4 2 (PMF.pure true) O →
      (2 / 3 : ℝ) ≤ acceptProbMVStat O replyDependentMVStatAlg) := by
  refine ⟨?_, fun O hO => ?_, fun O hO => ?_⟩
  · dsimp only [replyDependentMVStatAlg]
    refine .liftBind (Sum.inr boolBitQuery) _ 0 fun v => ?_
    split_ifs
    · exact .pure true 0
    · exact .pure false 0
    · exact .liftBind (Sum.inl _) _ 0 fun r => .pure _ 0
  · have hle := (ofReal_le_vstatTol_iff.mp
      (hO boolBitQuery.func boolBitQuery.subsets {1} (mem_singleton_self _))) (by norm_num)
    have hprobF : mvstatProb 2 (PMF.pure false) boolBitQuery.func {1} = 0 := by
      simp [mvstatProb, boolBitQuery]
    rw [hprobF, sum_singleton] at hle
    norm_num at hle
    dsimp only [replyDependentMVStatAlg]
    rw [acceptProbMVStat_query_bind, ite_eq_right (by linarith [(abs_le.mp hle).2])]
    split_ifs
    · rw [acceptProbMVStat_pure]
      norm_num
    · rw [acceptProbMVStat_replyBranch]
      exact one_div_le_one_div_of_le (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) ⌊1 / O boolBitQuery.func boolBitQuery.subsets 1⌋₊])
  · have hle := (ofReal_le_vstatTol_iff.mp
      (hO boolBitQuery.func boolBitQuery.subsets {1} (mem_singleton_self _))) (by norm_num)
    have hprobT : mvstatProb 2 (PMF.pure true) boolBitQuery.func {1} = 1 := by
      simp [mvstatProb, boolBitQuery]
    rw [hprobT, sum_singleton] at hle
    norm_num at hle
    dsimp only [replyDependentMVStatAlg]
    rw [acceptProbMVStat_query_bind, ite_eq_left (by linarith [(abs_le.mp hle).1]),
      acceptProbMVStat_pure]
    norm_num

/-- Across valid `MVSTAT(4, 2)` oracles for `PMF.pure false`, `replyDependentMVStatAlg` realizes
infinitely many distinct rational acceptance probabilities `1 / (m + 4)` (`m ≥ 4`), whereas any
fixed finitely supported `PMF` mixture of deterministic decision trees takes only finitely many
values across all oracles (conversely, finite `PMF` mixtures permit arbitrary real weights while
`ProbOracleComp` yields rational acceptance for each fixed oracle). -/
example (m : ℕ) (hm : 4 ≤ m) :
    ∃ O, IsValidMVStatOracle 4 2 (PMF.pure false) O ∧
      acceptProbMVStat O replyDependentMVStatAlg = 1 / ((m : ℝ) + 4) := by
  classical
  let Om : (Bool → Fin 2) → Finset (Finset (Fin 2)) → (Fin 2 → ℝ) := fun h _ =>
    if h = boolBitQuery.func then fun ℓ => if ℓ = 1 then 1 / (m : ℝ) else 1 - 1 / (m : ℝ)
    else fun ℓ => mvstatProb 2 (PMF.pure false) h {ℓ}
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hminv : (m : ℝ)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hm)
  refine ⟨Om, fun h 𝒮 => ?_, ?_⟩
  · dsimp only [Om]
    split_ifs with hh
    · subst hh
      intro Z _
      rw [ofReal_le_vstatTol_iff]
      refine fun _ => le_trans ?_ (le_max_left _ _)
      have hprobZ : mvstatProb 2 (PMF.pure false) boolBitQuery.func Z =
          if (0 : Fin 2) ∈ Z then 1 else 0 := by
        simp [mvstatProb, boolBitQuery]
      rw [hprobZ, ← univ_inter Z, ← Finset.sum_ite_mem univ Z, Fin.sum_univ_two]
      by_cases h0 : (0 : Fin 2) ∈ Z <;> by_cases h1 : (1 : Fin 2) ∈ Z <;>
        simp [h0, h1] <;> linarith
    · exact mvstatValid_self 4 2 (PMF.pure false) h 𝒮
  · dsimp only [replyDependentMVStatAlg]
    have hOm : Om boolBitQuery.func boolBitQuery.subsets 1 = 1 / (m : ℝ) := by simp [Om]
    rw [acceptProbMVStat_query_bind,
      ite_eq_right (by rw [hOm, one_div]; linarith),
      ite_eq_right (by rw [hOm]; exact not_le.mpr (one_div_pos.mpr hmpos)),
      acceptProbMVStat_replyBranch, hOm, one_div_one_div, Nat.floor_natCast]

/-! ### Quantitative joint witness exercising `mvstat_query_lower_bound_of_statDim` -/

/-- The complement of `{a}` in `Fin n` is nonempty whenever `2 ≤ n`. -/
private lemma erase_univ_fin_nonempty {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    (univ.erase a : Finset (Fin n)).Nonempty := by
  rw [← card_pos, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
  omega

/-- Uniform distribution on `Fin n \ {a}` for `2 ≤ n`. -/
private noncomputable def complementUnif {n : ℕ} (hn : 2 ≤ n) (a : Fin n) : PMF (Fin n) :=
  PMF.uniformOfFinset (univ.erase a) (erase_univ_fin_nonempty hn a)

private lemma complementUnif_apply_toReal {n : ℕ} (hn : 2 ≤ n) (a x : Fin n) :
    (complementUnif hn a x).toReal = if x = a then 0 else ((n : ℝ) - 1)⁻¹ := by
  rw [complementUnif, uniformOfFinset_apply_toReal]
  by_cases hx : x = a <;>
    simp [hx, card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ n)]

private lemma complementUnif_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (complementUnif hn) := by
  intro a b hab
  by_contra hne
  have h0 : (complementUnif hn a a).toReal = 0 := by
    rw [complementUnif_apply_toReal]
    simp
  have h1 : (complementUnif hn b a).toReal = ((n : ℝ) - 1)⁻¹ := by
    rw [complementUnif_apply_toReal]
    simp [hne]
  rw [hab] at h0
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < ((n : ℝ) - 1)⁻¹ := inv_pos.mpr (by linarith)
  linarith

/-- Exact expectation shift of `complementUnif hn a` from the uniform reference on `Fin n`. -/
private lemma expect_complementUnif_sub {n : ℕ} [NeZero n] (hn : 2 ≤ n) (a : Fin n)
    (h : Fin n → ℝ) :
    PMF.expect (complementUnif hn a) h - PMF.expect (PMF.uniformOfFintype (Fin n)) h =
      (PMF.expect (PMF.uniformOfFintype (Fin n)) h - h a) / ((n : ℝ) - 1) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hexpD : PMF.expect (PMF.uniformOfFintype (Fin n)) h = (∑ x : Fin n, h x) / (n : ℝ) := by
    rw [PMF.expect_uniformOfFintype, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hexpA : PMF.expect (complementUnif hn a) h =
      ((∑ x : Fin n, h x) - h a) / ((n : ℝ) - 1) := by
    simp only [PMF.expect, complementUnif_apply_toReal]
    rw [← sum_erase_add _ _ (mem_univ a)]
    simp only [↓reduceIte, zero_mul, add_zero]
    have hcongr : ∑ x ∈ univ.erase a, (if x = a then (0 : ℝ) else ((n : ℝ) - 1)⁻¹) * h x =
        (∑ x ∈ univ.erase a, h x) / ((n : ℝ) - 1) := by
      rw [sum_div]
      refine sum_congr rfl fun x hx => ?_
      rw [ite_eq_right (ne_of_mem_erase hx), inv_mul_eq_div]
    rw [hcongr, sum_erase_eq_sub (mem_univ a)]
  rw [hexpA, hexpD]
  field_simp [hn1, hn0]
  ring

/-- Algebraic discrimination-norm upper bound for any nonempty subfamily `S` of complement-uniform
distributions on `Fin n`: `discNorm S D ≤ √(n / |S|) / (n - 1)`. -/
private lemma discNorm_complementUnif_le {n : ℕ} [NeZero n] [DecidableEq (PMF (Fin n))]
    (hn : 2 ≤ n) {S : Finset (PMF (Fin n))} (hSsub : S ⊆ univ.image (complementUnif hn))
    (hSne : S.Nonempty) :
    discNorm S (PMF.uniformOfFintype (Fin n)) ≤
      ENNReal.ofReal (Real.sqrt ((n : ℝ) / (S.card : ℝ)) / ((n : ℝ) - 1)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  rw [discNorm_le_ofReal_iff (by positivity)]
  intro h hh
  let D := PMF.uniformOfFintype (Fin n)
  set μ := PMF.expect D h
  have hvar_sum : ∑ x : Fin n, (μ - h x) ^ 2 ≤ (n : ℝ) := by
    rw [← div_le_one hnpos]
    have hvar_eq : (∑ x : Fin n, (μ - h x) ^ 2) / (n : ℝ) = PMF.variance D h := by
      simp_rw [μ, D, PMF.variance_uniformOfFintype, PMF.expect_uniformOfFintype,
        Fintype.expect_eq_sum_div_card, Fintype.card_fin]
      congr 1
      exact sum_congr rfl fun x _ => sub_sq_comm _ _
    exact hvar_eq.trans_le <|
      (PMF.variance_le_expect_sq D h).trans_eq ((PMF.l2Norm_eq_one_iff D h).mp hh)
  let A : Finset (Fin n) := univ.filter fun a => complementUnif hn a ∈ S
  have hSA : A.image (complementUnif hn) = S := by
    ext P
    simp only [mem_image, A, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨a, ha, hEq⟩ => hEq ▸ ha, fun hP => by
      obtain ⟨a, _, rfl⟩ := mem_image.mp (hSsub hP)
      exact ⟨a, hP, rfl⟩⟩
  have hAcard : A.card = S.card := by
    rw [← hSA, card_image_of_injective A (complementUnif_injective hn)]
  have hsum_eq : ∑ P ∈ S, |PMF.expect P h - μ| =
      (∑ a ∈ A, |μ - h a|) / ((n : ℝ) - 1) := by
    rw [← hSA, sum_image (fun a _ b _ hab => complementUnif_injective hn hab), sum_div]
    refine sum_congr rfl fun a _ => ?_
    rw [expect_complementUnif_sub hn a h, abs_div, abs_of_pos hn1pos]
  have hcs_sq : (∑ a ∈ A, |μ - h a|) ^ 2 ≤ (S.card : ℝ) * (n : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun a => |μ - h a|)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs, hAcard] at hcs
    exact hcs.trans <| mul_le_mul_of_nonneg_left
      ((sum_le_univ_sum_of_nonneg fun x => sq_nonneg (μ - h x)).trans hvar_sum)
      (Nat.cast_nonneg _)
  have hsum_le : ∑ a ∈ A, |μ - h a| ≤ Real.sqrt ((S.card : ℝ) * (n : ℝ)) :=
    (Real.sqrt_sq (sum_nonneg fun _ _ => abs_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hcs_sq)
  have hsqrt_eq : Real.sqrt ((S.card : ℝ) * (n : ℝ)) / (S.card : ℝ) =
      Real.sqrt ((n : ℝ) / (S.card : ℝ)) := by
    conv_lhs => arg 2; rw [← Real.sqrt_sq hSpos.le]
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [hSpos.ne']
  rw [avgAbsDiff, hsum_eq, div_right_comm, ← hsqrt_eq]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsum_le hSpos.le) hn1pos.le

/-- Singleton indicator query on `Fin n` testing `x = a`. -/
private def finSingletonQuery {n : ℕ} (a : Fin n) : MVStatQuery (Fin n) 2 :=
  ⟨fun x => if x = a then 1 else 0, {{1}}⟩

private lemma mvstatProb_finSingleton_unif {n : ℕ} [NeZero n] (a : Fin n) :
    mvstatProb 2 (PMF.uniformOfFintype (Fin n)) (finSingletonQuery a).func {1} = (n : ℝ)⁻¹ := by
  simp only [mvstatProb, finSingletonQuery, mem_singleton]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  simp

private lemma mvstatProb_finSingleton_complement {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    mvstatProb 2 (complementUnif hn a) (finSingletonQuery a).func {1} = 0 := by
  simp only [mvstatProb, finSingletonQuery, mem_singleton]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  simp [complementUnif_apply_toReal]

/-- Deterministic `k`-query `MVSTAT` scanner checking singleton queries `0, ..., k - 1` against
threshold `θ`. -/
private noncomputable def scanSingletonsAlg {n : ℕ} (θ : ℝ) :
    (k : ℕ) → k ≤ n → MVStatAlgorithm (Fin n) 2
  | 0, _ => pure false
  | k + 1, hk =>
    Cslib.OracleComp.query (Sum.inr (finSingletonQuery ⟨k, hk⟩)) >>= fun v =>
      if v 1 ≤ θ then pure true else scanSingletonsAlg θ k (Nat.le_of_succ_le hk)

private lemma scanSingletonsAlg_isQueryBounded {n : ℕ} (θ : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n), (scanSingletonsAlg θ k hk).IsQueryBounded k
  | 0, _ => .pure false 0
  | k + 1, hk =>
    .liftBind (Sum.inr (finSingletonQuery ⟨k, hk⟩)) _ k fun v => by
      split_ifs
      · exact .pure true k
      · exact scanSingletonsAlg_isQueryBounded θ k (Nat.le_of_succ_le hk)

private lemma acceptProbMVStat_scanSingletonsAlg_eq_zero {n : ℕ} (θ : ℝ)
    (O : (Fin n → Fin 2) → Finset (Finset (Fin 2)) → (Fin 2 → ℝ)) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (∀ a : Fin n, a.val < k →
        θ < O (finSingletonQuery a).func (finSingletonQuery a).subsets 1) →
      acceptProbMVStat O (scanSingletonsAlg θ k hk) = 0
  | 0, _, _ => acceptProbMVStat_pure O false
  | k + 1, hk, hall => by
    dsimp only [scanSingletonsAlg]
    rw [acceptProbMVStat_query_bind,
      ite_eq_right (not_le.mpr (hall ⟨k, hk⟩ (Nat.lt_succ_self k)))]
    exact acceptProbMVStat_scanSingletonsAlg_eq_zero θ O k (Nat.le_of_succ_le hk)
      fun a ha => hall a (Nat.lt_succ_of_lt ha)

private lemma acceptProbMVStat_scanSingletonsAlg_eq_one {n : ℕ} (θ : ℝ)
    (O : (Fin n → Fin 2) → Finset (Finset (Fin 2)) → (Fin 2 → ℝ)) :
    ∀ (k : ℕ) (hk : k ≤ n) (a : Fin n), a.val < k →
      O (finSingletonQuery a).func (finSingletonQuery a).subsets 1 ≤ θ →
      acceptProbMVStat O (scanSingletonsAlg θ k hk) = 1
  | 0, _, _, ha, _ => absurd ha (Nat.not_lt_zero _)
  | k + 1, hk, a, ha, hle => by
    dsimp only [scanSingletonsAlg]
    rw [acceptProbMVStat_query_bind]
    by_cases htop : O (finSingletonQuery ⟨k, hk⟩).func (finSingletonQuery ⟨k, hk⟩).subsets 1 ≤ θ
    · rw [ite_eq_left htop]
      exact acceptProbMVStat_pure O true
    · rw [ite_eq_right htop]
      have hne : a.val ≠ k := fun heq => htop (by
        have : a = ⟨k, hk⟩ := Fin.ext heq
        rwa [← this])
      exact acceptProbMVStat_scanSingletonsAlg_eq_one θ O k (Nat.le_of_succ_le hk) a
        (by omega) hle

open Classical in
/-- Joint quantitative witness exercising `mvstat_query_lower_bound_of_statDim` at `n = 4096`,
`d = 8`, `κ = 1 / 1024`, `L = 2`, and the theorem's sample budget
`t = 1 / (12 * κ ^ 2 * L)`: both `HasStatDimAtLeast` and the `MVSTAT(t, 2)` distinguishing premises
hold simultaneously for `scanSingletonsAlg (1 / 8192) 4096 le_rfl`, and applying the lower bound
recovers `(8 : ℝ) / (3 * (2 : ℝ)) ≤ (4096 : ℝ)`. -/
example :
    let hn : 2 ≤ 4096 := by omega
    let D : PMF (Fin 4096) := PMF.uniformOfFintype (Fin 4096)
    let 𝒟₀ : Finset (PMF (Fin 4096)) := univ.image (complementUnif hn)
    let t : ℝ := 1 / (12 * (1 / 1024 : ℝ) ^ 2 * (2 : ℝ))
    let A : MVStatAlgorithm (Fin 4096) 2 := scanSingletonsAlg (1 / 8192) 4096 le_rfl
    HasStatDimAtLeast (𝒟₀ : Set (PMF (Fin 4096))) D (1 / 1024) 8 ∧
    A.IsQueryBounded 4096 ∧
    (∀ O, IsValidMVStatOracle t 2 D O → acceptProbMVStat O A ≤ 1 / 3) ∧
    (∀ D' ∈ (𝒟₀ : Set (PMF (Fin 4096))), ∀ O, IsValidMVStatOracle t 2 D' O →
      (2 / 3 : ℝ) ≤ acceptProbMVStat O A) ∧
    ((8 : ℝ) / (3 * (2 : ℝ)) ≤ (4096 : ℝ)) := by
  intro hn D 𝒟₀ t A
  have hcard : 𝒟₀.card = 4096 := by
    change (univ.image (complementUnif hn)).card = 4096
    rw [card_image_of_injective _ (complementUnif_injective hn), card_univ, Fintype.card_fin]
  have hsd : HasStatDimAtLeast (𝒟₀ : Set (PMF (Fin 4096))) D (1 / 1024) 8 := by
    refine ⟨by norm_num, by omega, 𝒟₀, Set.Subset.rfl, card_pos.mp (by omega), ?_⟩
    intro S hSsub hSne hSsize
    refine (discNorm_complementUnif_le hn hSsub hSne).trans (ENNReal.ofReal_le_ofReal ?_)
    have hS512 : (512 : ℝ) ≤ (S.card : ℝ) := by
      rw [hcard] at hSsize
      norm_num at hSsize
      exact_mod_cast hSsize
    have hratio : (4096 : ℝ) / (S.card : ℝ) ≤ 8 :=
      (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hsqrt : Real.sqrt ((4096 : ℝ) / (S.card : ℝ)) ≤ 3 :=
      (Real.sqrt_le_sqrt (hratio.trans (by norm_num : (8 : ℝ) ≤ 3 ^ 2))).trans_eq
        (Real.sqrt_sq (by norm_num))
    calc Real.sqrt ((4096 : ℝ) / (S.card : ℝ)) / ((4096 : ℝ) - 1)
        ≤ 3 / ((4096 : ℝ) - 1) := div_le_div_of_nonneg_right hsqrt (by norm_num)
      _ ≤ 1 / 1024 := by norm_num
  have hq : A.IsQueryBounded 4096 := scanSingletonsAlg_isQueryBounded (1 / 8192) 4096 le_rfl
  have htpos : 0 < t := by dsimp only [t]; norm_num
  have href : ∀ O, IsValidMVStatOracle t 2 D O → acceptProbMVStat O A ≤ 1 / 3 := by
    intro O hO
    have hgt : ∀ a : Fin 4096, a.val < 4096 →
        (1 / 8192 : ℝ) < O (finSingletonQuery a).func (finSingletonQuery a).subsets 1 := by
      intro a _
      have hle := (ofReal_le_vstatTol_iff.mp
        (hO (finSingletonQuery a).func (finSingletonQuery a).subsets {1}
          (mem_singleton_self _))) htpos
      rw [mvstatProb_finSingleton_unif a, sum_singleton] at hle
      have htol : max (1 / t)
          (Real.sqrt ((4096 : ℝ)⁻¹ * (1 - (4096 : ℝ)⁻¹) / t)) < 1 / 8192 := by
        refine max_lt (by dsimp only [t]; norm_num) ?_
        calc Real.sqrt ((4096 : ℝ)⁻¹ * (1 - (4096 : ℝ)⁻¹) / t)
            < Real.sqrt ((1 / 8192 : ℝ) ^ 2) :=
              Real.sqrt_lt_sqrt (by positivity) (by dsimp only [t]; norm_num)
          _ = 1 / 8192 := Real.sqrt_sq (by norm_num)
      linarith [(abs_le.mp hle).1]
    rw [acceptProbMVStat_scanSingletonsAlg_eq_zero (1 / 8192) O 4096 le_rfl hgt]
    norm_num
  have hplanted : ∀ D' ∈ (𝒟₀ : Set (PMF (Fin 4096))), ∀ O, IsValidMVStatOracle t 2 D' O →
      (2 / 3 : ℝ) ≤ acceptProbMVStat O A := by
    intro D' hD' O hO
    obtain ⟨a, _, rfl⟩ := mem_image.mp (Finset.mem_coe.mp hD')
    have hle := (ofReal_le_vstatTol_iff.mp
      (hO (finSingletonQuery a).func (finSingletonQuery a).subsets {1}
        (mem_singleton_self _))) htpos
    rw [mvstatProb_finSingleton_complement hn a, sum_singleton] at hle
    have hval : O (finSingletonQuery a).func (finSingletonQuery a).subsets 1 ≤ 1 / 8192 := by
      have h0 : max (1 / t) (Real.sqrt (0 * (1 - 0) / t)) ≤ 1 / 8192 := by
        dsimp only [t]
        norm_num
      linarith [(abs_le.mp hle).2]
    rw [acceptProbMVStat_scanSingletonsAlg_eq_one (1 / 8192) O 4096 le_rfl a a.isLt hval]
    norm_num
  exact ⟨hsd, hq, href, hplanted,
    mvstat_query_lower_bound_of_statDim (L := 2) (by norm_num) (by omega) hsd hq href hplanted⟩

end CslibFrontierTests.StatisticalQueryDistributional
