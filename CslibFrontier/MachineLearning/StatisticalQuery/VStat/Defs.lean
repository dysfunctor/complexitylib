/-
Copyright (c) 2026 Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate
public import CslibFrontier.MachineLearning.StatisticalQuery.OracleEval
public import CslibFrontier.MachineLearning.StatisticalQuery.VStatValid
public import CslibFrontier.Probability.PMF.Variance

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity

/-!
# `VSTAT` Oracle Definitions and Average-Correlation Statistical Dimension

Defines `[0, 1]`-valued statistical queries (`VStatQuery`), the true-variance and Bernoulli-variance
`VSTAT(N)` validity predicates (`vstatValid`, `vstatBernoulliValid`), $L^2(D_0)$ average
correlations (`signedAvgCorr`, `absAvgCorr`, built on `PMF.relDensity` and `PMF.inner`), the capped
statistical dimension with average correlation (`signedSda`, `sda`), and the randomized
distinguishing predicates (`acceptProbVStat`, `DistinguishesVStat`, `DistinguishesVStatBernoulli`).

## Main definitions

* `Cslib.MachineLearning.StatisticalQuery.VStatQuery`, `VStatSpec`, `VStatAlgorithm`: `[0, 1]`
  queries and randomized adaptive `VSTAT` programs on `ProbOracleComp`.
* `Cslib.MachineLearning.StatisticalQuery.vstatValid`, `vstatBernoulliValid`: true-variance and
  Bernoulli-variance `VSTAT(N)` validity predicates (with unfolding lemmas `vstatValid_iff`,
  `vstatBernoulliValid_iff`).
* `Cslib.MachineLearning.StatisticalQuery.signedAvgCorr`, `absAvgCorr`:
  signed and absolute-value $L^2(D_0)$ average pairwise correlations valued in `ℝ≥0∞`.
* `Cslib.MachineLearning.StatisticalQuery.HasSignedSDA`, `signedSda`, `HasSDA`, `sda`: finite
  indexed-family statistical dimension with average correlation, capped at `|ι|`.
* `Cslib.MachineLearning.StatisticalQuery.acceptProbVStat`, `DistinguishesVStat`,
  `DistinguishesVStatBernoulli`: acceptance probability and `2 / 3` distinguishing predicates (with
  unfolding lemmas `acceptProbVStat_eq`, `distinguishesVStat_iff`,
  `distinguishesVStatBernoulli_iff`).

## Main results

* `Cslib.MachineLearning.StatisticalQuery.vstatValid.toBernoulli`, `.vstatValid_of_le`,
  `.vstatBernoulliValid_of_le`: comparison and sample-budget monotonicity of `VSTAT(N)` validity
  across all `N : ℝ` (including `N ≤ 0`, where tolerance is infinite).
* `Cslib.MachineLearning.StatisticalQuery.not_distinguishesVStat_of_nonpos`,
  `.not_distinguishesVStatBernoulli_of_nonpos`: no algorithm can distinguish a nonempty family
  under `VSTAT(N)` for `N ≤ 0`.
-/

public section

namespace Cslib.MachineLearning.StatisticalQuery

open Finset Cslib Cslib.Probability
open scoped BigOperators ENNReal

/-- A `[0, 1]`-valued statistical query on a domain `X`. -/
@[ext]
structure VStatQuery (X : Type) where
  /-- The underlying query function `X → ℝ`. -/
  toFun : X → ℝ
  /-- Query values lie in `[0, 1]`. -/
  mem_Icc' : ∀ x, 0 ≤ toFun x ∧ toFun x ≤ 1

/-- Coercion from a `VStatQuery` to its underlying function. -/
instance (X : Type) : CoeFun (VStatQuery X) (fun _ => X → ℝ) := ⟨VStatQuery.toFun⟩

/-- Every value of a `VStatQuery` is nonnegative. -/
theorem VStatQuery.nonneg {X : Type} (f : VStatQuery X) (x : X) : 0 ≤ f x :=
  (f.mem_Icc' x).1

/-- Every value of a `VStatQuery` is at most `1`. -/
theorem VStatQuery.le_one {X : Type} (f : VStatQuery X) (x : X) : f x ≤ 1 :=
  (f.mem_Icc' x).2

/-- Oracle specification for `VSTAT`: each `[0, 1]`-valued query receives a real answer. -/
abbrev VStatSpec (X : Type) : OracleSpec (VStatQuery X) := fun _ => ℝ

/-- A randomized statistical query decision algorithm making calls to `VSTAT`. -/
abbrev VStatAlgorithm (X : Type) := ProbOracleComp (VStatSpec X) Bool

section FiniteDomain

variable {X : Type} [Fintype X]

/-- Expectation of a `[0, 1]`-valued query lies in `[0, 1]`. -/
theorem pmfExpect_mem_Icc (D : PMF X) (f : VStatQuery X) :
    0 ≤ PMF.expect D f ∧ PMF.expect D f ≤ 1 :=
  ⟨PMF.sum_toReal_mul_nonneg D fun x _ => f.nonneg x,
    PMF.sum_toReal_mul_le_of_support D fun x _ => f.le_one x⟩

/-- Variance of a `[0, 1]`-valued function is at most `μ (1 - μ)`. -/
theorem variance_le_mul_one_sub (D : PMF X) (f : VStatQuery X) :
    PMF.variance D f ≤ PMF.expect D f * (1 - PMF.expect D f) :=
  PMF.variance_le_mul_one_sub D (fun x _ => f.nonneg x) (fun x _ => f.le_one x)

/-- Validity of an answer `v` from the variance-based oracle `VSTAT(N)` on distribution `D`
and query `f`. For `N > 0`, requires
$|v - \mathbb{E}_D[f]| \le \max\{1 / N, \sqrt{\mathrm{Var}_D[f] / N}\}$; for nonpositive sample
budgets `N ≤ 0`, the tolerance is infinite so every answer is valid. -/
def vstatValid (D : PMF X) (N : ℝ) (f : VStatQuery X) (v : ℝ) : Prop :=
  0 < N → |v - PMF.expect D f| ≤ max (1 / N) (Real.sqrt (PMF.variance D f / N))

/-- Unfolding `vstatValid`. -/
theorem vstatValid_iff {D : PMF X} {N : ℝ} {f : VStatQuery X} {v : ℝ} :
    vstatValid D N f v ↔
      (0 < N → |v - PMF.expect D f| ≤ max (1 / N) (Real.sqrt (PMF.variance D f / N))) :=
  Iff.rfl

/-- Validity of an answer `v` from the standard Bernoulli-variance `VSTAT(N)` oracle using
$\mu(1 - \mu)$ in place of $\mathrm{Var}_D[f]$, built from `PMF.expect` and the shared `vstatTol`
in `VStatValid.lean`. For `N ≤ 0`, `vstatTol` is `⊤` so every answer is valid. -/
def vstatBernoulliValid (D : PMF X) (N : ℝ) (f : VStatQuery X) (v : ℝ) : Prop :=
  ENNReal.ofReal |v - PMF.expect D f| ≤ vstatTol (PMF.expect D f) N

/-- Unfolding `vstatBernoulliValid`. -/
theorem vstatBernoulliValid_iff {D : PMF X} {N : ℝ} {f : VStatQuery X} {v : ℝ} :
    vstatBernoulliValid D N f v ↔
      ENNReal.ofReal |v - PMF.expect D f| ≤ vstatTol (PMF.expect D f) N :=
  Iff.rfl

/-- Every valid answer for the variance-based `VSTAT(N)` oracle is valid for the
Bernoulli-variance `VSTAT(N)` oracle. -/
theorem vstatValid.toBernoulli {D : PMF X} {N : ℝ} {f : VStatQuery X} {v : ℝ}
    (hv : vstatValid D N f v) : vstatBernoulliValid D N f v := by
  rw [vstatBernoulliValid_iff, ofReal_le_vstatTol_iff]
  intro hN
  refine (hv hN).trans (max_le_max_left _ ?_)
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (variance_le_mul_one_sub D f) hN.le)

/-- The true expectation `PMF.expect D f` is always a valid `VSTAT(N)` answer. -/
theorem vstatValid_pmfExpect (D : PMF X) (N : ℝ) (f : VStatQuery X) :
    vstatValid D N f (PMF.expect D f) := by
  rw [vstatValid_iff]
  intro hN
  rw [sub_self, abs_zero]
  exact le_trans (by positivity) (le_max_left _ _)

/-- Smaller sample budgets `N₁ ≤ N₂` are looser: every `VSTAT(N₂)`-valid answer is also
`VSTAT(N₁)`-valid (including `N₁ ≤ 0`, where every answer is valid). -/
theorem vstatValid_of_le {D : PMF X} {N₁ N₂ : ℝ} (hle : N₁ ≤ N₂) {f : VStatQuery X} {v : ℝ}
    (hv : vstatValid D N₂ f v) : vstatValid D N₁ f v := fun hN₁ =>
  (hv (lt_of_lt_of_le hN₁ hle)).trans
    (max_one_div_sqrt_div_anti (PMF.variance_nonneg D f) hN₁ hle)

/-- Smaller sample budgets `N₁ ≤ N₂` are looser for Bernoulli `VSTAT` (including `N₁ ≤ 0`). -/
theorem vstatBernoulliValid_of_le {D : PMF X} {N₁ N₂ : ℝ} (hle : N₁ ≤ N₂) {f : VStatQuery X}
    {v : ℝ} (hv : vstatBernoulliValid D N₂ f v) : vstatBernoulliValid D N₁ f v :=
  hv.trans (vstatTol_anti (pmfExpect_mem_Icc D f).1 (pmfExpect_mem_Icc D f).2 hle)

/-! ### Signed and absolute-value average pairwise correlation -/

omit [Fintype X] in
open Classical in
/-- Shared support-gated `ℝ≥0∞` average-correlation wrapper: returns `⊤` whenever any member of
`A` puts positive mass outside `D₀.support`. -/
private noncomputable def avgCorrENNReal {ι : Type*} (D₀ : PMF X) (F : ι → PMF X)
    (pair : ι → ι → ℝ) (A : Finset ι) : ℝ≥0∞ :=
  if ∀ i ∈ A, (F i).support ⊆ D₀.support then
    ENNReal.ofReal ((∑ i ∈ A, ∑ j ∈ A, pair i j) / (A.card : ℝ) ^ 2)
  else ⊤

omit [Fintype X] in
private theorem avgCorrENNReal_eq_ofReal {ι : Type*} {D₀ : PMF X} {F : ι → PMF X}
    {pair : ι → ι → ℝ} {A : Finset ι} (hsupp : ∀ i ∈ A, (F i).support ⊆ D₀.support) :
    avgCorrENNReal D₀ F pair A =
      ENNReal.ofReal ((∑ i ∈ A, ∑ j ∈ A, pair i j) / (A.card : ℝ) ^ 2) := by
  rw [avgCorrENNReal, ite_eq_left hsupp]

omit [Fintype X] in
private theorem avgCorrENNReal_eq_top_iff {ι : Type*} {D₀ : PMF X} {F : ι → PMF X}
    {pair : ι → ι → ℝ} {A : Finset ι} :
    avgCorrENNReal D₀ F pair A = ⊤ ↔ ∃ i ∈ A, ¬ (F i).support ⊆ D₀.support := by
  unfold avgCorrENNReal
  split_ifs with h
  · exact ⟨fun htop => absurd htop ENNReal.ofReal_ne_top,
      fun ⟨i, hi, hnot⟩ => absurd (h i hi) hnot⟩
  · push Not at h
    simp [h]

/-- Signed average pairwise correlation of a subfamily `A` under reference distribution `D₀`,
valued in `ℝ≥0∞`: equals
$$\frac{1}{|A|^2} \sum_{i, j \in A} \langle \widehat{D}_i, \widehat{D}_j \rangle_{\mathcal{D}_0}
  = \left\| \frac{1}{|A|} \sum_{i \in A} \widehat{D}_i \right\|_{L^2(\mathcal{D}_0)}^2$$
when `(F i).support ⊆ D₀.support` for all `i ∈ A`, and `⊤` otherwise (matching `χ²` divergence
`echiSquare` of the uniform subfamily mixture against `D₀`). Unlike the published absolute-value
average correlation `absAvgCorr`, opposite deviations can cancel (for example, for uniform `D₀`
on two points and the two point masses as alternatives, `signedAvgCorr = 0` whereas
`absAvgCorr = 1`). -/
noncomputable def signedAvgCorr {ι : Type*} (D₀ : PMF X) (F : ι → PMF X) (A : Finset ι) :
    ℝ≥0∞ :=
  avgCorrENNReal D₀ F (fun i j => PMF.inner D₀ (PMF.relDensity D₀ (F i)) (PMF.relDensity D₀ (F j)))
    A

/-- Formula for `signedAvgCorr` when every distribution in `A` is supported inside `D₀.support`. -/
theorem signedAvgCorr_eq_ofReal {ι : Type*} {D₀ : PMF X} {F : ι → PMF X} {A : Finset ι}
    (hsupp : ∀ i ∈ A, (F i).support ⊆ D₀.support) :
    signedAvgCorr D₀ F A = ENNReal.ofReal
      ((∑ i ∈ A, ∑ j ∈ A, PMF.inner D₀ (PMF.relDensity D₀ (F i)) (PMF.relDensity D₀ (F j))) /
        (A.card : ℝ) ^ 2) :=
  avgCorrENNReal_eq_ofReal hsupp

/-- `signedAvgCorr D₀ F A = ⊤` iff some `i ∈ A` puts positive mass outside `D₀.support`. -/
theorem signedAvgCorr_eq_top_iff {ι : Type*} {D₀ : PMF X} {F : ι → PMF X} {A : Finset ι} :
    signedAvgCorr D₀ F A = ⊤ ↔ ∃ i ∈ A, ¬ (F i).support ⊆ D₀.support :=
  avgCorrENNReal_eq_top_iff

/-- Published absolute-value average pairwise correlation of a subfamily `A` under `D₀`
(Feldman–Grigorescu–Reyzin–Vempala–Xiao 2017, Definition 3.6), valued in `ℝ≥0∞`: equals
$$\frac{1}{|A|^2} \sum_{i, j \in A}
  \bigl|\langle \widehat{D}_i, \widehat{D}_j \rangle_{\mathcal{D}_0}\bigr|$$
when `(F i).support ⊆ D₀.support` for all `i ∈ A`, and `⊤` otherwise (since any off-support
member has infinite self-correlation `χ²(F i ‖ D₀) = ⊤`). -/
noncomputable def absAvgCorr {ι : Type*} (D₀ : PMF X) (F : ι → PMF X) (A : Finset ι) : ℝ≥0∞ :=
  avgCorrENNReal D₀ F
    (fun i j => |PMF.inner D₀ (PMF.relDensity D₀ (F i)) (PMF.relDensity D₀ (F j))|) A

/-- Formula for `absAvgCorr` when every distribution in `A` is supported inside `D₀.support`. -/
theorem absAvgCorr_eq_ofReal {ι : Type*} {D₀ : PMF X} {F : ι → PMF X} {A : Finset ι}
    (hsupp : ∀ i ∈ A, (F i).support ⊆ D₀.support) :
    absAvgCorr D₀ F A = ENNReal.ofReal
      ((∑ i ∈ A, ∑ j ∈ A, |PMF.inner D₀ (PMF.relDensity D₀ (F i)) (PMF.relDensity D₀ (F j))|) /
        (A.card : ℝ) ^ 2) :=
  avgCorrENNReal_eq_ofReal hsupp

/-- `absAvgCorr D₀ F A = ⊤` iff some `i ∈ A` puts positive mass outside `D₀.support`. -/
theorem absAvgCorr_eq_top_iff {ι : Type*} {D₀ : PMF X} {F : ι → PMF X} {A : Finset ι} :
    absAvgCorr D₀ F A = ⊤ ↔ ∃ i ∈ A, ¬ (F i).support ⊆ D₀.support :=
  avgCorrENNReal_eq_top_iff

/-- By the triangle inequality, the signed average correlation is at most the published
absolute-value average correlation on every subfamily `A`. -/
theorem signedAvgCorr_le_absAvgCorr {ι : Type*} (D₀ : PMF X) (F : ι → PMF X) (A : Finset ι) :
    signedAvgCorr D₀ F A ≤ absAvgCorr D₀ F A := by
  classical
  unfold signedAvgCorr absAvgCorr avgCorrENNReal
  split_ifs with h
  · exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_abs_self _) (sq_nonneg _))
  · exact le_rfl

/-! ### Statistical dimension with average correlation (`signedSda` and `sda`) -/

/-- Shared threshold predicate for an `ℝ≥0∞`-valued subfamily score `score : Finset ι → ℝ≥0∞`.
Requiring `0 ≤ γ` inside the universal quantifier keeps `d = 0` vacuously valid while ensuring
negative thresholds `γ < 0` fail for every positive `d` on nonempty families. -/
private def HasScoreSDA {ι : Type*} [Fintype ι] (score : Finset ι → ℝ≥0∞) (γ : ℝ) (d : ℕ) :
    Prop :=
  ∀ A : Finset ι, (Fintype.card ι : ℝ) ≤ (d : ℝ) * (A.card : ℝ) → A.Nonempty →
    0 ≤ γ ∧ score A ≤ ENNReal.ofReal γ

/-- Shared capped supremum for an `ℝ≥0∞`-valued subfamily score `score : Finset ι → ℝ≥0∞`. -/
private noncomputable def scoreSda {ι : Type*} [Fintype ι] (score : Finset ι → ℝ≥0∞) (γ : ℝ) :
    ℕ :=
  sSup {d : ℕ | d ≤ Fintype.card ι ∧ HasScoreSDA score γ d}

/-- `0` always satisfies `HasScoreSDA`, since a nonempty subfamily forces `|ι| > 0`. -/
private theorem hasScoreSDA_zero {ι : Type*} [Fintype ι] (score : Finset ι → ℝ≥0∞) (γ : ℝ) :
    HasScoreSDA score γ 0 := by
  intro A hA hAne
  have hcard0 : Fintype.card ι = 0 := by
    have : (Fintype.card ι : ℝ) ≤ 0 := by simpa using hA
    exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
  have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard0
  exact False.elim (IsEmpty.false hAne.choose)

private theorem le_scoreSda {ι : Type*} [Fintype ι] {score : Finset ι → ℝ≥0∞} {γ : ℝ} {d : ℕ}
    (hdm : d ≤ Fintype.card ι) (hd : HasScoreSDA score γ d) : d ≤ scoreSda score γ :=
  le_csSup ⟨Fintype.card ι, fun _ hk => hk.1⟩ ⟨hdm, hd⟩

private theorem scoreSda_le_card {ι : Type*} [Fintype ι] (score : Finset ι → ℝ≥0∞) (γ : ℝ) :
    scoreSda score γ ≤ Fintype.card ι :=
  csSup_le ⟨0, Nat.zero_le _, hasScoreSDA_zero score γ⟩ fun _ hk => hk.1

private theorem HasScoreSDA.mono {ι : Type*} [Fintype ι] {score : Finset ι → ℝ≥0∞} {γ : ℝ}
    {d d' : ℕ} (hd : HasScoreSDA score γ d) (hdd' : d' ≤ d) : HasScoreSDA score γ d' := by
  intro A hA hAne
  apply hd A _ hAne
  cast_nlinarith

private theorem hasScoreSDA_scoreSda {ι : Type*} [Fintype ι] (score : Finset ι → ℝ≥0∞) (γ : ℝ) :
    HasScoreSDA score γ (scoreSda score γ) :=
  (Nat.sSup_mem (s := {d : ℕ | d ≤ Fintype.card ι ∧ HasScoreSDA score γ d})
    ⟨0, Nat.zero_le _, hasScoreSDA_zero score γ⟩
    ⟨Fintype.card ι, fun _ hk => hk.1⟩).2

private theorem scoreSda_mono {ι : Type*} [Fintype ι] {score₁ score₂ : Finset ι → ℝ≥0∞}
    (h : ∀ A : Finset ι, score₁ A ≤ score₂ A) (γ : ℝ) :
    scoreSda score₂ γ ≤ scoreSda score₁ γ :=
  csSup_le_csSup ⟨Fintype.card ι, fun _ hk => hk.1⟩
    ⟨0, Nat.zero_le _, hasScoreSDA_zero score₂ γ⟩
    fun _ ⟨hdm, hd⟩ => ⟨hdm, fun A hA hAne =>
      ⟨(hd A hA hAne).1, (h A).trans (hd A hA hAne).2⟩⟩

/-- Signed-correlation variant of `HasSDA`: every nonempty subfamily `A` of size at least
`|ι| / d` satisfies `0 ≤ γ` and `signedAvgCorr D₀ F A ≤ ENNReal.ofReal γ` (in particular,
`(F i).support ⊆ D₀.support` for all `i ∈ A`). -/
def HasSignedSDA {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) (d : ℕ) : Prop :=
  HasScoreSDA (signedAvgCorr D₀ F) γ d

/-- Characterization of `HasSignedSDA`. -/
theorem hasSignedSDA_iff {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) (d : ℕ) :
    HasSignedSDA D₀ F γ d ↔
      ∀ A : Finset ι, (Fintype.card ι : ℝ) ≤ (d : ℝ) * (A.card : ℝ) → A.Nonempty →
        0 ≤ γ ∧ signedAvgCorr D₀ F A ≤ ENNReal.ofReal γ := Iff.rfl

/-- Signed statistical dimension with average correlation for a family `F` against `D₀`,
capped at `|ι|` so that the supremum is always attained. -/
noncomputable def signedSda {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) : ℕ :=
  scoreSda (signedAvgCorr D₀ F) γ

/-- Any `d ≤ |ι|` witnessing `HasSignedSDA D₀ F γ d` gives `d ≤ signedSda D₀ F γ`. -/
theorem le_signedSda {ι : Type*} [Fintype ι] {D₀ : PMF X} {F : ι → PMF X} {γ : ℝ} {d : ℕ}
    (hdm : d ≤ Fintype.card ι) (hd : HasSignedSDA D₀ F γ d) : d ≤ signedSda D₀ F γ :=
  le_scoreSda hdm hd

/-- `signedSda` is capped at the family cardinality `Fintype.card ι`. -/
theorem signedSda_le_card {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) :
    signedSda D₀ F γ ≤ Fintype.card ι :=
  scoreSda_le_card (signedAvgCorr D₀ F) γ

/-- Monotonicity: `HasSignedSDA` is preserved when shrinking `d`. -/
theorem HasSignedSDA.mono {ι : Type*} [Fintype ι] {D₀ : PMF X} {F : ι → PMF X} {γ : ℝ}
    {d d' : ℕ} (hd : HasSignedSDA D₀ F γ d) (hdd' : d' ≤ d) : HasSignedSDA D₀ F γ d' :=
  HasScoreSDA.mono hd hdd'

/-- `signedSda` satisfies `HasSignedSDA` (attained supremum). -/
theorem hasSignedSDA_signedSda {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) :
    HasSignedSDA D₀ F γ (signedSda D₀ F γ) :=
  hasScoreSDA_scoreSda (signedAvgCorr D₀ F) γ

/-- Every `d ≤ signedSda D₀ F γ` satisfies `HasSignedSDA D₀ F γ d`. -/
theorem hasSignedSDA_of_le_signedSda {ι : Type*} [Fintype ι] {D₀ : PMF X} {F : ι → PMF X}
    {γ : ℝ} {d : ℕ} (hd : d ≤ signedSda D₀ F γ) : HasSignedSDA D₀ F γ d :=
  (hasSignedSDA_signedSda D₀ F γ).mono hd

/-- Finite indexed-family statistical dimension predicate (adapting
Feldman–Grigorescu–Reyzin–Vempala–Xiao 2017, Definitions 2.5 and 3.6): every nonempty subfamily `A`
of size at least `|ι| / d` satisfies `0 ≤ γ` and `absAvgCorr D₀ F A ≤ ENNReal.ofReal γ` (in
particular, `(F i).support ⊆ D₀.support` for all `i ∈ A`). -/
def HasSDA {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) (d : ℕ) : Prop :=
  HasScoreSDA (absAvgCorr D₀ F) γ d

/-- Characterization of `HasSDA`. -/
theorem hasSDA_iff {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) (d : ℕ) :
    HasSDA D₀ F γ d ↔
      ∀ A : Finset ι, (Fintype.card ι : ℝ) ≤ (d : ℝ) * (A.card : ℝ) → A.Nonempty →
        0 ≤ γ ∧ absAvgCorr D₀ F A ≤ ENNReal.ofReal γ := Iff.rfl

/-- The absolute-value SDA bound implies the signed-correlation bound on every subfamily. -/
theorem HasSDA.toSigned {ι : Type*} [Fintype ι] {D₀ : PMF X} {F : ι → PMF X} {γ : ℝ} {d : ℕ}
    (h : HasSDA D₀ F γ d) : HasSignedSDA D₀ F γ d := fun A hA hAne =>
  ⟨(h A hA hAne).1, (signedAvgCorr_le_absAvgCorr D₀ F A).trans (h A hA hAne).2⟩

/-- Finite indexed-family statistical dimension with average correlation `sda D₀ F γ` (adapting
Feldman–Grigorescu–Reyzin–Vempala–Xiao 2017, Definitions 2.5 and 3.6), capped at `|ι|` so that the
supremum is always attained. -/
noncomputable def sda {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) : ℕ :=
  scoreSda (absAvgCorr D₀ F) γ

/-- Any `d ≤ |ι|` witnessing `HasSDA D₀ F γ d` gives a lower bound `d ≤ sda D₀ F γ`. -/
theorem le_sda {ι : Type*} [Fintype ι] {D₀ : PMF X} {F : ι → PMF X} {γ : ℝ} {d : ℕ}
    (hdm : d ≤ Fintype.card ι) (hd : HasSDA D₀ F γ d) : d ≤ sda D₀ F γ :=
  le_scoreSda hdm hd

/-- `sda` is capped at the family cardinality `Fintype.card ι`. -/
theorem sda_le_card {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) :
    sda D₀ F γ ≤ Fintype.card ι :=
  scoreSda_le_card (absAvgCorr D₀ F) γ

/-- Monotonicity: `HasSDA` is preserved when shrinking `d`. -/
theorem HasSDA.mono {ι : Type*} [Fintype ι] {D₀ : PMF X} {F : ι → PMF X} {γ : ℝ} {d d' : ℕ}
    (hd : HasSDA D₀ F γ d) (hdd' : d' ≤ d) : HasSDA D₀ F γ d' :=
  HasScoreSDA.mono hd hdd'

/-- `sda` satisfies `HasSDA` (attained supremum). -/
theorem hasSDA_sda {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) :
    HasSDA D₀ F γ (sda D₀ F γ) :=
  hasScoreSDA_scoreSda (absAvgCorr D₀ F) γ

/-- Every `d ≤ sda D₀ F γ` satisfies `HasSDA D₀ F γ d`. -/
theorem hasSDA_of_le_sda {ι : Type*} [Fintype ι] {D₀ : PMF X} {F : ι → PMF X}
    {γ : ℝ} {d : ℕ} (hd : d ≤ sda D₀ F γ) : HasSDA D₀ F γ d :=
  (hasSDA_sda D₀ F γ).mono hd

/-- The absolute-value statistical dimension `sda` is at most the signed statistical dimension
`signedSda`. -/
theorem sda_le_signedSda {ι : Type*} [Fintype ι] (D₀ : PMF X) (F : ι → PMF X) (γ : ℝ) :
    sda D₀ F γ ≤ signedSda D₀ F γ :=
  scoreSda_mono (signedAvgCorr_le_absAvgCorr D₀ F) γ

/-! ### Randomized `VSTAT` distinguishing predicates -/

omit [Fintype X] in
/-- Acceptance probability of a randomized VSTAT algorithm against a deterministic oracle
answering each query `f` by `answer f`. -/
noncomputable def acceptProbVStat (answer : VStatQuery X → ℝ)
    (A : ProbOracleComp (VStatSpec X) Bool) : ℝ :=
  acceptProbDet answer A

omit [Fintype X] in
/-- Unfolding `acceptProbVStat`. -/
theorem acceptProbVStat_eq (answer : VStatQuery X → ℝ)
    (A : ProbOracleComp (VStatSpec X) Bool) :
    acceptProbVStat answer A =
      (OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (answer q)))
        A true).toReal := by
  exact acceptProbDet_eq answer A

omit [Fintype X] in
/-- Every `acceptProbVStat` value lies in `[0, 1]`. -/
theorem acceptProbVStat_mem_Icc (answer : VStatQuery X → ℝ) (A : VStatAlgorithm X) :
    0 ≤ acceptProbVStat answer A ∧ acceptProbVStat answer A ≤ 1 := by
  exact acceptProbDet_mem_Icc answer A

omit [Fintype X] in
/-- Evaluating `acceptProbVStat` across a uniform coin draw averages over `Fin (m + 1)`. -/
theorem acceptProbVStat_unif_bind (answer : VStatQuery X → ℝ) (m : ℕ)
    (cont : Fin (m + 1) → VStatAlgorithm X) :
    acceptProbVStat answer (OracleComp.query (Sum.inl m) >>= cont) =
      (∑ r : Fin (m + 1), acceptProbVStat answer (cont r)) / (m + 1 : ℝ) := by
  exact acceptProbDet_unif_bind answer m cont

omit [Fintype X] in
/-- Evaluating `acceptProbVStat` across a `VSTAT` query feeds `answer f` to the continuation. -/
theorem acceptProbVStat_query_bind (answer : VStatQuery X → ℝ) (f : VStatQuery X)
    (cont : ℝ → VStatAlgorithm X) :
    acceptProbVStat answer (OracleComp.query (Sum.inr f) >>= cont) =
      acceptProbVStat answer (cont (answer f)) := by
  exact acceptProbDet_query_bind answer f cont

/-- A randomized VSTAT algorithm distinguishes the family `F` from `D₀` with success probability
at least `2/3` against `VSTAT(N)` if it accepts with probability at most `1/3` against every
valid deterministic `VSTAT(N)` oracle for `D₀`, and with probability at least `2/3` against
every valid deterministic `VSTAT(N)` oracle for each `F i`. -/
def DistinguishesVStat {ι : Type*} (A : VStatAlgorithm X) (D₀ : PMF X) (F : ι → PMF X)
    (N : ℝ) : Prop :=
  (∀ answer : VStatQuery X → ℝ, (∀ f, vstatValid D₀ N f (answer f)) →
      acceptProbVStat answer A ≤ 1 / 3) ∧
  (∀ i : ι, ∀ answer : VStatQuery X → ℝ, (∀ f, vstatValid (F i) N f (answer f)) →
      2 / 3 ≤ acceptProbVStat answer A)

/-- Unfolding `DistinguishesVStat`. -/
theorem distinguishesVStat_iff {ι : Type*} {A : VStatAlgorithm X} {D₀ : PMF X} {F : ι → PMF X}
    {N : ℝ} :
    DistinguishesVStat A D₀ F N ↔
      (∀ answer : VStatQuery X → ℝ, (∀ f, vstatValid D₀ N f (answer f)) →
          acceptProbVStat answer A ≤ 1 / 3) ∧
      (∀ i : ι, ∀ answer : VStatQuery X → ℝ, (∀ f, vstatValid (F i) N f (answer f)) →
          2 / 3 ≤ acceptProbVStat answer A) := by
  rfl

/-- Companion distinguishing predicate for Bernoulli-variance `VSTAT(N)`. -/
def DistinguishesVStatBernoulli {ι : Type*} (A : VStatAlgorithm X) (D₀ : PMF X) (F : ι → PMF X)
    (N : ℝ) : Prop :=
  (∀ answer : VStatQuery X → ℝ, (∀ f, vstatBernoulliValid D₀ N f (answer f)) →
      acceptProbVStat answer A ≤ 1 / 3) ∧
  (∀ i : ι, ∀ answer : VStatQuery X → ℝ, (∀ f, vstatBernoulliValid (F i) N f (answer f)) →
      2 / 3 ≤ acceptProbVStat answer A)

/-- Unfolding `DistinguishesVStatBernoulli`. -/
theorem distinguishesVStatBernoulli_iff {ι : Type*} {A : VStatAlgorithm X} {D₀ : PMF X}
    {F : ι → PMF X} {N : ℝ} :
    DistinguishesVStatBernoulli A D₀ F N ↔
      (∀ answer : VStatQuery X → ℝ, (∀ f, vstatBernoulliValid D₀ N f (answer f)) →
          acceptProbVStat answer A ≤ 1 / 3) ∧
      (∀ i : ι, ∀ answer : VStatQuery X → ℝ, (∀ f, vstatBernoulliValid (F i) N f (answer f)) →
          2 / 3 ≤ acceptProbVStat answer A) := by
  rfl

/-- No algorithm can distinguish a nonempty family `F` from `D₀` with a nonpositive sample
budget `N ≤ 0`, since `VSTAT(N)` has infinite tolerance and admits the constant oracle
`fun _ => 0` for every distribution. -/
theorem not_distinguishesVStat_of_nonpos {ι : Type*} [Nonempty ι]
    (A : VStatAlgorithm X) (D₀ : PMF X) (F : ι → PMF X) {N : ℝ} (hN : N ≤ 0) :
    ¬ DistinguishesVStat A D₀ F N := by
  intro hdist
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨h0, h1⟩ := distinguishesVStat_iff.mp hdist
  have hle := h0 (fun _ => 0) fun _ hpos => absurd hpos (not_lt.mpr hN)
  have hge := h1 i (fun _ => 0) fun _ hpos => absurd hpos (not_lt.mpr hN)
  linarith

/-- No algorithm can distinguish a nonempty family `F` from `D₀` under Bernoulli `VSTAT(N)` with
a nonpositive sample budget `N ≤ 0`. -/
theorem not_distinguishesVStatBernoulli_of_nonpos {ι : Type*} [Nonempty ι]
    (A : VStatAlgorithm X) (D₀ : PMF X) (F : ι → PMF X) {N : ℝ} (hN : N ≤ 0) :
    ¬ DistinguishesVStatBernoulli A D₀ F N := fun hdist =>
  not_distinguishesVStat_of_nonpos A D₀ F hN
    ⟨fun ans hans => (distinguishesVStatBernoulli_iff.mp hdist).1 ans
        fun f => (hans f).toBernoulli,
     fun i ans hans => (distinguishesVStatBernoulli_iff.mp hdist).2 i ans
        fun f => (hans f).toBernoulli⟩

end FiniteDomain

end Cslib.MachineLearning.StatisticalQuery
