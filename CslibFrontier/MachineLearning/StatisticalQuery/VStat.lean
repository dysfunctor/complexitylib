/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.MachineLearning.StatisticalQuery.VStat.Defs
public import CslibFrontier.MachineLearning.StatisticalQuery.VStat.BadSet

import Mathlib.Tactic.Positivity

/-!
# VSTAT Statistical Query Oracle and Statistical Dimension Lower Bounds

Re-exports the `VSTAT(N)` oracle definitions and statistical dimension with average correlation
(`VStat.Defs`), the single-query bad-set bounds (`VStat.BadSet`), and proves randomized adaptive
query lower bounds for distinguishing a family of distributions from a reference distribution,
built on `Cslib.ProbOracleComp`.

## Main results

* `Cslib.MachineLearning.StatisticalQuery.sq_vstat_lower_bound_of_signedSda` and
  `Cslib.MachineLearning.StatisticalQuery.sq_vstat_lower_bound_of_sda`: whenever
  `d ≤ signedSda D₀ F γ` (in particular whenever `d ≤ sda D₀ F γ` by the triangle inequality
  `sda_le_signedSda`) and `2 (N + 1) γ + (N γ)^2 ≤ 1`, any randomized `q`-query algorithm
  distinguishing `F` from `D₀` via `VSTAT(N)` satisfies `d ≤ 12 q`.
* `Cslib.MachineLearning.StatisticalQuery.sq_vstat_lower_bound_of_signedSda_fifth` and
  `Cslib.MachineLearning.StatisticalQuery.sq_vstat_lower_bound_of_sda_fifth`:
  specialization at `N = 1 / (5 γ)` for `0 < γ ≤ 1 / 10`.
* `Cslib.MachineLearning.StatisticalQuery.sq_vstatBernoulli_lower_bound_of_signedSda` and
  `Cslib.MachineLearning.StatisticalQuery.sq_vstatBernoulli_lower_bound_of_sda`:
  companion bound `d ≤ 6 q` for Bernoulli-variance `VSTAT(N)` when `2 N γ ≤ 1`, a finite
  indexed-family adaptation of Feldman–Grigorescu–Reyzin–Vempala–Xiao (2017, Theorem 3.7).

## Provenance, Variance Convention, and Oracle Quantification

* **Sources**: adapts Feldman, Grigorescu, Reyzin, Vempala, and Xiao
  [FeldmanGrigorescuReyzinVempalaXiao2017], *Statistical Algorithms and a Lower Bound for Detecting
  Planted Cliques* (J. ACM 64(2), Article 8, 2017, §2–3):
  - For the fixed-family SDA threshold (Definition 2.5) and average-correlation statistical
    dimension (Definition 3.6, which in the paper optimizes over finite sets of alternatives),
    this module fixes an indexed family `F : ι → PMF X` (which may repeat distributions) and caps
    the dimension at `|ι|`.
  - The Bernoulli-variance decision lower bound `sq_vstatBernoulli_lower_bound_of_sda` is a finite
    indexed-family adaptation of Theorem 3.7: Theorem 3.7 gives `q ≥ (2 α - 1) d` at `N = 1/(3 γ)`
    (`d / 3` at `α = 2 / 3`), whereas Lean establishes `d ≤ 6 q` (`q ≥ d / 6`) under per-input
    distinguishing guarantees and `2 N γ ≤ 1` (without requiring full support on `D₀`, since
    finite `signedAvgCorr` / `absAvgCorr` already enforce `(F i).support ⊆ D₀.support`).
  - The true-variance bound `sq_vstat_lower_bound_of_sda` is an adaptation using `Var_D[f]` with
    `2 (N + 1) γ + (N γ)² ≤ 1` and constant `12 q` in place of `6 q`.
* **Variance convention**: keeps both the true-variance predicate `vstatValid` (using
  `Var_D[f]`) and the standard Bernoulli-variance predicate `vstatBernoulliValid` (defined
  directly from `Cslib.Probability.PMF.expect` and the shared `vstatTol` in `VStatValid.lean`),
  together with the explicit comparison `vstatValid.toBernoulli`.
* **Oracle quantification**: `DistinguishesVStat` and `DistinguishesVStatBernoulli` quantify
  universally over all valid deterministic answer functions `answer : VStatQuery X → ℝ` for the
  reference distribution `D₀` and every `F i`, requiring randomized adaptive `ProbOracleComp`
  programs to succeed with probability at least `2 / 3`.
-/

public section

namespace Cslib.MachineLearning.StatisticalQuery

open Finset Cslib Cslib.Probability
open scoped BigOperators ENNReal

section LowerBounds

variable {X : Type} [Fintype X]

/-- Shared reference-oracle query lower bound: answer each query with `PMF.expect D₀ f` whenever
that reference mean is valid under `F i`, and otherwise with `PMF.expect (F i) f`. Any `q`-query
algorithm distinguishing `F` from `D₀` with success probability at least `2 / 3` satisfies
`(d : ℝ) ≤ 3 * c * (q : ℝ)` whenever the per-query bad set has size at most `c * |ι| / d`. -/
private theorem sq_lower_bound_of_ref_oracle {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} (F : ι → PMF X) {d q : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (valid : PMF X → VStatQuery X → ℝ → Prop)
    (hexact : ∀ D f, valid D f (PMF.expect D f))
    (hbad_card : ∀ f : VStatQuery X,
      ({i : ι | ¬ valid (F i) f (PMF.expect D₀ f)}.ncard : ℝ) * (d : ℝ) ≤
        c * (Fintype.card ι : ℝ))
    {A : VStatAlgorithm X}
    (hdist : (∀ answer : VStatQuery X → ℝ, (∀ f, valid D₀ f (answer f)) →
        acceptProbVStat answer A ≤ 1 / 3) ∧
      (∀ i : ι, ∀ answer : VStatQuery X → ℝ, (∀ f, valid (F i) f (answer f)) →
        2 / 3 ≤ acceptProbVStat answer A))
    (hq : A.IsQueryBounded q) :
    (d : ℝ) ≤ 3 * c * (q : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simp only [Nat.cast_zero]; positivity
  have hdposR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
  have hmposR : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let O₀ : VStatQuery X → ℝ := fun f => PMF.expect D₀ f
  let O : ι → VStatQuery X → ℝ := fun i f =>
    if valid (F i) f (O₀ f) then O₀ f else PMF.expect (F i) f
  have hO_valid (i : ι) (f : VStatQuery X) : valid (F i) f (O i f) := by
    dsimp only [O]; split_ifs with h <;> [exact h; exact hexact (F i) f]
  have hbad (f : VStatQuery X) :
      ({i : ι | i ∈ (univ : Finset ι) ∧ O i f ≠ O₀ f}.ncard : ℝ) ≤
        c * (Fintype.card ι : ℝ) / (d : ℝ) := by
    have hsub : {i : ι | i ∈ (univ : Finset ι) ∧ O i f ≠ O₀ f} ⊆
        {i : ι | ¬ valid (F i) f (O₀ f)} := fun i hi hv => hi.2 (by simp [O, hv])
    have h1 : ({i : ι | i ∈ (univ : Finset ι) ∧ O i f ≠ O₀ f}.ncard : ℝ) ≤
        ({i : ι | ¬ valid (F i) f (O₀ f)}.ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hsub (Set.toFinite _))
    rw [le_div_iff₀ hdposR]
    exact (mul_le_mul_of_nonneg_right h1 hdposR.le).trans (hbad_card f)
  have hsum_le : ∑ i : ι, |acceptProbVStat (O i) A - acceptProbVStat O₀ A| ≤
      (q : ℝ) * (c * (Fintype.card ι : ℝ) / (d : ℝ)) := by
    simp_rw [acceptProbVStat_eq, ← acceptProbDet_eq]
    exact sum_abs_acceptProbDet_sub_le univ O₀ O (by positivity) hbad hq
  have hnull : acceptProbVStat O₀ A ≤ 1 / 3 := hdist.1 O₀ (hexact D₀)
  have hsum_ge : (Fintype.card ι : ℝ) * (1 / 3) ≤
      ∑ i : ι, |acceptProbVStat (O i) A - acceptProbVStat O₀ A| := by
    calc (Fintype.card ι : ℝ) * (1 / 3) = ∑ _i : ι, (1 / 3 : ℝ) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ i : ι, |acceptProbVStat (O i) A - acceptProbVStat O₀ A| :=
          sum_le_sum fun i _ =>
            (by linarith [hdist.2 i (O i) (hO_valid i), hnull] :
              1 / 3 ≤ acceptProbVStat (O i) A - acceptProbVStat O₀ A).trans (le_abs_self _)
  have hcomb : (Fintype.card ι : ℝ) * (1 / 3) ≤
      (c * (q : ℝ) * (Fintype.card ι : ℝ)) / (d : ℝ) :=
    (hsum_ge.trans hsum_le).trans_eq (by ring)
  have hmul := (le_div_iff₀ hdposR).mp hcomb
  nlinarith

/-- Randomized query lower bound for variance-based `VSTAT(N)` from the signed statistical
dimension `signedSda`: if `d ≤ signedSda D₀ F γ` and
$2(N + 1)\bar{\gamma} + (N\bar{\gamma})^2 \le 1$ (for instance $N = 1/(5\bar{\gamma})$
when $0 < \bar{\gamma} \le 1/10$), then any randomized SQ algorithm distinguishing $\mathcal{F}$
from $\mathcal{D}_0$ with success probability at least `2/3` using at most `q` queries to
`VSTAT(N)` must satisfy `(d : ℝ) ≤ 12 * (q : ℝ)`.

Because `signedAvgCorr ≤ absAvgCorr` (and thus `sda ≤ signedSda`), this hypothesis is strictly
weaker than the published absolute-value SDA of Feldman–Grigorescu–Reyzin–Vempala–Xiao (2017,
Definition 3.6); see `sq_vstat_lower_bound_of_sda` for the corollary under `sda`. -/
theorem sq_vstat_lower_bound_of_signedSda {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} {F : ι → PMF X} {γ N : ℝ} {d q : ℕ}
    (hN : 0 < N) (hcond : 2 * (N + 1) * γ + (N * γ) ^ 2 ≤ 1)
    (hsda : d ≤ signedSda D₀ F γ) {A : VStatAlgorithm X}
    (hdist : DistinguishesVStat A D₀ F N) (hq : A.IsQueryBounded q) :
    (d : ℝ) ≤ 12 * (q : ℝ) := by
  have h := sq_lower_bound_of_ref_oracle F (by norm_num : (0 : ℝ) ≤ 4)
    (fun D f v => vstatValid D N f v)
    (fun D => vstatValid_pmfExpect D N)
    (fun f => card_vstat_bad_le hN hcond (hasSignedSDA_of_le_signedSda hsda) f)
    (distinguishesVStat_iff.mp hdist) hq
  linarith

/-- Randomized query lower bound for variance-based `VSTAT(N)` from the published
absolute-value statistical dimension `sda` (corollary of `sq_vstat_lower_bound_of_signedSda`
via `sda_le_signedSda`). -/
theorem sq_vstat_lower_bound_of_sda {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} {F : ι → PMF X} {γ N : ℝ} {d q : ℕ}
    (hN : 0 < N) (hcond : 2 * (N + 1) * γ + (N * γ) ^ 2 ≤ 1)
    (hsda : d ≤ sda D₀ F γ) {A : VStatAlgorithm X}
    (hdist : DistinguishesVStat A D₀ F N) (hq : A.IsQueryBounded q) :
    (d : ℝ) ≤ 12 * (q : ℝ) :=
  sq_vstat_lower_bound_of_signedSda hN hcond
    (hsda.trans (sda_le_signedSda D₀ F γ)) hdist hq

/-- Convenient parameter specialization of `sq_vstat_lower_bound_of_signedSda`: when
`0 < γ ≤ 1 / 10` and `N = 1 / (5 * γ)`, any `q`-query randomized `VSTAT(N)` distinguisher
satisfies `(d : ℝ) ≤ 12 * (q : ℝ)`. -/
theorem sq_vstat_lower_bound_of_signedSda_fifth {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} {F : ι → PMF X} {γ : ℝ} {d q : ℕ}
    (hγpos : 0 < γ) (hγle : γ ≤ 1 / 10) (hsda : d ≤ signedSda D₀ F γ) {A : VStatAlgorithm X}
    (hdist : DistinguishesVStat A D₀ F (1 / (5 * γ))) (hq : A.IsQueryBounded q) :
    (d : ℝ) ≤ 12 * (q : ℝ) := by
  have hN : 0 < 1 / (5 * γ) := by positivity
  have hcond : 2 * (1 / (5 * γ) + 1) * γ + (1 / (5 * γ) * γ) ^ 2 ≤ 1 := by
    have hmul : 1 / (5 * γ) * γ = 1 / 5 := by field_simp [hγpos.ne']
    have h1 : 2 * (1 / (5 * γ) + 1) * γ = 2 / 5 + 2 * γ := by field_simp [hγpos.ne']
    rw [hmul, h1]
    linarith
  exact sq_vstat_lower_bound_of_signedSda hN hcond hsda hdist hq

/-- Parameter specialization of `sq_vstat_lower_bound_of_sda` at `N = 1 / (5 * γ)` for
`0 < γ ≤ 1 / 10`. -/
theorem sq_vstat_lower_bound_of_sda_fifth {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} {F : ι → PMF X} {γ : ℝ} {d q : ℕ}
    (hγpos : 0 < γ) (hγle : γ ≤ 1 / 10) (hsda : d ≤ sda D₀ F γ) {A : VStatAlgorithm X}
    (hdist : DistinguishesVStat A D₀ F (1 / (5 * γ))) (hq : A.IsQueryBounded q) :
    (d : ℝ) ≤ 12 * (q : ℝ) :=
  sq_vstat_lower_bound_of_signedSda_fifth hγpos hγle
    (hsda.trans (sda_le_signedSda D₀ F γ)) hdist hq

/-- Companion randomized query lower bound for Bernoulli-variance `VSTAT(N)` from the signed
statistical dimension `signedSda`: if `d ≤ signedSda D₀ F γ` and `2 N γ ≤ 1`, then any
randomized `q`-query distinguisher satisfies `(d : ℝ) ≤ 6 * (q : ℝ)`.

Because `sda ≤ signedSda`, this strictly weakens the SDA hypothesis relative to the
absolute-value corollary `sq_vstatBernoulli_lower_bound_of_sda` (a finite indexed-family adaptation
of Feldman–Grigorescu–Reyzin–Vempala–Xiao 2017, Theorem 3.7). -/
theorem sq_vstatBernoulli_lower_bound_of_signedSda {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} {F : ι → PMF X} {γ N : ℝ} {d q : ℕ}
    (hN : 0 < N) (hcond : 2 * N * γ ≤ 1)
    (hsda : d ≤ signedSda D₀ F γ) {A : VStatAlgorithm X}
    (hdist : DistinguishesVStatBernoulli A D₀ F N) (hq : A.IsQueryBounded q) :
    (d : ℝ) ≤ 6 * (q : ℝ) := by
  have h := sq_lower_bound_of_ref_oracle F (by norm_num : (0 : ℝ) ≤ 2)
    (fun D f v => vstatBernoulliValid D N f v)
    (fun D f => (vstatValid_pmfExpect D N f).toBernoulli)
    (fun f => card_vstatBernoulli_bad_le hN hcond (hasSignedSDA_of_le_signedSda hsda) f)
    (distinguishesVStatBernoulli_iff.mp hdist) hq
  linarith

/-- Randomized query lower bound for Bernoulli-variance `VSTAT(N)` from the finite indexed-family
absolute-value statistical dimension `sda` (a finite indexed-family adaptation of
Feldman–Grigorescu–Reyzin–Vempala–Xiao 2017, Theorem 3.7, under per-input guarantees and
`2 N γ ≤ 1`; corollary of `sq_vstatBernoulli_lower_bound_of_signedSda` via
`sda_le_signedSda`). -/
theorem sq_vstatBernoulli_lower_bound_of_sda {ι : Type*} [Fintype ι] [Nonempty ι]
    {D₀ : PMF X} {F : ι → PMF X} {γ N : ℝ} {d q : ℕ}
    (hN : 0 < N) (hcond : 2 * N * γ ≤ 1)
    (hsda : d ≤ sda D₀ F γ) {A : VStatAlgorithm X}
    (hdist : DistinguishesVStatBernoulli A D₀ F N) (hq : A.IsQueryBounded q) :
    (d : ℝ) ≤ 6 * (q : ℝ) :=
  sq_vstatBernoulli_lower_bound_of_signedSda hN hcond
    (hsda.trans (sda_le_signedSda D₀ F γ)) hdist hq

end LowerBounds

end Cslib.MachineLearning.StatisticalQuery
