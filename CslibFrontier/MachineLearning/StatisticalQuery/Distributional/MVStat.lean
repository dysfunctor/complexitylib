/-
Copyright (c) 2026 Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate
public import CslibFrontier.MachineLearning.StatisticalQuery.Distributional.StatDim
public import CslibFrontier.MachineLearning.StatisticalQuery.OracleEval
public import CslibFrontier.MachineLearning.StatisticalQuery.VStatValid

import Mathlib.Tactic.Positivity

/-!
# Adaptive `MVSTAT` Query Lower Bound from Distributional Statistical Dimension

Defines the multivalued statistical query oracle `MVSTAT(t, L)`, randomized adaptive `MVSTAT`
programs `MVStatAlgorithm` built on `Cslib.ProbOracleComp`, and proves the randomized query lower
bound `mvstat_query_lower_bound_of_statDim` (a finite-domain decision version with explicit
constants of [FeldmanPerkinsVempala2018, Theorems 3.4(1) (p. 1307) and 7.6(1) (p. 1326)]): any
randomized adaptive `q`-query `MVSTAT(1 / (12 κ² L), L)` algorithm distinguishing `D` from a family
`𝒟` of statistical dimension at least `d` with success probability at least `2 / 3` satisfies
`d / (3 L) ≤ q`.

## Randomness and Oracle Model

* **Algorithms**: `MVStatAlgorithm X L` is `ProbOracleComp (MVStatSpec X L) Bool`, allowing
  adaptive `MVSTAT(t, L)` queries interleaved with private finite-uniform draws (`unifFin`) whose
  parameters may depend on prior oracle responses, subject to a structural call budget
  `ProbOracleComp.IsQueryBounded q` (at most `q` external oracle calls on every path; private
  draws are uncharged). Continuous or countably-infinite private randomness outside finite-uniform
  draws is not modeled by `ProbOracleComp`; compared with finitely supported `PMF Ω` mixtures of
  deterministic decision trees, `PMF Ω` permitted arbitrary real weights whereas the
  finite-uniform evaluator yields rational acceptance for each fixed oracle, while reply-dependent
  `unifFin` draws establish an expressiveness gain in a different direction across varying valid
  oracles.
* **Oracle quantification and paper conventions**: in [FeldmanPerkinsVempala2018], Definition 2.3
  (p. 1304) defines `MVSTAT(L, t)` for positive integers `t` and `L` with query cost equal to the
  number of subsets in the query, whereas Theorems 3.4(1) (p. 1307) and 7.6(1) (p. 1326) impose
  `L ≥ 2` and count oracle calls; Section 3.3 introduces the discrimination norm and
  Definition 3.3 (pp. 1306-1307) defines `SDN`, which Section 7.1 applies. Here `MVStatValid`
  takes real `t : ℝ` (`⊤` tolerance for `t ≤ 0`) and agrees with the positive-budget variance
  tolerance, written `MVSTAT(t, L)`. The bound `mvstat_query_lower_bound_of_statDim` works on a
  finite domain `[Fintype X]` with `1 ≤ L`, counts calls via `IsQueryBounded q`, and quantifies
  universally over all valid deterministic `MVSTAT(t, L)` answer functions `O`
  (`IsValidMVStatOracle`) with per-input success probability at least `2 / 3` (Theorem 3.4 also
  gives a balanced hard-input guarantee).

## Main definitions

* `Cslib.MachineLearning.StatisticalQuery.MVStatValid`, `IsValidMVStatOracle`: validity predicates
  for `MVSTAT(t, L)` oracle responses using the shared `vstatTol` tolerance from `VStatValid.lean`.
* `Cslib.MachineLearning.StatisticalQuery.MVStatQuery`, `MVStatSpec`, `MVStatAlgorithm`:
  `MVSTAT(t, L)` query records and randomized adaptive `ProbOracleComp` decision programs.
* `Cslib.MachineLearning.StatisticalQuery.acceptProbMVStat`: acceptance probability of an
  `MVStatAlgorithm` against a deterministic oracle `O`.

## Main results

* `Cslib.MachineLearning.StatisticalQuery.mvstatValid_self`: exact singleton probabilities are valid
  for their own distribution.
* `Cslib.MachineLearning.StatisticalQuery.mvstat_query_lower_bound_of_statDim`: `d / (3 L) ≤ q`
  lower bound for randomized adaptive `ProbOracleComp` `MVSTAT` distinguishers.
-/

public section

namespace Cslib.MachineLearning.StatisticalQuery

open Finset Cslib Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### `MVSTAT(t, L)` oracle and randomized adaptive `ProbOracleComp` algorithms -/

/-- Validity of an `MVSTAT(t, L)` oracle response `v : Fin L → ℝ` for query `(h, 𝒮)` under
distribution `D`. For nonpositive sample budgets `t ≤ 0`, `vstatTol` is `⊤` so every response
vector is valid. -/
@[expose] def MVStatValid {X : Type*} [Fintype X] (t : ℝ) (L : ℕ) (D : PMF X) (h : X → Fin L)
    (𝒮 : Finset (Finset (Fin L))) (v : Fin L → ℝ) : Prop :=
  ∀ Z ∈ 𝒮, ENNReal.ofReal |(∑ ℓ ∈ Z, v ℓ) - mvstatProb L D h Z| ≤ vstatTol (mvstatProb L D h Z) t

/-- The vector of exact singleton probabilities `ℓ ↦ mvstatProb L D h {ℓ}` is a valid
`MVSTAT(t, L)` response for its own distribution `D`. -/
theorem mvstatValid_self {X : Type*} [Fintype X] (t : ℝ) (L : ℕ) (D : PMF X)
    (h : X → Fin L) (𝒮 : Finset (Finset (Fin L))) :
    MVStatValid t L D h 𝒮 (fun ℓ ↦ mvstatProb L D h {ℓ}) := by
  intro Z _
  rw [← mvstatProb_eq_sum_singleton L D h Z, sub_self, abs_zero, ENNReal.ofReal_zero]
  exact zero_le

/-- An `MVSTAT(t, L)` oracle is valid for `D` if it returns a valid vector for every query
`(h, 𝒮)`. -/
@[expose] def IsValidMVStatOracle {X : Type*} [Fintype X] (t : ℝ) (L : ℕ) (D : PMF X)
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ)) : Prop :=
  ∀ h 𝒮, MVStatValid t L D h 𝒮 (O h 𝒮)

/-- An `MVSTAT(t, L)` query on domain `X`: a partition function `func : X → Fin L` together with a
finite family `subsets` of events over `Fin L`. -/
@[ext]
structure MVStatQuery (X : Type*) (L : ℕ) where
  /-- Partition function mapping domain points into `L` bins. -/
  func : X → Fin L
  /-- Family of subsets of `Fin L` on which the oracle response must satisfy the tolerance. -/
  subsets : Finset (Finset (Fin L))

/-- Oracle specification for `MVSTAT(t, L)`: each query receives a response vector `Fin L → ℝ`. -/
abbrev MVStatSpec (X : Type*) (L : ℕ) : OracleSpec (MVStatQuery X L) := fun _ => Fin L → ℝ

/-- A randomized adaptive `MVSTAT(t, L)` decision algorithm with private finite-uniform
randomness (`ProbOracleComp`). -/
abbrev MVStatAlgorithm (X : Type*) (L : ℕ) := ProbOracleComp (MVStatSpec X L) Bool

/-- Acceptance probability (probability of outputting `true`) of a randomized adaptive
`MVSTAT(t, L)` algorithm against a deterministic oracle `O`. -/
noncomputable def acceptProbMVStat {X : Type*} {L : ℕ}
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ))
    (A : MVStatAlgorithm X L) : ℝ :=
  acceptProbDet (fun q => O q.func q.subsets) A

/-- Unfolding `acceptProbMVStat`. -/
theorem acceptProbMVStat_eq {X : Type*} {L : ℕ}
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ)) (A : MVStatAlgorithm X L) :
    acceptProbMVStat O A =
      (OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (O q.func q.subsets)))
        A true).toReal := by
  exact acceptProbDet_eq (fun q => O q.func q.subsets) A

/-- Returning a constant Boolean `b` accepts with probability `1` if `b = true` and `0`
otherwise. -/
theorem acceptProbMVStat_pure {X : Type*} {L : ℕ}
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ)) (b : Bool) :
    acceptProbMVStat O (pure b) = if b then 1 else 0 := by
  exact acceptProbDet_pure (fun (q : MVStatQuery X L) => O q.func q.subsets) b

/-- Every `acceptProbMVStat` value lies in `[0, 1]`. -/
theorem acceptProbMVStat_mem_Icc {X : Type*} {L : ℕ}
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ)) (A : MVStatAlgorithm X L) :
    0 ≤ acceptProbMVStat O A ∧ acceptProbMVStat O A ≤ 1 := by
  exact acceptProbDet_mem_Icc (fun q => O q.func q.subsets) A

/-- Evaluating `acceptProbMVStat` across a private uniform draw averages over `Fin (m + 1)`. -/
theorem acceptProbMVStat_unif_bind {X : Type*} {L : ℕ}
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ)) (m : ℕ)
    (cont : Fin (m + 1) → MVStatAlgorithm X L) :
    acceptProbMVStat O (OracleComp.query (Sum.inl m) >>= cont) =
      (∑ r : Fin (m + 1), acceptProbMVStat O (cont r)) / (m + 1 : ℝ) := by
  exact acceptProbDet_unif_bind (fun q => O q.func q.subsets) m cont

/-- Evaluating `acceptProbMVStat` across an `MVSTAT` query feeds `O q.func q.subsets` to the
continuation. -/
theorem acceptProbMVStat_query_bind {X : Type*} {L : ℕ}
    (O : (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ)) (q : MVStatQuery X L)
    (cont : (Fin L → ℝ) → MVStatAlgorithm X L) :
    acceptProbMVStat O (OracleComp.query (Sum.inr q) >>= cont) =
      acceptProbMVStat O (cont (O q.func q.subsets)) := by
  exact acceptProbDet_query_bind (fun q => O q.func q.subsets) q cont

/-! ### Subset-level deviation and reference-oracle validity -/

/-- Aggregating per-bin deviations $|p'_\ell - p_\ell| \le \kappa \sqrt{p_\ell}$ over any subset
`W : Finset (Fin L)` via Cauchy–Schwarz yields
$|p_W - p'_W| \le (\kappa \sqrt{L}) \sqrt{p_W}$. -/
private theorem abs_mvstatProb_sub_le_of_binwise {X : Type*} [Fintype X] {L : ℕ}
    {D D' : PMF X} {κ : ℝ} (hκ : 0 ≤ κ) (h : X → Fin L)
    (hbin : ∀ ℓ : Fin L, |mvstatProb L D' h {ℓ} - mvstatProb L D h {ℓ}| ≤
      κ * Real.sqrt (mvstatProb L D h {ℓ})) (W : Finset (Fin L)) :
    |mvstatProb L D h W - mvstatProb L D' h W| ≤
      (κ * Real.sqrt (L : ℝ)) * Real.sqrt (mvstatProb L D h W) := by
  have h1 : |mvstatProb L D h W - mvstatProb L D' h W| ≤
      κ * ∑ ℓ ∈ W, Real.sqrt (mvstatProb L D h {ℓ}) := by
    rw [mvstatProb_eq_sum_singleton L D h W, mvstatProb_eq_sum_singleton L D' h W,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun ℓ _ ↦ by
      rw [abs_sub_comm]; exact hbin ℓ
  have hsq : (∑ ℓ ∈ W, Real.sqrt (mvstatProb L D h {ℓ})) ^ 2 ≤
      (L : ℝ) * mvstatProb L D h W := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq W (fun _ ↦ (1 : ℝ))
      (fun ℓ ↦ Real.sqrt (mvstatProb L D h {ℓ}))
    have h2 : ∑ ℓ ∈ W, (Real.sqrt (mvstatProb L D h {ℓ})) ^ 2 = mvstatProb L D h W := by
      rw [mvstatProb_eq_sum_singleton]
      exact Finset.sum_congr rfl fun ℓ _ ↦ Real.sq_sqrt (mvstatProb_nonneg L D h {ℓ})
    have hWle : (W.card : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ W : W.card ≤ L)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, h2] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hWle (mvstatProb_nonneg L D h W))
  have hsum_sqrt : ∑ ℓ ∈ W, Real.sqrt (mvstatProb L D h {ℓ}) ≤
      Real.sqrt (L : ℝ) * Real.sqrt (mvstatProb L D h W) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg L)]
    exact (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt hsq)
  exact h1.trans ((mul_le_mul_of_nonneg_left hsum_sqrt hκ).trans_eq (mul_assoc _ _ _).symm)

/-- Off `queryBadSet`, the reference probability vector `ℓ ↦ mvstatProb L D h {ℓ}` is a valid
`MVSTAT(1 / (12 κ² L), L)` response for `D'`. -/
private theorem mvstatValid_ref_of_notMem_bad {X : Type*} [Fintype X] {L : ℕ}
    {𝒟₀ : Finset (PMF X)} {D D' : PMF X} {κ : ℝ} (hκ : 0 < κ)
    (hD' : D' ∈ 𝒟₀) (hsupp : D'.support ⊆ D.support)
    (h : X → Fin L) (hnot : D' ∉ queryBadSet 𝒟₀ D κ h) (𝒮 : Finset (Finset (Fin L))) :
    MVStatValid (1 / (12 * κ ^ 2 * (L : ℝ))) L D' h 𝒮 (fun ℓ ↦ mvstatProb L D h {ℓ}) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · obtain ⟨x, _⟩ := D.support_nonempty
    exact (h x).elim0
  intro Z _
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set δ : ℝ := κ * Real.sqrt (L : ℝ)
  have hδpos : 0 < δ := mul_pos hκ (Real.sqrt_pos.mpr hLpos)
  have hsub := abs_mvstatProb_sub_le_of_binwise hκ.le h
    (abs_mvstatProb_sub_le_of_notMem_bad hD' hsupp h hnot)
  have hcompl : |mvstatProb L D h Z - mvstatProb L D' h Z| ≤
      δ * Real.sqrt (1 - mvstatProb L D h Z) := by
    have hc := hsub Zᶜ
    rw [mvstatProb_compl, mvstatProb_compl] at hc
    rwa [show (1 - mvstatProb L D h Z) - (1 - mvstatProb L D' h Z) =
      -(mvstatProb L D h Z - mvstatProb L D' h Z) by ring, abs_neg] at hc
  have ht_eq : (1 : ℝ) / (12 * δ ^ 2) = 1 / (12 * κ ^ 2 * (L : ℝ)) := by
    dsimp only [δ]; rw [mul_pow, Real.sq_sqrt hLpos.le]; ring
  rw [← mvstatProb_eq_sum_singleton L D h Z, ← ht_eq]
  exact abs_sub_le_vstatTol_of_le_sqrt_min (mvstatProb_nonneg _ _ _ _) (mvstatProb_le_one _ _ _ _)
    (mvstatProb_nonneg _ _ _ _) (mvstatProb_le_one _ _ _ _) hδpos (hsub Z) hcompl

/-! ### Reference and adversarial oracles and query lower bound -/

/-- Exact reference `MVSTAT` oracle returning `D`'s singleton probabilities. -/
private noncomputable def mvstatRefOracle {X : Type*} [Fintype X] (L : ℕ) (D : PMF X) :
    (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ) :=
  fun h _ ℓ ↦ mvstatProb L D h {ℓ}

/-- Adversarial `MVSTAT` oracle for `D'`: uses the alternative `D'`'s singleton probabilities on
`queryBadSet 𝒟₀ D κ h` and the reference `D`'s singleton probabilities elsewhere. -/
private noncomputable def mvstatAdvOracle {X : Type*} [Fintype X] [DecidableEq (PMF X)] {L : ℕ}
    (𝒟₀ : Finset (PMF X)) (D D' : PMF X) (κ : ℝ) :
    (X → Fin L) → Finset (Finset (Fin L)) → (Fin L → ℝ) :=
  fun h _ ↦ if D' ∈ queryBadSet 𝒟₀ D κ h then fun ℓ ↦ mvstatProb L D' h {ℓ}
    else fun ℓ ↦ mvstatProb L D h {ℓ}

/-- **Distributional `MVSTAT` query lower bound from statistical dimension** (finite-domain
decision version with explicit constants of
[FeldmanPerkinsVempala2018, Theorems 3.4(1) (p. 1307) and 7.6(1) (p. 1326)]):
if $\mathrm{SDN}(\mathcal{B}(\mathcal{D}, D), \kappa) \ge d$ (witnessed by `HasStatDimAtLeast`),
$L \ge 1$, and $\kappa > 0$, then any randomized adaptive algorithm `A : MVStatAlgorithm X L`
(`ProbOracleComp` with private finite-uniform sampling `unifFin`, which may depend adaptively on
prior oracle replies) making at most `q` queries on every execution path (`A.IsQueryBounded q`)
that accepts with probability at most `1 / 3` against every valid `MVSTAT(1 / (12 κ² L), L)`
oracle for `D` and at least `2 / 3` against every valid `MVSTAT(1 / (12 κ² L), L)` oracle for
each `D' ∈ 𝒟` requires `d / (3 L) ≤ q`. -/
theorem mvstat_query_lower_bound_of_statDim {X : Type*} [Fintype X] {L q d : ℕ}
    {𝒟 : Set (PMF X)} {D : PMF X} {κ : ℝ} (hκ : 0 < κ) (hL : 1 ≤ L)
    (hsd : HasStatDimAtLeast 𝒟 D κ d)
    {A : MVStatAlgorithm X L} (hq : A.IsQueryBounded q)
    (href : ∀ O, IsValidMVStatOracle (1 / (12 * κ ^ 2 * (L : ℝ))) L D O →
      acceptProbMVStat O A ≤ 1 / 3)
    (hplanted : ∀ D' ∈ 𝒟, ∀ O, IsValidMVStatOracle (1 / (12 * κ ^ 2 * (L : ℝ))) L D' O →
      (2 / 3 : ℝ) ≤ acceptProbMVStat O A) :
    (d : ℝ) / (3 * (L : ℝ)) ≤ (q : ℝ) := by
  classical
  obtain ⟨hκ0, hd1, 𝒟₀, h𝒟₀sub, h𝒟₀ne, h𝒟₀bound⟩ := hsd
  have hsupp0 : ∀ D' ∈ 𝒟₀, D'.support ⊆ D.support :=
    support_subset_of_discNorm_le_ofReal <|
      h𝒟₀bound 𝒟₀ Finset.Subset.rfl h𝒟₀ne (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd1))
  let t : ℝ := 1 / (12 * κ ^ 2 * (L : ℝ))
  have hO_adv_valid (D' : PMF X) (hD' : D' ∈ 𝒟₀) :
      IsValidMVStatOracle t L D' (mvstatAdvOracle 𝒟₀ D D' κ) := fun h 𝒮 ↦ by
    dsimp only [mvstatAdvOracle]
    split_ifs with hbad
    · exact mvstatValid_self t L D' h 𝒮
    · exact mvstatValid_ref_of_notMem_bad hκ hD' (hsupp0 D' hD') h hbad 𝒮
  have href_le : acceptProbMVStat (mvstatRefOracle L D) A ≤ 1 / 3 :=
    href (mvstatRefOracle L D) (fun h 𝒮 ↦ mvstatValid_self t L D h 𝒮)
  have hsum_ge : (𝒟₀.card : ℝ) * (1 / 3 : ℝ) ≤
      ∑ D' ∈ 𝒟₀, |acceptProbMVStat (mvstatAdvOracle 𝒟₀ D D' κ) A -
        acceptProbMVStat (mvstatRefOracle L D) A| := by
    calc (𝒟₀.card : ℝ) * (1 / 3 : ℝ) = ∑ _D' ∈ 𝒟₀, (1 / 3 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun D' hD' ↦
          (by linarith [hplanted D' (h𝒟₀sub hD') _ (hO_adv_valid D' hD'), href_le] :
            (1 / 3 : ℝ) ≤ acceptProbMVStat (mvstatAdvOracle 𝒟₀ D D' κ) A -
              acceptProbMVStat (mvstatRefOracle L D) A).trans (le_abs_self _)
  have hbad (qry : MVStatQuery X L) :
      ({D' : PMF X | D' ∈ 𝒟₀ ∧
        mvstatAdvOracle 𝒟₀ D D' κ qry.func qry.subsets ≠
          mvstatRefOracle L D qry.func qry.subsets}.ncard : ℝ) ≤
      (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ)) := by
    have hsub : {D' : PMF X | D' ∈ 𝒟₀ ∧
        mvstatAdvOracle 𝒟₀ D D' κ qry.func qry.subsets ≠
          mvstatRefOracle L D qry.func qry.subsets} ⊆
        (queryBadSet 𝒟₀ D κ qry.func : Set (PMF X)) := fun D' hD' ↦ by
      by_contra hnot
      rw [Finset.mem_coe] at hnot
      exact hD'.2 <| by
        dsimp only [mvstatAdvOracle, mvstatRefOracle]
        rw [ite_eq_right hnot]
        rfl
    exact (Nat.cast_le.mpr <| (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
      (Set.ncard_coe_finset _)).trans (card_queryBadSet_le hκ0 hd1 h𝒟₀bound qry.func)
  have hsum_abs : ∑ D' ∈ 𝒟₀, |acceptProbMVStat (mvstatAdvOracle 𝒟₀ D D' κ) A -
      acceptProbMVStat (mvstatRefOracle L D) A| ≤
      (q : ℝ) * ((L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ))) := by
    simp_rw [acceptProbMVStat_eq, ← acceptProbDet_eq]
    exact sum_abs_acceptProbDet_sub_le 𝒟₀
      (fun (qry : MVStatQuery X L) ↦ mvstatRefOracle L D qry.func qry.subsets)
      (fun D' (qry : MVStatQuery X L) ↦ mvstatAdvOracle 𝒟₀ D D' κ qry.func qry.subsets)
      (by positivity) hbad hq
  have hD0pos : (0 : ℝ) < (𝒟₀.card : ℝ) := Nat.cast_pos.mpr h𝒟₀ne.card_pos
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcomb : (𝒟₀.card : ℝ) * (1 / 3 : ℝ) ≤ (q : ℝ) * (L : ℝ) * (𝒟₀.card : ℝ) / (d : ℝ) :=
    (hsum_ge.trans hsum_abs).trans_eq (by ring)
  have hmul := (le_div_iff₀ hdpos).mp hcomb
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (L : ℝ))]
  nlinarith

end Cslib.MachineLearning.StatisticalQuery
