/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.MachineLearning.StatisticalQuery.Distributional.StatDim
public import CslibFrontier.MachineLearning.StatisticalQuery.Distributional.MVStat

import CslibFrontier.Probability.Hellinger
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Simplex
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributional Statistical Dimension and `MVSTAT` / `1-MSTAT` Lower Bounds

Re-exports the distributional statistical dimension $\mathrm{SDN}(\mathcal{B}(\mathcal{D}, D),
\kappa)$ (`Distributional.StatDim`) and the `MVSTAT` query lower bound (`Distributional.MVStat`,
adapting [FeldmanPerkinsVempala2018, Theorems 3.4(1) (p. 1307) and 7.6(1) (p. 1326)]), and proves
the adaptive randomized `1-MSTAT(L)` query-complexity lower bound
`oneMStat_query_lower_bound_of_statDim` [FeldmanPerkinsVempala2018, Theorem 7.3 (p. 1325)].

## Main definitions

* `Cslib.MachineLearning.StatisticalQuery.DetOneMStatAlg`, `DetOneMStatAlg.acceptProb`: adaptive
  deterministic decision trees for `1-MSTAT(L)` and their acceptance probability under `D`.

## Main results

* `Cslib.MachineLearning.StatisticalQuery.oneMStat_query_lower_bound_of_statDim`:
  any randomized $m$-query `1-MSTAT(L)` algorithm distinguishing $D$ from $\mathcal{D}$ with
  probability at least $2/3$ satisfies $m \cdot L \ge \min(d, 1 / \kappa^2) / 144$.

## Provenance, Variance Convention, and Oracle Quantification

* **Sources**: follows Feldman, Perkins, and Vempala [FeldmanPerkinsVempala2018], *On the
  Complexity of Random Satisfiability Problems with Planted Solutions* (SIAM J. Comput. 47(4),
  1294-1338, 2018): Definition 2.3 (p. 1304) introduces `MVSTAT(L, t)` for positive integers `t`
  and `L` with query cost equal to the number of subsets in the query, Section 3.3 introduces the
  discrimination norm and Definition 3.3 (pp. 1306-1307) defines the distributional statistical
  dimension $\mathrm{SDN}$ (applied in Section 7.1), Theorems 3.4(1) (p. 1307) and 7.6(1)
  (p. 1326) impose `L ≥ 2` and prove the call-count `MVSTAT` lower bound, and Theorem 7.3
  (p. 1325) proves the `1-MSTAT` lower bound. The Lean theorems formalize independent
  finite-domain decision versions with explicit constants credited to [FeldmanPerkinsVempala2018]
  rather than the asymptotic source statements.
* **Model comparisons and oracle quantification**:
  - `MVStatValid` takes a real-valued sample budget `t : ℝ` (`⊤` tolerance for `t ≤ 0`) and
    agrees with Definition 2.3's positive-budget variance tolerance, written `MVSTAT(t, L)`. The
    re-exported bound `mvstat_query_lower_bound_of_statDim` (`Distributional.MVStat`) uses a
    finite domain `[Fintype X]`, allows `1 ≤ L` rather than the `L ≥ 2` hypothesis of Theorems
    3.4(1) and 7.6(1), and counts external oracle calls via `ProbOracleComp.IsQueryBounded q`
    (matching the call-count lower bounds in Theorems 3.4(1) and 7.6(1), whereas Definition 2.3
    charges each query by the number of subsets in the query).
  - Algorithms are `MVStatAlgorithm X L` (`ProbOracleComp (MVStatSpec X L) Bool`) with adaptive
    private finite-uniform coins (`unifFin`) rather than continuous or countably-infinite private
    randomness; compared with finitely supported `PMF Ω` mixtures of deterministic decision trees
    (whose finite `PMF Ω` permitted arbitrary real weights), the finite-uniform evaluator yields
    rational acceptance for each fixed oracle while reply-dependent draws establish an
    expressiveness gain in a different direction across varying valid oracles. Evaluation requires
    per-input success probability at least `2 / 3` universally over all fixed valid deterministic
    `MVSTAT(t, L)` answer functions `O` (`IsValidMVStatOracle`), whereas Theorem 3.4 also gives a
    balanced hard-input guarantee.
  - `oneMStat_query_lower_bound_of_statDim` evaluates finitely supported mixtures of deterministic
    `1-MSTAT` decision trees via `DetOneMStatAlg.acceptProb D`, where the sampling law on each query
    is determined directly by the distribution `D` rather than quantifying over external answer
    functions.
-/

public section

namespace Cslib.MachineLearning.StatisticalQuery

open Finset Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### `1-MSTAT(L)` deterministic decision trees -/

/-- Adaptive deterministic `m`-query `1-MSTAT(L)` algorithm (decision tree of depth `m` where each
query `h : X → Fin L` receives a fresh sample `h(x)` for `x ~ D`). -/
inductive DetOneMStatAlg (X : Type*) (L : ℕ) : ℕ → Type _ where
  | decide : Bool → DetOneMStatAlg X L 0
  | query {m : ℕ} (h : X → Fin L) (next : Fin L → DetOneMStatAlg X L m) :
      DetOneMStatAlg X L (m + 1)

/-- Acceptance probability of a deterministic `1-MSTAT(L)` algorithm interacting with distribution
`D`. -/
@[expose] noncomputable def DetOneMStatAlg.acceptProb {X : Type*} [Fintype X] {L : ℕ}
    (D : PMF X) : ∀ {m : ℕ}, DetOneMStatAlg X L m → ℝ
  | 0, .decide b => if b then 1 else 0
  | _ + 1, .query h next => ∑ ℓ : Fin L, mvstatProb L D h {ℓ} * (next ℓ).acceptProb D

/-! ### Transcript probabilities and Bhattacharyya / bad-event bounds -/

/-- Factoring a sum over transcripts `Fin (m + 1) → Fin L` by head and tail. -/
private theorem sum_fin_succ {L m : ℕ} (f : (Fin (m + 1) → Fin L) → ℝ) :
    ∑ y : Fin (m + 1) → Fin L, f y =
      ∑ ℓ : Fin L, ∑ z : Fin m → Fin L, f (Fin.cons ℓ z) := by
  rw [← Fintype.sum_prod_type',
    ← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin L))
      (fun p ↦ f (Fin.cons p.1 p.2)) f (fun _ ↦ rfl)]

/-- Leaf output of a deterministic `1-MSTAT(L)` tree along transcript `y : Fin m → Fin L`. -/
private def DetOneMStatAlg.eval {X : Type*} {L : ℕ} :
    ∀ {m : ℕ}, DetOneMStatAlg X L m → (Fin m → Fin L) → Bool
  | 0, .decide b, _ => b
  | _ + 1, .query _ next, y => (next (y 0)).eval (fun i ↦ y i.succ)

/-- Probability of transcript `y : Fin m → Fin L` under a query-response kernel `K`. -/
private def DetOneMStatAlg.transcriptProb {X : Type*} {L : ℕ}
    (K : (X → Fin L) → Fin L → ℝ) :
    ∀ {m : ℕ}, DetOneMStatAlg X L m → (Fin m → Fin L) → ℝ
  | 0, .decide _, _ => 1
  | _ + 1, .query h next, y => K h (y 0) * (next (y 0)).transcriptProb K (fun i ↦ y i.succ)

/-- Boolean indicator stating that along transcript `y`, the algorithm visits some query `h` for
which `D' ∈ queryBadSet 𝒟₀ D κ h`. -/
private noncomputable def DetOneMStatAlg.hitsBad {X : Type*} [Fintype X] [DecidableEq (PMF X)]
    {L : ℕ} (𝒟₀ : Finset (PMF X)) (D D' : PMF X) (κ : ℝ) :
    ∀ {m : ℕ}, DetOneMStatAlg X L m → (Fin m → Fin L) → Bool
  | 0, .decide _, _ => false
  | _ + 1, .query h next, y =>
    Decidable.decide (D' ∈ queryBadSet 𝒟₀ D κ h) ||
      (next (y 0)).hitsBad 𝒟₀ D D' κ (fun i ↦ y i.succ)

/-- Truncated response kernel for `D'`: falls back to `D` on queries where `D' ∈ queryBadSet`. -/
private noncomputable def truncKernel {X : Type*} [Fintype X] [DecidableEq (PMF X)] {L : ℕ}
    (𝒟₀ : Finset (PMF X)) (D D' : PMF X) (κ : ℝ) (h : X → Fin L) (ℓ : Fin L) : ℝ :=
  if D' ∈ queryBadSet 𝒟₀ D κ h then mvstatProb L D h {ℓ} else mvstatProb L D' h {ℓ}

/-- Probability under `D` that `alg` visits a query in `queryBadSet` for `D'`. -/
private noncomputable def DetOneMStatAlg.hitsBadProb {X : Type*} [Fintype X] [DecidableEq (PMF X)]
    {L m : ℕ} (𝒟₀ : Finset (PMF X)) (D D' : PMF X) (κ : ℝ) (alg : DetOneMStatAlg X L m) : ℝ :=
  ∑ y : Fin m → Fin L,
    if alg.hitsBad 𝒟₀ D D' κ y = true then
      alg.transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) y
    else 0

private theorem DetOneMStatAlg.transcriptProb_nonneg {X : Type*} {L : ℕ}
    {K : (X → Fin L) → Fin L → ℝ} (hK : ∀ h ℓ, 0 ≤ K h ℓ) :
    ∀ {m : ℕ} (alg : DetOneMStatAlg X L m) (y : Fin m → Fin L),
      0 ≤ alg.transcriptProb K y
  | 0, .decide _, _ => zero_le_one
  | _ + 1, .query h next, y =>
    mul_nonneg (hK h (y 0)) (DetOneMStatAlg.transcriptProb_nonneg hK (next (y 0)) _)

private theorem DetOneMStatAlg.sum_transcriptProb {X : Type*} {L : ℕ}
    {K : (X → Fin L) → Fin L → ℝ} (hKsum : ∀ h, ∑ ℓ : Fin L, K h ℓ = 1) :
    ∀ {m : ℕ} (alg : DetOneMStatAlg X L m),
      ∑ y : Fin m → Fin L, alg.transcriptProb K y = 1
  | 0, .decide _ => by simp [DetOneMStatAlg.transcriptProb]
  | _ + 1, .query h next => by
    rw [sum_fin_succ]
    simp only [DetOneMStatAlg.transcriptProb, Fin.cons_zero, Fin.cons_succ]
    have hinner (ℓ : Fin L) :
        ∑ z, K h ℓ * (next ℓ).transcriptProb K z = K h ℓ := by
      rw [← Finset.mul_sum, DetOneMStatAlg.sum_transcriptProb hKsum (next ℓ), mul_one]
    simp_rw [hinner]
    exact hKsum h

private theorem DetOneMStatAlg.acceptProb_eq_sum_transcriptProb {X : Type*} [Fintype X] {L : ℕ}
    (D : PMF X) :
    ∀ {m : ℕ} (alg : DetOneMStatAlg X L m),
      alg.acceptProb D =
        ∑ y : Fin m → Fin L,
          if alg.eval y = true then alg.transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) y else 0
  | 0, .decide b => by
    cases b <;> simp [DetOneMStatAlg.acceptProb, DetOneMStatAlg.eval, DetOneMStatAlg.transcriptProb]
  | _ + 1, .query h next => by
    rw [sum_fin_succ]
    simp only [DetOneMStatAlg.acceptProb, DetOneMStatAlg.eval, DetOneMStatAlg.transcriptProb,
      Fin.cons_zero, Fin.cons_succ]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [DetOneMStatAlg.acceptProb_eq_sum_transcriptProb D (next ℓ), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Multiplicative Bhattacharyya lower bound on adaptive `m`-step trees. -/
private theorem DetOneMStatAlg.bhattacharyya_ge {X : Type*} {L : ℕ}
    {K₁ K₂ : (X → Fin L) → Fin L → ℝ}
    (hK₁ : ∀ h ℓ, 0 ≤ K₁ h ℓ) (hK₂ : ∀ h ℓ, 0 ≤ K₂ h ℓ)
    {c : ℝ} (hc0 : 0 ≤ c) (hstep : ∀ h, c ≤ ∑ ℓ : Fin L, Real.sqrt (K₁ h ℓ * K₂ h ℓ)) :
    ∀ {m : ℕ} (alg : DetOneMStatAlg X L m),
      c ^ m ≤ ∑ y : Fin m → Fin L,
        Real.sqrt (alg.transcriptProb K₁ y * alg.transcriptProb K₂ y)
  | 0, .decide _ => by simp [DetOneMStatAlg.transcriptProb]
  | m + 1, .query h next => by
    rw [sum_fin_succ]
    simp only [DetOneMStatAlg.transcriptProb, Fin.cons_zero, Fin.cons_succ]
    have hfac (ℓ : Fin L) (z : Fin m → Fin L) :
        Real.sqrt (K₁ h ℓ * (next ℓ).transcriptProb K₁ z *
          (K₂ h ℓ * (next ℓ).transcriptProb K₂ z)) =
        Real.sqrt (K₁ h ℓ * K₂ h ℓ) *
          Real.sqrt ((next ℓ).transcriptProb K₁ z * (next ℓ).transcriptProb K₂ z) := by
      rw [show K₁ h ℓ * (next ℓ).transcriptProb K₁ z * (K₂ h ℓ * (next ℓ).transcriptProb K₂ z) =
        (K₁ h ℓ * K₂ h ℓ) * ((next ℓ).transcriptProb K₁ z * (next ℓ).transcriptProb K₂ z) by ring]
      exact Real.sqrt_mul (mul_nonneg (hK₁ h ℓ) (hK₂ h ℓ)) _
    simp_rw [hfac, ← Finset.mul_sum]
    calc c ^ (m + 1) = c * c ^ m := by rw [pow_succ']
      _ ≤ (∑ ℓ : Fin L, Real.sqrt (K₁ h ℓ * K₂ h ℓ)) * c ^ m :=
          mul_le_mul_of_nonneg_right (hstep h) (pow_nonneg hc0 m)
      _ = ∑ ℓ : Fin L, Real.sqrt (K₁ h ℓ * K₂ h ℓ) * c ^ m := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
          (DetOneMStatAlg.bhattacharyya_ge hK₁ hK₂ hc0 hstep (next ℓ)) (Real.sqrt_nonneg _)

/-- Scalar Hellinger bound: `|a - b| ≤ κ √b` implies `(√a - √b)² ≤ κ²` for `a, b ≥ 0`. -/
private theorem sq_sqrt_sub_sqrt_le_of_abs_sub_le {a b κ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdiff : |a - b| ≤ κ * Real.sqrt b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ κ ^ 2 := by
  by_cases hb0 : b = 0
  · subst hb0
    have ha0 : a = 0 := by simpa using hdiff
    simp [ha0, sq_nonneg]
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hdiff_sq : (a - b) ^ 2 ≤ κ ^ 2 * b := by
    simpa only [sq_abs, mul_pow, Real.sq_sqrt hb] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hsq_eq :
      (Real.sqrt a - Real.sqrt b) ^ 2 * (Real.sqrt a + Real.sqrt b) ^ 2 = (a - b) ^ 2 := by
    rw [← mul_pow]; congr 1; nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hge : b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    nlinarith only [Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  have hprod : b * (Real.sqrt a - Real.sqrt b) ^ 2 ≤ (a - b) ^ 2 := by
    calc b * (Real.sqrt a - Real.sqrt b) ^ 2 = (Real.sqrt a - Real.sqrt b) ^ 2 * b := by ring
      _ ≤ (Real.sqrt a - Real.sqrt b) ^ 2 * (Real.sqrt a + Real.sqrt b) ^ 2 :=
          mul_le_mul_of_nonneg_left hge (sq_nonneg _)
      _ = (a - b) ^ 2 := hsq_eq
  nlinarith only [hprod, hdiff_sq, hbpos]

/-- Single-step Bhattacharyya lower bound for `truncKernel`:
$\sum_\ell \sqrt{\tilde{p}_\ell p_\ell} \ge 1 - \frac{1}{2} L \kappa^2$. -/
private theorem single_step_bhattacharyya_ge {X : Type*} [Fintype X] [DecidableEq (PMF X)] {L : ℕ}
    {𝒟₀ : Finset (PMF X)} {D D' : PMF X} {κ : ℝ}
    (hD' : D' ∈ 𝒟₀) (hsupp : D'.support ⊆ D.support) (h : X → Fin L) :
    1 - (1 / 2 : ℝ) * (L : ℝ) * κ ^ 2 ≤
      ∑ ℓ : Fin L, Real.sqrt (truncKernel 𝒟₀ D D' κ h ℓ * mvstatProb L D h {ℓ}) := by
  dsimp only [truncKernel]
  by_cases hbad : D' ∈ queryBadSet 𝒟₀ D κ h
  · simp only [hbad, ↓reduceIte]
    have hterm (ℓ : Fin L) :
        Real.sqrt (mvstatProb L D h {ℓ} * mvstatProb L D h {ℓ}) = mvstatProb L D h {ℓ} :=
      Real.sqrt_mul_self (mvstatProb_nonneg L D h {ℓ})
    simp_rw [hterm, sum_mvstatProb_singleton]
    have : 0 ≤ (1 / 2 : ℝ) * (L : ℝ) * κ ^ 2 := by positivity
    linarith
  simp only [hbad, ↓reduceIte]
  have hsum : ∑ ℓ : Fin L,
      (Real.sqrt (mvstatProb L D' h {ℓ}) - Real.sqrt (mvstatProb L D h {ℓ})) ^ 2 ≤
      (L : ℝ) * κ ^ 2 := by
    calc _ ≤ ∑ _ℓ : Fin L, κ ^ 2 := Finset.sum_le_sum fun ℓ _ ↦
          sq_sqrt_sub_sqrt_le_of_abs_sub_le (mvstatProb_nonneg _ _ _ _) (mvstatProb_nonneg _ _ _ _)
            (abs_mvstatProb_sub_le_of_notMem_bad hD' hsupp h hbad ℓ)
      _ = (L : ℝ) * κ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hexp := hellingerSq_eq_one_sub_bhattacharyya (D'.map h) (D.map h)
  rw [hellingerSq_eq_sum, bhattacharyya_eq_sum] at hexp
  simp_rw [← mvstatProb_singleton_eq_map L] at hexp
  linarith

/-- On transcripts not hitting any bad node, the true `D'`-kernel and `truncKernel` assign the
exact same probability. -/
private theorem DetOneMStatAlg.transcriptProb_eq_of_not_hitsBad {X : Type*} [Fintype X]
    [DecidableEq (PMF X)] {L : ℕ} (𝒟₀ : Finset (PMF X)) (D D' : PMF X) (κ : ℝ) :
    ∀ {m : ℕ} (alg : DetOneMStatAlg X L m) (y : Fin m → Fin L),
      alg.hitsBad 𝒟₀ D D' κ y ≠ true →
      alg.transcriptProb (fun h ℓ ↦ mvstatProb L D' h {ℓ}) y =
        alg.transcriptProb (truncKernel 𝒟₀ D D' κ) y
  | 0, .decide _, _, _ => rfl
  | _ + 1, .query h next, y, hnot => by
    simp only [DetOneMStatAlg.hitsBad, ne_eq, Bool.or_eq_true, decide_eq_true_eq, not_or] at hnot
    simp only [DetOneMStatAlg.transcriptProb, truncKernel, hnot.1, ↓reduceIte]
    rw [DetOneMStatAlg.transcriptProb_eq_of_not_hitsBad 𝒟₀ D D' κ (next (y 0)) _ hnot.2]

/-- Recursive one-step bound on `hitsBadProb` at a query node. -/
private theorem DetOneMStatAlg.hitsBadProb_query_le {X : Type*} [Fintype X] [DecidableEq (PMF X)]
    {L m : ℕ} (𝒟₀ : Finset (PMF X)) (D D' : PMF X) (κ : ℝ)
    (h : X → Fin L) (next : Fin L → DetOneMStatAlg X L m) :
    (DetOneMStatAlg.query h next).hitsBadProb 𝒟₀ D D' κ ≤
      (if D' ∈ queryBadSet 𝒟₀ D κ h then (1 : ℝ) else 0) +
        ∑ ℓ : Fin L, mvstatProb L D h {ℓ} * (next ℓ).hitsBadProb 𝒟₀ D D' κ := by
  unfold DetOneMStatAlg.hitsBadProb
  rw [sum_fin_succ]
  simp only [DetOneMStatAlg.hitsBad, Bool.or_eq_true, decide_eq_true_eq,
    DetOneMStatAlg.transcriptProb, Fin.cons_zero, Fin.cons_succ]
  by_cases hbad : D' ∈ queryBadSet 𝒟₀ D κ h
  · simp only [hbad, true_or, ↓reduceIte]
    have hsum1 : ∑ ℓ : Fin L, ∑ z : Fin m → Fin L,
        mvstatProb L D h {ℓ} * (next ℓ).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) z = 1 := by
      have hinner (ℓ : Fin L) : ∑ z, mvstatProb L D h {ℓ} *
          (next ℓ).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) z = mvstatProb L D h {ℓ} := by
        rw [← Finset.mul_sum,
          DetOneMStatAlg.sum_transcriptProb (fun h' ↦ sum_mvstatProb_singleton L D h') (next ℓ),
          mul_one]
      simp_rw [hinner, sum_mvstatProb_singleton]
    have hnn : 0 ≤ ∑ ℓ : Fin L, mvstatProb L D h {ℓ} *
        ∑ z : Fin m → Fin L, if (next ℓ).hitsBad 𝒟₀ D D' κ z = true then
          (next ℓ).transcriptProb (fun h ℓ ↦ mvstatProb L D h {ℓ}) z else 0 :=
      Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (mvstatProb_nonneg L D h {ℓ}) <|
        Finset.sum_nonneg fun z _ ↦ by
          split_ifs
          · exact DetOneMStatAlg.transcriptProb_nonneg
              (fun h' ℓ' ↦ mvstatProb_nonneg L D h' {ℓ'}) (next ℓ) z
          · exact le_rfl
    linarith
  · simp only [hbad, false_or, ↓reduceIte, zero_add]
    refine le_of_eq (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Average over $D' \in \mathcal{D}_0$ of `hitsBadProb` is at most $m L / d$. -/
private theorem DetOneMStatAlg.avg_hitsBad_prob_le {X : Type*} [Fintype X] [DecidableEq (PMF X)]
    {L : ℕ} {𝒟₀ : Finset (PMF X)} {D : PMF X} {κ : ℝ} {d : ℕ}
    (hκ : 0 ≤ κ) (hd1 : 1 ≤ d) (h𝒟₀ne : 𝒟₀.Nonempty)
    (hsd : ∀ 𝒟' : Finset (PMF X), 𝒟' ⊆ 𝒟₀ → 𝒟'.Nonempty →
      (𝒟₀.card : ℝ) / (d : ℝ) ≤ (𝒟'.card : ℝ) → discNorm 𝒟' D ≤ ENNReal.ofReal κ) :
    ∀ {m : ℕ} (alg : DetOneMStatAlg X L m),
      (∑ D' ∈ 𝒟₀, alg.hitsBadProb 𝒟₀ D D' κ) / (𝒟₀.card : ℝ) ≤ (m : ℝ) * (L : ℝ) / (d : ℝ)
  | 0, .decide _ => by simp [DetOneMStatAlg.hitsBadProb, DetOneMStatAlg.hitsBad]
  | m + 1, .query h next => by
    have hD0pos : (0 : ℝ) < (𝒟₀.card : ℝ) := Nat.cast_pos.mpr h𝒟₀ne.card_pos
    have hbad_avg :
        (∑ D' ∈ 𝒟₀, if D' ∈ queryBadSet 𝒟₀ D κ h then (1 : ℝ) else 0) / (𝒟₀.card : ℝ) ≤
          (L : ℝ) / (d : ℝ) := by
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, div_le_iff₀ hD0pos]
      have hqb := card_queryBadSet_le hκ hd1 hsd h
      have hmul : (L : ℝ) / (d : ℝ) * (𝒟₀.card : ℝ) = (L : ℝ) * ((𝒟₀.card : ℝ) / (d : ℝ)) := by ring
      cast_linarith [Finset.card_le_card
        (Finset.inter_subset_right (s₁ := 𝒟₀) (s₂ := queryBadSet 𝒟₀ D κ h))]
    have hih_avg :
        (∑ D' ∈ 𝒟₀, ∑ ℓ : Fin L, mvstatProb L D h {ℓ} * (next ℓ).hitsBadProb 𝒟₀ D D' κ) /
          (𝒟₀.card : ℝ) ≤ (m : ℝ) * (L : ℝ) / (d : ℝ) := by
      rw [Finset.sum_comm, Finset.sum_div]
      calc ∑ ℓ : Fin L, (∑ D' ∈ 𝒟₀, mvstatProb L D h {ℓ} * (next ℓ).hitsBadProb 𝒟₀ D D' κ) /
              (𝒟₀.card : ℝ)
          = ∑ ℓ : Fin L, mvstatProb L D h {ℓ} *
              ((∑ D' ∈ 𝒟₀, (next ℓ).hitsBadProb 𝒟₀ D D' κ) / (𝒟₀.card : ℝ)) :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, mul_div_assoc]
        _ ≤ ∑ ℓ : Fin L, mvstatProb L D h {ℓ} * ((m : ℝ) * (L : ℝ) / (d : ℝ)) :=
            Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left
              (DetOneMStatAlg.avg_hitsBad_prob_le hκ hd1 h𝒟₀ne hsd (next ℓ))
              (mvstatProb_nonneg L D h {ℓ})
        _ = (m : ℝ) * (L : ℝ) / (d : ℝ) := by
            rw [← Finset.sum_mul, sum_mvstatProb_singleton, one_mul]
    calc (∑ D' ∈ 𝒟₀, (DetOneMStatAlg.query h next).hitsBadProb 𝒟₀ D D' κ) / (𝒟₀.card : ℝ)
        ≤ (∑ D' ∈ 𝒟₀, ((if D' ∈ queryBadSet 𝒟₀ D κ h then (1 : ℝ) else 0) +
            ∑ ℓ : Fin L, mvstatProb L D h {ℓ} * (next ℓ).hitsBadProb 𝒟₀ D D' κ)) / (𝒟₀.card : ℝ) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun D' _ ↦ DetOneMStatAlg.hitsBadProb_query_le 𝒟₀ D D' κ h next)
            hD0pos.le
      _ = (∑ D' ∈ 𝒟₀, if D' ∈ queryBadSet 𝒟₀ D κ h then (1 : ℝ) else 0) / (𝒟₀.card : ℝ) +
          (∑ D' ∈ 𝒟₀, ∑ ℓ : Fin L, mvstatProb L D h {ℓ} * (next ℓ).hitsBadProb 𝒟₀ D D' κ) /
            (𝒟₀.card : ℝ) := by rw [Finset.sum_add_distrib, add_div]
      _ ≤ (L : ℝ) / (d : ℝ) + (m : ℝ) * (L : ℝ) / (d : ℝ) := add_le_add hbad_avg hih_avg
      _ = ((m + 1 : ℕ) : ℝ) * (L : ℝ) / (d : ℝ) := by push_cast; ring

/-- Transcript distribution induced by a valid query-response kernel `K`. -/
private noncomputable def DetOneMStatAlg.transcriptLaw {X : Type*} {L m : ℕ}
    (alg : DetOneMStatAlg X L m) (K : (X → Fin L) → Fin L → ℝ)
    (hK : ∀ h ℓ, 0 ≤ K h ℓ) (hKsum : ∀ h, ∑ ℓ : Fin L, K h ℓ = 1) :
    PMF (Fin m → Fin L) :=
  ofRealWeights (w := alg.transcriptProb K)
    ⟨alg.transcriptProb_nonneg hK, alg.sum_transcriptProb hKsum⟩

private theorem DetOneMStatAlg.acceptProb_eq_toOuterMeasure {X : Type*} [Fintype X] {L m : ℕ}
    (alg : DetOneMStatAlg X L m) (P : PMF X) :
    alg.acceptProb P =
      ((alg.transcriptLaw (fun h ℓ ↦ mvstatProb L P h {ℓ})
          (fun h ℓ ↦ mvstatProb_nonneg L P h {ℓ})
          (fun h ↦ sum_mvstatProb_singleton L P h)).toOuterMeasure
        {y | alg.eval y = true}).toReal := by
  rw [DetOneMStatAlg.acceptProb_eq_sum_transcriptProb]
  simp only [DetOneMStatAlg.transcriptLaw, toOuterMeasure_apply_toReal, Set.mem_ofPred_eq,
    ofRealWeights_toReal]

/-- Per-distribution acceptance-difference bound for a single `D' ∈ 𝒟₀` when `½ L κ² ≤ 1`. -/
private theorem DetOneMStatAlg.abs_acceptProb_sub_le_of_small {X : Type*} [Fintype X]
    [DecidableEq (PMF X)] {L m : ℕ} {𝒟₀ : Finset (PMF X)} {D D' : PMF X} {κ : ℝ}
    (hD' : D' ∈ 𝒟₀) (hsupp : D'.support ⊆ D.support) (hsmall : (1 / 2 : ℝ) * (L : ℝ) * κ ^ 2 ≤ 1)
    (alg : DetOneMStatAlg X L m) :
    |alg.acceptProb D' - alg.acceptProb D| ≤
      alg.hitsBadProb 𝒟₀ D D' κ + 2 * Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) := by
  let law (P : PMF X) := alg.transcriptLaw (fun h ℓ ↦ mvstatProb L P h {ℓ})
    (fun h ℓ ↦ mvstatProb_nonneg L P h {ℓ}) (fun h ↦ sum_mvstatProb_singleton L P h)
  let truncated := alg.transcriptLaw (truncKernel 𝒟₀ D D' κ)
    (fun h ℓ ↦ by dsimp only [truncKernel]; split_ifs <;> apply mvstatProb_nonneg)
    (fun h ↦ by dsimp only [truncKernel]; split_ifs <;> apply sum_mvstatProb_singleton)
  let accept := {y | alg.eval y = true}
  let bad := {y | alg.hitsBad 𝒟₀ D D' κ y = true}
  have hBC := DetOneMStatAlg.bhattacharyya_ge (K₁ := truncKernel 𝒟₀ D D' κ)
    (c := 1 - (1 / 2 : ℝ) * (L : ℝ) * κ ^ 2)
    (fun h ℓ ↦ by dsimp only [truncKernel]; split_ifs <;> apply mvstatProb_nonneg)
    (fun h ℓ ↦ mvstatProb_nonneg L D h {ℓ}) (sub_nonneg.mpr hsmall)
    (fun h ↦ single_step_bhattacharyya_ge hD' hsupp h) alg
  have hbern : 1 - (m : ℝ) * ((1 / 2 : ℝ) * (L : ℝ) * κ ^ 2) ≤
      (1 - (1 / 2 : ℝ) * (L : ℝ) * κ ^ 2) ^ m := by
    simpa [sub_eq_add_neg, mul_neg] using
      one_add_mul_le_pow (a := -((1 / 2 : ℝ) * (L : ℝ) * κ ^ 2)) (by linarith) m
  have htv : dist truncated (law D) ≤ Real.sqrt ((m : ℝ) * L * κ ^ 2) := by
    refine (dist_le_sqrt_two_mul_hellingerDist truncated (law D)).trans ?_
    rw [hellingerDist_eq_sqrt_one_sub_bhattacharyya,
      ← Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), bhattacharyya_eq_sum]
    apply Real.sqrt_le_sqrt
    simp only [truncated, law, DetOneMStatAlg.transcriptLaw, ofRealWeights_toReal]
    linarith only [hBC, hbern]
  have hclose : CloseTo truncated (law D') (truncated.toOuterMeasure bad) := by
    apply CloseTo.of_le_off_event
    intro y hy
    simp only [truncated, law, DetOneMStatAlg.transcriptLaw, ofRealWeights_apply]
    rw [DetOneMStatAlg.transcriptProb_eq_of_not_hitsBad 𝒟₀ D D' κ alg y hy]
  rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top truncated bad)] at hclose
  rw [alg.acceptProb_eq_toOuterMeasure D', alg.acceptProb_eq_toOuterMeasure D]
  refine (abs_sub_le _ (truncated.toOuterMeasure accept).toReal _).trans ?_
  have hacc := (abs_toOuterMeasure_toReal_sub_le_dist truncated (law D) accept).trans htv
  have hbad := (le_abs_self _).trans
    ((abs_toOuterMeasure_toReal_sub_le_dist truncated (law D) bad).trans htv)
  have hbad_eq : ((law D).toOuterMeasure bad).toReal = alg.hitsBadProb 𝒟₀ D D' κ := by
    simp only [law, bad, DetOneMStatAlg.transcriptLaw, DetOneMStatAlg.hitsBadProb,
      toOuterMeasure_apply_toReal, Set.mem_ofPred_eq, ofRealWeights_toReal]
  linarith only [hacc, hbad, hbad_eq, hclose.symm.abs_toReal_sub_le ENNReal.toReal_nonneg accept]

/-- Per-tree average distinguishing advantage bound for `1-MSTAT(L)`:
$$\frac{1}{|\mathcal{D}_0|} \sum_{D' \in \mathcal{D}_0}
  \bigl|\mathrm{acceptProb}_{D'}(\mathrm{alg}) - \mathrm{acceptProb}_D(\mathrm{alg})\bigr|
  \le \frac{m L}{d} + 2\sqrt{m L \kappa^2}.$$ -/
private theorem DetOneMStatAlg.avg_acceptProb_sub_le {X : Type*} [Fintype X] {L m : ℕ}
    {𝒟₀ : Finset (PMF X)} {D : PMF X} {κ : ℝ} {d : ℕ}
    (hκ : 0 ≤ κ) (hd1 : 1 ≤ d) (h𝒟₀ne : 𝒟₀.Nonempty)
    (hsd : ∀ 𝒟' : Finset (PMF X), 𝒟' ⊆ 𝒟₀ → 𝒟'.Nonempty →
      (𝒟₀.card : ℝ) / (d : ℝ) ≤ (𝒟'.card : ℝ) → discNorm 𝒟' D ≤ ENNReal.ofReal κ)
    (alg : DetOneMStatAlg X L m) :
    (∑ D' ∈ 𝒟₀, |alg.acceptProb D' - alg.acceptProb D|) / (𝒟₀.card : ℝ) ≤
      (m : ℝ) * (L : ℝ) / (d : ℝ) + 2 * Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) := by
  classical
  have hsupp : ∀ D' ∈ 𝒟₀, D'.support ⊆ D.support :=
    support_subset_of_discNorm_le_ofReal <|
      hsd 𝒟₀ Finset.Subset.rfl h𝒟₀ne (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hd1))
  have hD0pos : (0 : ℝ) < (𝒟₀.card : ℝ) := Nat.cast_pos.mpr h𝒟₀ne.card_pos
  by_cases hm0 : m = 0
  · subst hm0; cases alg; simp [DetOneMStatAlg.acceptProb]
  by_cases hsmall : (1 / 2 : ℝ) * (L : ℝ) * κ ^ 2 ≤ 1
  · have havg := div_le_div_of_nonneg_right (Finset.sum_le_sum fun D' hD' ↦
      alg.abs_acceptProb_sub_le_of_small hD' (hsupp D' hD') hsmall) hD0pos.le
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, add_div,
      mul_div_cancel_left₀ _ hD0pos.ne'] at havg
    exact havg.trans (add_le_add (DetOneMStatAlg.avg_hitsBad_prob_le hκ hd1 h𝒟₀ne hsd alg) le_rfl)
  · have hbig : 1 < (m : ℝ) * (L : ℝ) * κ ^ 2 := by
      have hgt : 1 < (1 / 2 : ℝ) * (L : ℝ) * κ ^ 2 := lt_of_not_ge hsmall
      cast_nlinarith [Nat.pos_of_ne_zero hm0]
    have hsqrt_gt1 : 1 ≤ Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) := Real.one_le_sqrt.mpr hbig.le
    have hle1 : (∑ D' ∈ 𝒟₀, |alg.acceptProb D' - alg.acceptProb D|) / (𝒟₀.card : ℝ) ≤ 1 := by
      rw [div_le_one hD0pos]
      have hprob01 (P : PMF X) : 0 ≤ alg.acceptProb P ∧ alg.acceptProb P ≤ 1 := by
        rw [alg.acceptProb_eq_toOuterMeasure P]
        exact ⟨ENNReal.toReal_nonneg,
          ENNReal.toReal_le_of_le_ofReal zero_le_one
            (ENNReal.ofReal_one.symm ▸ PMF.toOuterMeasure_le_one _ _)⟩
      calc ∑ D' ∈ 𝒟₀, |alg.acceptProb D' - alg.acceptProb D|
          ≤ ∑ _D' ∈ 𝒟₀, (1 : ℝ) := Finset.sum_le_sum fun D' _ ↦
            abs_le.mpr ⟨by linarith [(hprob01 D').1, (hprob01 D).2],
              by linarith [(hprob01 D').2, (hprob01 D).1]⟩
        _ = (𝒟₀.card : ℝ) := by simp
    have hnn : 0 ≤ (m : ℝ) * (L : ℝ) / (d : ℝ) := by positivity
    linarith

/-- **Distributional `1-MSTAT(L)` query lower bound from statistical dimension**:
if $\mathrm{SDN}(\mathcal{B}(\mathcal{D}, D), \kappa) \ge d$ and $\kappa > 0$, then any
randomized $m$-query `1-MSTAT(L)` algorithm distinguishing $D$ from $\mathcal{D}$ with success
probability at least $2/3$ satisfies $m \cdot L \ge \min(d, 1/\kappa^2) / 144$. -/
theorem oneMStat_query_lower_bound_of_statDim {X : Type*} [Fintype X] {L m d : ℕ}
    {𝒟 : Set (PMF X)} {D : PMF X} {κ : ℝ} (hκ : 0 < κ)
    (hsd : HasStatDimAtLeast 𝒟 D κ d)
    {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (A : Ω → DetOneMStatAlg X L m)
    (href : (2 / 3 : ℝ) ≤ ∑ ω : Ω, (μ ω).toReal * (1 - (A ω).acceptProb D))
    (hplanted : ∀ D' ∈ 𝒟, (2 / 3 : ℝ) ≤ ∑ ω : Ω, (μ ω).toReal * (A ω).acceptProb D') :
    min (d : ℝ) (1 / κ ^ 2) / 144 ≤ (m : ℝ) * (L : ℝ) := by
  obtain ⟨hκ0, hd1, 𝒟₀, h𝒟₀sub, h𝒟₀ne, h𝒟₀bound⟩ := hsd
  have hD0pos : (0 : ℝ) < (𝒟₀.card : ℝ) := Nat.cast_pos.mpr h𝒟₀ne.card_pos
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have href_acc : PMF.expect μ (fun ω ↦ (A ω).acceptProb D) ≤ 1 / 3 := by
    have hsum1 : PMF.expect μ (fun ω ↦ 1 - (A ω).acceptProb D) =
        1 - PMF.expect μ (fun ω ↦ (A ω).acceptProb D) := by rw [PMF.expect_sub, PMF.expect_const]
    linarith [show (2 / 3 : ℝ) ≤ PMF.expect μ (fun ω ↦ 1 - (A ω).acceptProb D) from href]
  have hdiff_ge : (1 / 3 : ℝ) ≤
      (∑ D' ∈ 𝒟₀, PMF.expect μ (fun ω ↦ (A ω).acceptProb D' - (A ω).acceptProb D)) /
        (𝒟₀.card : ℝ) := by
    rw [le_div_iff₀ hD0pos, ← mul_comm (𝒟₀.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun D' hD' ↦ ?_
    rw [PMF.expect_sub]
    linarith [show (2 / 3 : ℝ) ≤ PMF.expect μ (fun ω ↦ (A ω).acceptProb D') from
      hplanted D' (h𝒟₀sub hD')]
  have hdiff_le :
      (∑ D' ∈ 𝒟₀, PMF.expect μ (fun ω ↦ (A ω).acceptProb D' - (A ω).acceptProb D)) /
        (𝒟₀.card : ℝ) ≤
      (m : ℝ) * (L : ℝ) / (d : ℝ) + 2 * Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) := by
    calc _ ≤ (∑ D' ∈ 𝒟₀, PMF.expect μ (fun ω ↦ |(A ω).acceptProb D' - (A ω).acceptProb D|)) /
            (𝒟₀.card : ℝ) := div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun D' _ ↦ Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_left (le_abs_self _) ENNReal.toReal_nonneg) hD0pos.le
      _ = PMF.expect μ (fun ω ↦
            (∑ D' ∈ 𝒟₀, |(A ω).acceptProb D' - (A ω).acceptProb D|) / (𝒟₀.card : ℝ)) := by
          simp only [PMF.expect]
          rw [Finset.sum_comm, Finset.sum_div]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, mul_div_assoc]
      _ ≤ _ := PMF.sum_toReal_mul_le_of_support μ fun ω _ ↦
          DetOneMStatAlg.avg_acceptProb_sub_le hκ0 hd1 h𝒟₀ne h𝒟₀bound (A ω)
  have hadv := hdiff_ge.trans hdiff_le
  by_contra hlt; push Not at hlt
  have h1 : (m : ℝ) * (L : ℝ) / (d : ℝ) < 1 / 144 := (div_lt_iff₀ hdpos).mpr <| by
    linarith [hlt.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))]
  have hprod : (m : ℝ) * (L : ℝ) * κ ^ 2 < 1 / 144 := by
    have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
    have h2 := mul_lt_mul_of_pos_right
      (hlt.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))) hκ2
    have hsimp : 1 / κ ^ 2 / 144 * κ ^ 2 = 1 / 144 := by field_simp [hκ2.ne']
    linarith
  have hterm2 : Real.sqrt ((m : ℝ) * (L : ℝ) * κ ^ 2) < 1 / 12 := by
    have h12 : Real.sqrt (1 / 144 : ℝ) = 1 / 12 := by
      rw [show (1 / 144 : ℝ) = (1 / 12) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith [Real.sqrt_lt_sqrt (by positivity) hprod]
  linarith

end Cslib.MachineLearning.StatisticalQuery
