/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Evolutionary.Basic
import CslibFrontier.GameTheory.Evolutionary.CournotImitation
import CslibFrontier.GameTheory.Evolutionary.RoutingDynamics

/-!
# Evolutionarily stable strategies: model-boundary and cited exercise witnesses

Ordinary `module` client of `CslibFrontier.GameTheory.Evolutionary.Basic` exercising:
* Boundary `hawkDove 0 0`: no ESS exists (`0 < V` is necessary).
* Prisoner's Dilemma ([Suri2007], Exercise 29.1): pure Defect `![0, 1]` is the unique ESS.
* Rock–Paper–Scissors (witness for [Suri2007], Exercise 29.4): symmetric Nash equilibrium
  `![1 / 3, 1 / 3, 1 / 3]` and no ESS.
* Model boundaries: asymmetric game (`G.B ≠ G.Aᵀ`) where `IsESS` holds while `¬ IsNash`,
  empty strategy set (`Empty`, no ESS), and singleton strategy set (`Fin 1`, unique ESS).
* Vega-Redondo (1997) Cournot imitation (`CslibFrontier.GameTheory.Evolutionary.CournotImitation`):
  linear duopoly (`linDuopoly`, `n = 2`, `q^W = 3 ≠ 2 = q^CN`), relative-profit advantage,
  non-absorbing non-monomorphic dynamics, `mutCount = 1`, almost-sure absorption, and unique
  stochastic stability of `(3, 3)`.
* Rate-normalized `NonatomicCongestionGame.IsApproxEquilibrium`
  (`CslibFrontier.GameTheory.Evolutionary.RoutingDynamics`): non-unit traffic rates `r = 1 / 10`
  (positive Wardrop witness at `ε = 1 / 20` and `ε = 0` boundary) and `r = 100` (negative
  imbalanced-flow witness at `ε = 1 / 100`), plus zero-cost boundary witnesses (all-zero-latency
  Wardrop failure at `ε = 1 / 2` and signed-latency zero-cost flow passing at `ε = 3 / 4`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.Evolutionary

open Cslib.GameTheory Cslib.GameTheory.BimatrixGame Matrix

private theorem isMixedStrategy_fin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) :
    IsMixedStrategy ![a, b] :=
  isMixedStrategy_iff.2 ⟨fun i => by fin_cases i <;> simpa, by simpa [Fin.sum_univ_two] using h⟩

private theorem isMixedStrategy_fin3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 1) : IsMixedStrategy ![a, b, c] :=
  isMixedStrategy_iff.2 ⟨fun i => by fin_cases i <;> simpa,
    by simpa [Fin.sum_univ_three] using h⟩

/-- Boundary `V = C = 0`: `hawkDove 0 0` is the zero game and has no ESS (`0 < V` is necessary). -/
example : ¬ ∃ s, (hawkDove 0 0).IsESS s := by
  rw [exists_isESS_fin_two_iff]
  norm_num [hawkDove_A]

/-- Prisoner's Dilemma (Exercise 29.1): pure Defect `![0, 1]` is the unique ESS. -/
private def prisonersDilemma : BimatrixGame (Fin 2) (Fin 2) :=
  ⟨!![3, 0; 5, 1], !![3, 0; 5, 1]ᵀ⟩

example {s : Fin 2 → ℝ} : prisonersDilemma.IsESS s ↔ s = ![0, 1] := by
  rw [isESS_fin_two_iff]
  simp only [prisonersDilemma, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  constructor
  · rintro ⟨hs, ⟨-, h | ⟨h, -⟩⟩ | ⟨h0, -⟩ | ⟨-, h, -⟩⟩
    · linarith
    · linarith
    · have hsum := hs.sum_eq_one
      rw [Fin.sum_univ_two, h0, zero_add] at hsum
      ext i
      fin_cases i
      · exact h0
      · exact hsum
    · linarith
  · rintro rfl
    refine ⟨isMixedStrategy_fin2 le_rfl zero_le_one (by norm_num),
      Or.inr (Or.inl ⟨rfl, Or.inl (by norm_num)⟩)⟩

/-- Rock–Paper–Scissors (Exercise 29.4): symmetric Nash equilibrium with no ESS. -/
private def rps : BimatrixGame (Fin 3) (Fin 3) :=
  ⟨!![0, -1, 1; 1, 0, -1; -1, 1, 0], !![0, -1, 1; 1, 0, -1; -1, 1, 0]ᵀ⟩

private theorem rps_payoff₁_skew (x y : Fin 3 → ℝ) :
    rps.payoff₁ x y + rps.payoff₁ y x = 0 := by
  simp only [payoff₁_eq_dotProduct, rps, dotProduct, mulVec, Fin.sum_univ_three, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_two, cons_val_fin_one, tail_cons, vecHead]
  ring

private theorem rps_payoff₁_uniform_left (s : Fin 3 → ℝ) :
    rps.payoff₁ ![1 / 3, 1 / 3, 1 / 3] s = 0 := by
  simp only [payoff₁_eq_dotProduct, rps, dotProduct, mulVec, Fin.sum_univ_three, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_two, cons_val_fin_one, tail_cons, vecHead]
  ring

example : rps.IsNash ![1 / 3, 1 / 3, 1 / 3] ![1 / 3, 1 / 3, 1 / 3] ∧ ∀ s, ¬ rps.IsESS s := by
  have hmix := isMixedStrategy_fin3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1)
  refine ⟨?_, ?_⟩
  · refine isNash_iff.2
      ⟨isBestResponse₁_iff.2 ⟨hmix, fun i _ => isPureBestResponse₁_iff.2 fun i' => ?_⟩,
        isBestResponse₂_iff.2 ⟨hmix, fun j _ => isPureBestResponse₂_iff.2 fun j' => ?_⟩⟩
    · fin_cases i <;> fin_cases i' <;> norm_num [rps, mulVec, dotProduct, Fin.sum_univ_three]
    · fin_cases j <;> fin_cases j' <;> norm_num [rps, vecMul, dotProduct, Fin.sum_univ_three]
  · intro s h
    have hcond := (isESS_iff_forall_lt_or.1 h).2
    have hself : rps.payoff₁ s s = 0 := by linarith [rps_payoff₁_skew s s]
    have hlt : ∀ t, IsMixedStrategy t → t ≠ s → rps.payoff₁ t s < 0 := fun t ht hne => by
      rcases hcond t ht hne with h1 | ⟨h1, h2⟩
      · linarith
      · have hskew := rps_payoff₁_skew t s
        have hself_t : rps.payoff₁ t t = 0 := by linarith [rps_payoff₁_skew t t]
        linarith
    by_cases hs : s = ![1 / 3, 1 / 3, 1 / 3]
    · subst hs
      have hmix1 : IsMixedStrategy ![1, 0, 0] :=
        isMixedStrategy_fin3 zero_le_one le_rfl le_rfl (by norm_num)
      have hne : (![1, 0, 0] : Fin 3 → ℝ) ≠ ![1 / 3, 1 / 3, 1 / 3] := fun heq => by
        have h0 := congrFun heq 0
        norm_num at h0
      have h0 := hlt ![1, 0, 0] hmix1 hne
      have hzero : rps.payoff₁ ![1, 0, 0] ![1 / 3, 1 / 3, 1 / 3] = 0 := by
        linarith [rps_payoff₁_skew ![1, 0, 0] ![1 / 3, 1 / 3, 1 / 3],
          rps_payoff₁_uniform_left ![1, 0, 0]]
      linarith
    · have h0 := hlt ![1 / 3, 1 / 3, 1 / 3] hmix (Ne.symm hs)
      linarith [rps_payoff₁_uniform_left s]

/-- Asymmetric boundary (`G.B ≠ G.Aᵀ`): `![1, 0]` is an ESS yet not a Nash equilibrium. -/
private def asymGame : BimatrixGame (Fin 2) (Fin 2) :=
  ⟨!![2, 0; 0, 2], !![0, 1; 0, 0]⟩

example : asymGame.IsESS ![1, 0] ∧ ¬ asymGame.IsNash ![1, 0] ![1, 0] := by
  refine ⟨?_, ?_⟩
  · rw [isESS_fin_two_iff]
    refine ⟨isMixedStrategy_fin2 zero_le_one le_rfl (by norm_num), Or.inl ⟨rfl, Or.inl ?_⟩⟩
    norm_num [asymGame]
  · intro h
    have hbr := (isBestResponse₂_iff.1 (isNash_iff.1 h).2).2 0 (by norm_num)
    have h1 := (isPureBestResponse₂_iff.1 hbr) 1
    norm_num [asymGame, vecMul, dotProduct, Fin.sum_univ_two] at h1

/-- Degenerate strategy-set boundaries: `Empty` has no ESS; `Fin 1` has a unique ESS. -/
example (G : BimatrixGame Empty Empty) (s : Empty → ℝ) : ¬ G.IsESS s :=
  fun h => Empty.elim h.isMixedStrategy.exists_pos.choose

example (G : BimatrixGame (Fin 1) (Fin 1)) : G.IsESS (fun _ => 1) := by
  rw [isESS_iff_forall_lt_or]
  refine ⟨isMixedStrategy_iff.2 ⟨fun _ => zero_le_one, by simp⟩, fun t ht hne => ?_⟩
  exfalso
  apply hne
  ext i
  fin_cases i
  simpa using ht.sum_eq_one

section CournotImitation

open CournotOligopoly Cslib.Probability.MarkovChain Cslib.Probability.PMF Filter
open scoped Topology unitInterval

private noncomputable def duopolyGrid : Finset ℝ := {0, 1, 2, 3, 4}

private theorem duopolyGrid_nonempty : duopolyGrid.Nonempty := ⟨0, by simp [duopolyGrid]⟩

private theorem duopolyGrid_nonneg : ∀ q ∈ duopolyGrid, 0 ≤ q := by
  intro q hq
  simp only [duopolyGrid, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num

private noncomputable def linDuopoly : CournotOligopoly :=
  linearCournot 2 le_rfl duopolyGrid duopolyGrid_nonempty duopolyGrid_nonneg 8 1 2 one_pos

private theorem three_mem_duopolyGrid : (3 : ℝ) ∈ duopolyGrid := by simp [duopolyGrid]

private theorem two_mem_duopolyGrid : (2 : ℝ) ∈ duopolyGrid := by simp [duopolyGrid]

private theorem four_mem_duopolyGrid : (4 : ℝ) ∈ duopolyGrid := by simp [duopolyGrid]

private theorem linDuopoly_isWalrasian : linDuopoly.IsWalrasianOutput 3 := by
  have hmem : ((8 : ℝ) - 2) / (1 * ((2 : ℕ) : ℝ)) ∈ duopolyGrid := by
    rw [show ((8 : ℝ) - 2) / (1 * ((2 : ℕ) : ℝ)) = 3 by norm_num]
    exact three_mem_duopolyGrid
  have hW := isWalrasianOutput_linearCournot (n := 2) le_rfl duopolyGrid_nonempty
    duopolyGrid_nonneg (a := 8) (b := 1) (c := 2) one_pos hmem
  rw [show ((8 : ℝ) - 2) / (1 * ((2 : ℕ) : ℝ)) = 3 by norm_num] at hW
  exact hW

private theorem linDuopoly_isCournotNash : linDuopoly.IsSymmetricCournotNash 2 := by
  have hmem : ((8 : ℝ) - 2) / (1 * (((2 : ℕ) : ℝ) + 1)) ∈ duopolyGrid := by
    rw [show ((8 : ℝ) - 2) / (1 * (((2 : ℕ) : ℝ) + 1)) = 2 by norm_num]
    exact two_mem_duopolyGrid
  have hCN := isSymmetricCournotNash_linearCournot (n := 2) le_rfl duopolyGrid_nonempty
    duopolyGrid_nonneg (a := 8) (b := 1) (c := 2) one_pos hmem
  rw [show ((8 : ℝ) - 2) / (1 * (((2 : ℕ) : ℝ) + 1)) = 2 by norm_num] at hCN
  exact hCN

private theorem linDuopoly_s23_relProfit :
    let q3 : linDuopoly.Output := ⟨3, three_mem_duopolyGrid⟩
    let q2 : linDuopoly.Output := ⟨2, two_mem_duopolyGrid⟩
    let s23 : linDuopoly.State := ![q3, q2]
    linDuopoly.profit s23 (1 : Fin 2) < linDuopoly.profit s23 (0 : Fin 2) := by
  intro q3 q2 s23
  refine linDuopoly.profit_lt_walrasian_of_two_output linDuopoly_isWalrasian (q := 2)
    (by norm_num) ?_ (i₀ := (0 : Fin 2)) (j₀ := (1 : Fin 2)) rfl rfl
  intro i
  change Fin 2 at i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- In `linDuopoly` (`P(Q) = 8 - Q`, `C(q) = 2 q`, `Γ = {0, 1, 2, 3, 4}`), `q^W = 3` is Walrasian,
`q^CN = 2` is symmetric Cournot–Nash, `q^CN < q^W`, and at `(3, 4)` the Walrasian firm earns
strictly higher profit than its competitor. -/
example :
    let q3 : linDuopoly.Output := ⟨3, three_mem_duopolyGrid⟩
    let q4 : linDuopoly.Output := ⟨4, four_mem_duopolyGrid⟩
    let s43 : linDuopoly.State := ![q3, q4]
    linDuopoly.IsWalrasianOutput 3 ∧
      linDuopoly.IsSymmetricCournotNash 2 ∧
      (2 : ℝ) < 3 ∧
      linDuopoly.profit s43 (1 : Fin 2) < linDuopoly.profit s43 (0 : Fin 2) := by
  intro q3 q4 s43
  have hsep : (2 : ℝ) < 3 := by
    calc (2 : ℝ) = ((8 : ℝ) - 2) / (1 * (((2 : ℕ) : ℝ) + 1)) := by norm_num
      _ < ((8 : ℝ) - 2) / (1 * ((2 : ℕ) : ℝ)) :=
          walrasian_ne_cournotNash_linear (n := 2) (by decide) (a := 8) (b := 1) (c := 2)
            (by norm_num) one_pos
      _ = 3 := by norm_num
  refine ⟨linDuopoly_isWalrasian, linDuopoly_isCournotNash, hsep, ?_⟩
  refine linDuopoly.profit_lt_walrasian_of_two_output linDuopoly_isWalrasian (q := 4)
    (by norm_num) ?_ (i₀ := (0 : Fin 2)) (j₀ := (1 : Fin 2)) rfl rfl
  intro i
  change Fin 2 at i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Non-monomorphic dynamics and Vega-Redondo selection in `linDuopoly`: `(3, 2)` is not
absorbing, transitions in one unperturbed step to `(3, 3)` with positive probability, yields
`mutCount (3, 3) (3, 2) = 1`, converges to monomorphic states with probability `1`, and `(3, 3)` is
the unique stochastically stable state under the unique family of stationary distributions. -/
example :
    let q3 : linDuopoly.Output := ⟨3, three_mem_duopolyGrid⟩
    let q2 : linDuopoly.Output := ⟨2, two_mem_duopolyGrid⟩
    let w : linDuopoly.State := linDuopoly.monomorphic q3
    let c : linDuopoly.State := linDuopoly.monomorphic q2
    let s23 : linDuopoly.State := ![q3, q2]
    (linDuopoly.unperturbedChain (1 / 2) (by norm_num) (by norm_num) s23 ≠ PMF.pure s23) ∧
      (linDuopoly.unperturbedChain (1 / 2) (by norm_num) (by norm_num) s23 w ≠ 0) ∧
      linDuopoly.mutCount w s23 = 1 ∧
      Tendsto (fun t : ℕ =>
        ((linDuopoly.unperturbedChain (1 / 2) (by norm_num) (by norm_num) ^ t) s23).toOuterMeasure
          {s' | linDuopoly.IsMonomorphic s'}) atTop (𝓝 1) ∧
      (∃ π : ℝ → PMF linDuopoly.State,
        (∀ ε ∈ Set.Ioo 0 1,
          (linDuopoly.perturbedChain (1 / 2) (by norm_num) (by norm_num) ε).IsStationary (π ε) ∧
          ∀ μ : PMF linDuopoly.State,
            (linDuopoly.perturbedChain (1 / 2) (by norm_num) (by norm_num) ε).IsStationary μ →
              μ = π ε) ∧
        Tendsto (fun ε => (π ε w).toReal) (𝓝[>] 0) (𝓝 1) ∧
        IsStochasticallyStable π w ∧
        ¬ IsStochasticallyStable π c) := by
  classical
  intro q3 q2 w c s23
  refine ⟨?_, ?_, ?_,
    linDuopoly.tendsto_unperturbedChain_monomorphic (1 / 2) (by norm_num) (by norm_num) s23, ?_⟩
  · intro h
    rw [linDuopoly.unperturbedChain_eq_pure_iff] at h
    rcases h with ⟨q, hq⟩
    have h0 : (3 : ℝ) = (q : ℝ) := congrArg (fun f => (f (0 : Fin 2) : ℝ)) hq
    have h1 : (2 : ℝ) = (q : ℝ) := congrArg (fun f => (f (1 : Fin 2) : ℝ)) hq
    linarith
  · rw [linDuopoly.unperturbedChain_apply_ne_zero_iff]
    obtain ⟨j, hj⟩ := linDuopoly.bestFirms_nonempty s23
    have hj0 : j = (0 : Fin 2) := by
      change Fin 2 at j
      fin_cases j
      · rfl
      · have hlt : linDuopoly.profit s23 (1 : Fin 2) < linDuopoly.profit s23 (0 : Fin 2) :=
          linDuopoly_s23_relProfit
        have hj_max : linDuopoly.profit s23 (1 : Fin 2) = linDuopoly.maxProfit s23 :=
          (linDuopoly.mem_bestFirms_iff s23 (1 : Fin 2)).1 hj
        have h0_le : linDuopoly.profit s23 (0 : Fin 2) ≤ linDuopoly.maxProfit s23 :=
          linDuopoly.profit_le_maxProfit s23 (0 : Fin 2)
        linarith
    intro i
    exact Or.inr ⟨(0 : Fin 2), hj0 ▸ hj, rfl⟩
  · rw [linDuopoly.mutCount_monomorphic]
    change (Finset.univ.filter fun i : Fin 2 => s23 i ≠ q3).card = 1
    have hfilt : (Finset.univ.filter fun i : Fin 2 => s23 i ≠ q3) = {(1 : Fin 2)} := by
      ext i
      fin_cases i
      · simp [s23]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ne_eq]
        refine ⟨fun _ => rfl, fun _ h => ?_⟩
        have hv : (2 : ℝ) = 3 := congrArg Subtype.val h
        norm_num at hv
    rw [hfilt, Finset.card_singleton]
  · obtain ⟨π, hstat, htend, hiff⟩ := linDuopoly.exists_unique_stationary_vegaRedondo
      linDuopoly_isWalrasian (1 / 2) (by norm_num) (by norm_num)
    refine ⟨π, hstat, htend, (hiff w).2 rfl, fun hc => ?_⟩
    have h0 : (2 : ℝ) = 3 := congrArg (fun f => (f (0 : Fin 2) : ℝ)) ((hiff c).1 hc)
    norm_num at h0

end CournotImitation

/-! ### Rate-normalized approximate equilibria (`RoutingDynamics`) -/

section RoutingDynamics

/-- Single-commodity two-path routing game with constant unit latencies and rate `1 / 10`. -/
private noncomputable def smallRateRouting : NonatomicCongestionGame Unit (Fin 2) (Fin 2) where
  commodity _ := ()
  resources p := {p}
  rate _ := 1 / 10
  latency _ _ := 1

/-- Single-commodity two-path routing game with rate `100` and constant latencies `1` and `50`. -/
private def largeRateRouting : NonatomicCongestionGame Unit (Fin 2) (Fin 2) where
  commodity _ := ()
  resources p := {p}
  rate _ := 100
  latency e _ := if e = 0 then 1 else 50

/-- At `rate = 1 / 10`, the equal-split Wardrop flow `![1 / 20, 1 / 20]` satisfies
`IsApproxEquilibrium (1 / 20)` via rate normalization, and fails `IsApproxEquilibrium 0` because
Definition 29.11 uses a non-strict latency threshold. -/
example :
    smallRateRouting.IsWardrop ![1 / 20, 1 / 20] ∧
      smallRateRouting.IsApproxEquilibrium (1 / 20) ![1 / 20, 1 / 20] ∧
      ¬ smallRateRouting.IsApproxEquilibrium 0 ![1 / 20, 1 / 20] := by
  have hfeas : smallRateRouting.IsFeasible ![1 / 20, 1 / 20] := by
    refine ⟨fun p => by fin_cases p <;> norm_num, fun _ => ?_⟩
    simp only [smallRateRouting, Finset.filter_true, Fin.sum_univ_two, cons_val_zero, cons_val_one]
    norm_num
  have hlat : ∀ p, smallRateRouting.pathLatency ![1 / 20, 1 / 20] p = 1 := fun p => by
    simp only [NonatomicCongestionGame.pathLatency, smallRateRouting, Finset.sum_singleton]
  have hward : smallRateRouting.IsWardrop ![1 / 20, 1 / 20] :=
    ⟨hfeas, fun p q _ _ => by simp only [hlat, le_rfl]⟩
  have hcost : smallRateRouting.cost ![1 / 20, 1 / 20] = 1 / 10 := by
    simp only [NonatomicCongestionGame.cost, hlat, mul_one, Fin.sum_univ_two, cons_val_zero,
      cons_val_one]
    norm_num
  have hrate : smallRateRouting.rate () = 1 / 10 := rfl
  refine ⟨hward, hward.isApproxEquilibrium (by linarith) (by norm_num), ?_⟩
  rintro ⟨-, hsum⟩
  have hfilt : (Finset.univ.filter fun p : Fin 2 =>
      (1 + (0 : ℝ)) * smallRateRouting.cost ![1 / 20, 1 / 20] ≤
        smallRateRouting.rate () * smallRateRouting.pathLatency ![1 / 20, 1 / 20] p) =
      Finset.univ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [hcost, hrate, hlat]
    norm_num
  rw [hfilt, Fin.sum_univ_two, hrate] at hsum
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one] at hsum
  norm_num at hsum

/-- At `rate = 100`, the imbalanced flow `![50, 50]` has average latency `25.5` while half the flow
uses a path of latency `50 > (1 + 1 / 100) * 25.5`, so it is feasible yet fails
`IsApproxEquilibrium (1 / 100)`. -/
example :
    largeRateRouting.IsFeasible ![50, 50] ∧
      ¬ largeRateRouting.IsApproxEquilibrium (1 / 100) ![50, 50] := by
  have hfeas : largeRateRouting.IsFeasible ![50, 50] := by
    refine ⟨fun p => by fin_cases p <;> norm_num, fun _ => ?_⟩
    simp only [largeRateRouting, Finset.filter_true, Fin.sum_univ_two, cons_val_zero, cons_val_one]
    norm_num
  refine ⟨hfeas, ?_⟩
  rintro ⟨-, hsum⟩
  have hlat0 : largeRateRouting.pathLatency ![50, 50] 0 = 1 := by
    simp only [NonatomicCongestionGame.pathLatency, largeRateRouting, Finset.sum_singleton,
      ↓reduceIte]
  have hlat1 : largeRateRouting.pathLatency ![50, 50] 1 = 50 := by
    simp only [NonatomicCongestionGame.pathLatency, largeRateRouting, Finset.sum_singleton,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
  have hcost : largeRateRouting.cost ![50, 50] = 2550 := by
    simp only [NonatomicCongestionGame.cost, Fin.sum_univ_two, hlat0, hlat1, cons_val_zero,
      cons_val_one]
    norm_num
  have hrate : largeRateRouting.rate () = 100 := rfl
  have hmem : (1 : Fin 2) ∈ Finset.univ.filter fun p : Fin 2 =>
      (1 + (1 / 100 : ℝ)) * largeRateRouting.cost ![50, 50] ≤
        largeRateRouting.rate () * largeRateRouting.pathLatency ![50, 50] p := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hcost, hrate, hlat1]
    norm_num
  have hle : (![50, 50] : Fin 2 → ℝ) 1 ≤
      ∑ p with (1 + (1 / 100 : ℝ)) * largeRateRouting.cost ![50, 50] ≤
        largeRateRouting.rate () * largeRateRouting.pathLatency ![50, 50] p,
        (![50, 50] : Fin 2 → ℝ) p :=
    Finset.single_le_sum (fun p _ => by fin_cases p <;> norm_num) hmem
  have hval : (![50, 50] : Fin 2 → ℝ) 1 = 50 := rfl
  have hbad := (hval ▸ hle).trans hsum
  rw [hrate] at hbad
  norm_num at hbad

/-- Single-commodity single-path routing game with constant latency `0` and unit rate. -/
private def zeroLatencyRouting : NonatomicCongestionGame Unit (Fin 1) (Fin 1) where
  commodity _ := ()
  resources p := {p}
  rate _ := 1
  latency _ _ := 0

/-- An all-zero-latency Wardrop flow of positive rate has `cost = 0` and fails
`IsApproxEquilibrium (1 / 2)`, showing `0 < G.cost x` is necessary in
`IsWardrop.isApproxEquilibrium`. -/
example :
    zeroLatencyRouting.IsWardrop (fun _ => 1) ∧
      zeroLatencyRouting.cost (fun _ => 1) = 0 ∧
      ¬ zeroLatencyRouting.IsApproxEquilibrium (1 / 2) (fun _ => 1) := by
  have hfeas : zeroLatencyRouting.IsFeasible (fun _ => 1) :=
    ⟨fun _ => zero_le_one, fun _ => by simp [zeroLatencyRouting]⟩
  refine ⟨⟨hfeas, fun _ _ _ _ => le_rfl⟩,
    by simp [NonatomicCongestionGame.cost, NonatomicCongestionGame.pathLatency, zeroLatencyRouting],
    ?_⟩
  rintro ⟨-, hsum⟩
  simp only [NonatomicCongestionGame.cost, NonatomicCongestionGame.pathLatency, zeroLatencyRouting,
    Finset.sum_singleton, mul_zero, Finset.sum_const_zero, Finset.univ_unique, Fin.default_eq_zero,
    Finset.filter_true_of_mem (fun _ _ => le_rfl), mul_one] at hsum
  norm_num at hsum

/-- Single-commodity two-path routing game with unit rate and signed constant latencies `-1` and
`1`. -/
private def signedZeroCostRouting : NonatomicCongestionGame Unit (Fin 2) (Fin 2) where
  commodity _ := ()
  resources p := {p}
  rate _ := 1
  latency e _ := if e = 0 then -1 else 1

/-- With signed latencies `-1` and `1`, the non-Wardrop flow `![1 / 2, 1 / 2]` has `cost = 0`, yet
only path `1` enters the filter, so it satisfies `IsApproxEquilibrium (3 / 4)`. -/
example :
    signedZeroCostRouting.cost ![1 / 2, 1 / 2] = 0 ∧
      signedZeroCostRouting.IsApproxEquilibrium (3 / 4) ![1 / 2, 1 / 2] := by
  have hfeas : signedZeroCostRouting.IsFeasible ![1 / 2, 1 / 2] := by
    refine ⟨fun p => by fin_cases p <;> norm_num, fun _ => ?_⟩
    simp only [signedZeroCostRouting, Finset.filter_true, Fin.sum_univ_two, cons_val_zero,
      cons_val_one]
    norm_num
  have hlat0 : signedZeroCostRouting.pathLatency ![1 / 2, 1 / 2] 0 = -1 := by
    simp only [NonatomicCongestionGame.pathLatency, signedZeroCostRouting, Finset.sum_singleton,
      ↓reduceIte]
  have hlat1 : signedZeroCostRouting.pathLatency ![1 / 2, 1 / 2] 1 = 1 := by
    simp only [NonatomicCongestionGame.pathLatency, signedZeroCostRouting, Finset.sum_singleton,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
  have hcost : signedZeroCostRouting.cost ![1 / 2, 1 / 2] = 0 := by
    simp only [NonatomicCongestionGame.cost, Fin.sum_univ_two, hlat0, hlat1, cons_val_zero,
      cons_val_one]
    norm_num
  have hrate : signedZeroCostRouting.rate () = 1 := rfl
  refine ⟨hcost, hfeas, ?_⟩
  have hfilt : (Finset.univ.filter fun p : Fin 2 =>
      (1 + (3 / 4 : ℝ)) * signedZeroCostRouting.cost ![1 / 2, 1 / 2] ≤
        signedZeroCostRouting.rate () * signedZeroCostRouting.pathLatency ![1 / 2, 1 / 2] p) =
      {(1 : Fin 2)} := by
    ext p
    fin_cases p
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hcost, hrate,
        Fin.zero_eta, hlat0]
      norm_num
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hcost, hrate,
        Fin.mk_one, hlat1]
      norm_num
  rw [hfilt, Finset.sum_singleton, hrate]
  simp only [cons_val_one, cons_val_fin_one]
  norm_num

end RoutingDynamics

end CslibFrontierTests.GameTheory.Evolutionary
