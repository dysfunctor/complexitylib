/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Probability.MarkovChain.Conductance
import CslibFrontier.Probability.MarkovChain.RandomWalk
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Reversible Markov Conductance and Lawler–Sokal Cheeger

Concrete witnesses and model-boundary checks exercising
`CslibFrontier.Probability.MarkovChain.Conductance` and its graph random-walk bridge:

1. **Asymmetric weighted chain with holding self-loops (`weightedPath3` on `Fin 3`)**:
   edge weights `c(0, 1) = 1`, `c(1, 2) = 2` and vertex weights `w = (2, 4, 4)` (`W = 10`,
   stationary masses `(1 / 5, 2 / 5, 2 / 5)`). Exact conductance `Φ_* = 1 / 2` (cut ratios
   `1 / 2`, `3 / 4`, `1 / 2`), lazy conductance `1 / 4`, and Lawler–Sokal Cheeger bounds
   `1 / 8 < 1 - √(3 / 4) ≤ γ ≤ 1`.
2. **Zero-mass state boundary (`zeroMassChain` on `Fin 3`)**:
   stationary distribution `(1 / 2, 1 / 2, 0)` where state `2` has zero mass, verifying exact
   `Φ_* = 1`, `γ = 2 = 2 Φ_*` (tightness of `spectralGap_le_two_mul_conductance`), and
   `exists_sweep_cut_le` without `[∀ x, π x ≠ 0]`.
3. **Point-mass boundary on a nontrivial state space**:
   `PMF.pure (0 : Fin 3)` has singleton support, so both `conductance` and `spectralGap` vanish
   even though `Fin 3` is `Nontrivial`.
4. **Graph random-walk bridge**:
   concrete numerical values of `spectralGap_randomWalk` and `conductance_randomWalk` on `K₂`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MarkovChainConductance

open Finset Cslib Cslib.Probability Cslib.Probability.MarkovChain
open scoped BigOperators ENNReal

/-! ### 1. Asymmetric weighted 3-state chain with holding self-loops -/

private def path3Edge : Fin 3 → Fin 3 → ℝ
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 2 => 2
  | 2, 1 => 2
  | _, _ => 0

private def path3Weight : Fin 3 → ℝ
  | 0 => 2
  | 1 => 4
  | 2 => 4

private theorem path3Edge_nonneg (x y : Fin 3) : 0 ≤ path3Edge x y := by
  fin_cases x <;> fin_cases y <;> simp [path3Edge]

private theorem path3Edge_symm (x y : Fin 3) : path3Edge x y = path3Edge y x := by
  fin_cases x <;> fin_cases y <;> rfl

private theorem path3_sum_le (x : Fin 3) : ∑ y : Fin 3, path3Edge x y ≤ path3Weight x := by
  fin_cases x <;> simp [Fin.sum_univ_three, path3Edge, path3Weight] <;> norm_num

private theorem path3_total_eq : ∑ x : Fin 3, path3Weight x = 10 := by
  simp [Fin.sum_univ_three, path3Weight]
  norm_num

private theorem path3_total_pos : 0 < ∑ x : Fin 3, path3Weight x := by
  rw [path3_total_eq]
  norm_num

private noncomputable def weightedPath3 : MarkovChain (Fin 3) :=
  ofSymmetricWeights path3Edge path3Weight path3Edge_nonneg path3_sum_le

private noncomputable def weightedPath3Stat : PMF (Fin 3) :=
  stationaryOfWeights path3Weight
    (fun x => (sum_nonneg fun y _ => path3Edge_nonneg x y).trans (path3_sum_le x))
    path3_total_pos

private theorem isReversible_weightedPath3 :
    weightedPath3.IsReversible weightedPath3Stat :=
  isReversible_ofSymmetricWeights path3Edge path3Weight path3Edge_nonneg path3Edge_symm
    path3_sum_le path3_total_pos

private theorem weightedPath3Stat_toReal :
    (weightedPath3Stat 0).toReal = 1 / 5 ∧
      (weightedPath3Stat 1).toReal = 2 / 5 ∧
      (weightedPath3Stat 2).toReal = 2 / 5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [weightedPath3Stat, stationaryOfWeights_apply_toReal, path3_total_eq]
      norm_num [path3Weight]

private theorem weightedPath3_edgeFlow_zero :
    weightedPath3.edgeFlow weightedPath3Stat {0} ({0} : Finset (Fin 3))ᶜ = 1 / 10 := by
  rw [weightedPath3, weightedPath3Stat,
    edgeFlow_ofSymmetricWeights_of_disjoint _ _ _ _ _ disjoint_compl_right, path3_total_eq]
  have hcompl : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
  rw [hcompl, sum_singleton, sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  norm_num [path3Edge]

private theorem weightedPath3_conductance :
    weightedPath3.conductance weightedPath3Stat = 1 / 2 := by
  have hnt : weightedPath3Stat.support.Nontrivial := by
    refine ⟨0, ?_, 1, ?_, by decide⟩ <;>
      · rw [PMF.mem_support_iff, weightedPath3Stat, stationaryOfWeights_ne_zero_iff]
        norm_num [path3Weight]
  refine le_antisymm ?_ ?_
  · have hmass : ∑ x ∈ ({0} : Finset (Fin 3)), (weightedPath3Stat x).toReal = 1 / 5 := by
      rw [sum_singleton, weightedPath3Stat_toReal.1]
    have hmul := weightedPath3.conductance_mul_le weightedPath3Stat (A := {0}) (by linarith)
    rw [hmass, weightedPath3_edgeFlow_zero] at hmul
    linarith
  · refine (weightedPath3.le_conductance_iff hnt).2 fun A hpos hhalf => ?_
    have hmass : ∑ x ∈ A, (weightedPath3Stat x).toReal = (∑ x ∈ A, path3Weight x) / 10 := by
      rw [sum_div]
      refine sum_congr rfl fun x _ => ?_
      rw [weightedPath3Stat, stationaryOfWeights_apply_toReal, path3_total_eq]
    rw [hmass] at hpos hhalf ⊢
    rw [weightedPath3, weightedPath3Stat,
      edgeFlow_ofSymmetricWeights_of_disjoint _ _ _ _ _ disjoint_compl_right, path3_total_eq]
    -- Enumerate all 8 subsets of `Fin 3` by membership of `0, 1, 2`.
    have hsplit_w : ∑ x ∈ A, path3Weight x =
        (if (0 : Fin 3) ∈ A then path3Weight 0 else 0) +
        (if (1 : Fin 3) ∈ A then path3Weight 1 else 0) +
        (if (2 : Fin 3) ∈ A then path3Weight 2 else 0) := by
      nth_rw 1 [← univ_inter A]
      rw [← sum_ite_mem univ A, Fin.sum_univ_three]
    have hsplit_c : ∑ x ∈ A, ∑ y ∈ Aᶜ, path3Edge x y =
        ∑ x : Fin 3, ∑ y : Fin 3, if x ∈ A ∧ y ∉ A then path3Edge x y else 0 := by
      nth_rw 1 [← univ_inter A]
      rw [← sum_ite_mem univ A]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ A
      · rw [ite_eq_left hx]
        nth_rw 1 [← univ_inter Aᶜ]
        rw [← sum_ite_mem univ Aᶜ]
        refine sum_congr rfl fun y _ => by simp [hx]
      · simp [hx]
    rw [hsplit_c, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, path3Edge]
    rw [hsplit_w] at hpos hhalf ⊢
    by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
      by_cases h2 : (2 : Fin 3) ∈ A <;>
      simp only [h0, h1, h2, path3Weight, ↓reduceIte, not_true_eq_false, not_false_eq_true,
        and_true, and_false] at hpos hhalf ⊢ <;>
      linarith

/-- Exact conductance, lazy conductance, and strict/strengthened Lawler–Sokal Cheeger bounds on
the asymmetric weighted chain `weightedPath3`. -/
example :
    weightedPath3.conductance weightedPath3Stat = 1 / 2 ∧
      weightedPath3.lazy.conductance weightedPath3Stat = 1 / 4 ∧
      1 / 8 < weightedPath3.spectralGap weightedPath3Stat ∧
      1 - Real.sqrt (3 / 4) ≤ weightedPath3.spectralGap weightedPath3Stat ∧
      weightedPath3.spectralGap weightedPath3Stat ≤ 1 := by
  have hΦ := weightedPath3_conductance
  have hlazy : weightedPath3.lazy.conductance weightedPath3Stat = 1 / 4 := by
    rw [conductance_lazy, hΦ]; norm_num
  have hlt := isReversible_weightedPath3.conductance_sq_div_two_lt_spectralGap (by linarith)
  have hstr := isReversible_weightedPath3.one_sub_sqrt_one_sub_conductance_sq_le_spectralGap
  have hub := isReversible_weightedPath3.spectralGap_le_two_mul_conductance
  rw [hΦ] at hlt hstr hub
  refine ⟨hΦ, hlazy, by linarith, ?_, by linarith⟩
  convert hstr using 2
  norm_num

/-! ### 2. Zero-mass isolated-state boundary (`π = (1 / 2, 1 / 2, 0)`) -/

private def isoEdge : Fin 3 → Fin 3 → ℝ
  | 0, 1 => 1
  | 1, 0 => 1
  | _, _ => 0

private def isoWeight : Fin 3 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => 0

private theorem isoEdge_nonneg (x y : Fin 3) : 0 ≤ isoEdge x y := by
  fin_cases x <;> fin_cases y <;> simp [isoEdge]

private theorem isoEdge_symm (x y : Fin 3) : isoEdge x y = isoEdge y x := by
  fin_cases x <;> fin_cases y <;> rfl

private theorem iso_sum_le (x : Fin 3) : ∑ y : Fin 3, isoEdge x y ≤ isoWeight x := by
  fin_cases x <;> simp [Fin.sum_univ_three, isoEdge, isoWeight]

private theorem iso_total_eq : ∑ x : Fin 3, isoWeight x = 2 := by
  simp [Fin.sum_univ_three, isoWeight]
  norm_num

private theorem iso_total_pos : 0 < ∑ x : Fin 3, isoWeight x := by
  rw [iso_total_eq]
  norm_num

private noncomputable def zeroMassChain : MarkovChain (Fin 3) :=
  ofSymmetricWeights isoEdge isoWeight isoEdge_nonneg iso_sum_le

private noncomputable def zeroMassStat : PMF (Fin 3) :=
  stationaryOfWeights isoWeight
    (fun x => (sum_nonneg fun y _ => isoEdge_nonneg x y).trans (iso_sum_le x))
    iso_total_pos

private theorem isReversible_zeroMass : zeroMassChain.IsReversible zeroMassStat :=
  isReversible_ofSymmetricWeights isoEdge isoWeight isoEdge_nonneg isoEdge_symm
    iso_sum_le iso_total_pos

private theorem zeroMassStat_two : zeroMassStat 2 = 0 := by
  have h := (stationaryOfWeights_ne_zero_iff isoWeight
    (fun x => (sum_nonneg fun y _ => isoEdge_nonneg x y).trans (iso_sum_le x))
    iso_total_pos 2).not.2 (by simp [isoWeight])
  exact not_not.1 h

private theorem zeroMassStat_toReal :
    (zeroMassStat 0).toReal = 1 / 2 ∧
      (zeroMassStat 1).toReal = 1 / 2 ∧
      (zeroMassStat 2).toReal = 0 := by
  refine ⟨?_, ?_, by rw [zeroMassStat_two, ENNReal.toReal_zero]⟩ <;>
    · rw [zeroMassStat, stationaryOfWeights_apply_toReal, iso_total_eq]
      norm_num [isoWeight]

/-- With zero stationary mass on state `2`, `zeroMassChain` still satisfies tight Cheeger bounds
`Φ_* = 1` and `γ = 2 = 2 Φ_*` without requiring `[∀ x, π x ≠ 0]`. -/
example :
    zeroMassStat 2 = 0 ∧
      zeroMassChain.conductance zeroMassStat = 1 ∧
      zeroMassChain.spectralGap zeroMassStat = 2 := by
  obtain ⟨hπ0, hπ1, hπ2_tr⟩ := zeroMassStat_toReal
  have hπ2 : zeroMassStat 2 = 0 := zeroMassStat_two
  have hnt : zeroMassStat.support.Nontrivial := by
    refine ⟨0, ?_, 1, ?_, by decide⟩ <;>
      · rw [PMF.mem_support_iff, zeroMassStat, stationaryOfWeights_ne_zero_iff]
        norm_num [isoWeight]
  have hΦ : zeroMassChain.conductance zeroMassStat = 1 := by
    refine le_antisymm (zeroMassChain.conductance_le_one zeroMassStat) ?_
    refine (zeroMassChain.le_conductance_iff hnt).2 fun A hpos hhalf => ?_
    have hmass : ∑ x ∈ A, (zeroMassStat x).toReal =
        (if (0 : Fin 3) ∈ A then (1 / 2 : ℝ) else 0) +
        (if (1 : Fin 3) ∈ A then (1 / 2 : ℝ) else 0) := by
      rw [← univ_inter A, ← sum_ite_mem univ A, Fin.sum_univ_three, hπ0, hπ1, hπ2_tr]
      simp
    have hflow : ∑ x ∈ A, ∑ y ∈ Aᶜ, isoEdge x y =
        (if (0 : Fin 3) ∈ A ∧ (1 : Fin 3) ∉ A then (1 : ℝ) else 0) +
        (if (1 : Fin 3) ∈ A ∧ (0 : Fin 3) ∉ A then (1 : ℝ) else 0) := by
      have hsub (x : Fin 3) : ∑ y ∈ Aᶜ, isoEdge x y =
          ∑ y : Fin 3, if y ∉ A then isoEdge x y else 0 := by
        rw [← univ_inter Aᶜ, ← sum_ite_mem univ Aᶜ]
        refine sum_congr rfl fun y _ => by simp
      simp_rw [hsub]
      rw [← univ_inter A, ← sum_ite_mem univ A, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, isoEdge]
      by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
        by_cases h2 : (2 : Fin 3) ∈ A <;> simp [h0, h1, h2]
    rw [hmass] at hpos hhalf ⊢
    rw [zeroMassChain, zeroMassStat,
      edgeFlow_ofSymmetricWeights_of_disjoint _ _ _ _ _ disjoint_compl_right, iso_total_eq, hflow]
    by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
      simp only [h0, h1, ↓reduceIte, not_true_eq_false, not_false_eq_true, and_true, and_false]
        at hpos hhalf ⊢ <;> linarith
  have hγ : zeroMassChain.spectralGap zeroMassStat = 2 := by
    refine le_antisymm isReversible_zeroMass.spectralGap_le_two ?_
    refine (le_spectralGap_iff_of_support_nontrivial hnt).2 fun f hmean hpos => ?_
    rw [Fin.sum_univ_three, hπ0, hπ1, hπ2_tr] at hmean hpos ⊢
    rw [zeroMassChain, zeroMassStat, dirichletForm_ofSymmetricWeights, iso_total_eq,
      Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, isoEdge]
    have hf1 : f 1 = -f 0 := by linarith
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 / 2 * f 0 ^ 2 + 1 / 2 * f 1 ^ 2 + 0 * f 2 ^ 2)]
    rw [hf1]
    linarith
  exact ⟨hπ2, hΦ, hγ⟩

/-- `exists_sweep_cut_le` applies to `zeroMassChain` without `[∀ x, π x ≠ 0]`: even when the
zero-mass state `2` carries a large outlier value `f 2 = 100`, the returned threshold cut `A`
excludes `2` (`2 ∉ A`) and satisfies non-vacuous sweep-cut rounding bounds. -/
example :
    let f : Fin 3 → ℝ := fun | 0 => 1 | 1 => -1 | 2 => 100
    ∃ A : Finset (Fin 3),
      (2 : Fin 3) ∉ A ∧
      0 < (∑ x ∈ A, (zeroMassStat x).toReal) ∧
      (∑ x ∈ A, (zeroMassStat x).toReal) ≤ 1 / 2 ∧
      1 - Real.sqrt (1 - (zeroMassChain.edgeFlow zeroMassStat A Aᶜ /
          ∑ x ∈ A, (zeroMassStat x).toReal) ^ 2) ≤
        zeroMassChain.dirichletForm zeroMassStat f / ∑ x, (zeroMassStat x).toReal * f x ^ 2 ∧
      zeroMassChain.edgeFlow zeroMassStat A Aᶜ / ∑ x ∈ A, (zeroMassStat x).toReal ≤
        Real.sqrt (2 * (zeroMassChain.dirichletForm zeroMassStat f /
          ∑ x, (zeroMassStat x).toReal * f x ^ 2)) := by
  intro f
  obtain ⟨hπ0, hπ1, hπ2_tr⟩ := zeroMassStat_toReal
  have horth : ∑ x, (zeroMassStat x).toReal * f x = 0 := by
    rw [Fin.sum_univ_three, hπ0, hπ1, hπ2_tr]
    norm_num [f]
  have hpos : 0 < ∑ x, (zeroMassStat x).toReal * f x ^ 2 := by
    rw [Fin.sum_univ_three, hπ0, hπ1, hπ2_tr]
    norm_num [f]
  obtain ⟨A, hthresh, hA_pos, hA_half, h1, h2⟩ :=
    isReversible_zeroMass.exists_sweep_cut_le horth hpos
  have h2_not_mem : (2 : Fin 3) ∉ A := by
    rcases hthresh with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;>
      simp [zeroMassStat_two]
  exact ⟨A, h2_not_mem, hA_pos, hA_half, h1, h2⟩

/-! ### 3. Point-mass boundary on a nontrivial state space -/

example (P : MarkovChain (Fin 3)) :
    P.conductance (PMF.pure 0) = 0 ∧ P.spectralGap (PMF.pure 0) = 0 := by
  have hsub : (PMF.pure (0 : Fin 3)).support.Subsingleton := by
    rw [PMF.support_pure]
    exact Set.subsingleton_singleton
  exact ⟨P.conductance_eq_zero_of_support_subsingleton hsub,
    P.spectralGap_eq_zero_of_support_subsingleton hsub⟩

/-! ### 4. Graph random-walk bridge check -/

private theorem top_bool_ne_bot : (⊤ : SimpleGraph Bool) ≠ ⊥ := top_ne_bot

example :
    (MarkovChain.randomWalk (⊤ : SimpleGraph Bool)).spectralGap
        (degreeStationary (⊤ : SimpleGraph Bool) top_bool_ne_bot) = 2 ∧
      (MarkovChain.randomWalk (⊤ : SimpleGraph Bool)).conductance
        (degreeStationary (⊤ : SimpleGraph Bool) top_bool_ne_bot) = 1 := by
  rw [MarkovChain.spectralGap_randomWalk, MarkovChain.conductance_randomWalk]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.normSpectralGap_top (V := Bool) (by simp), Fintype.card_bool]
    norm_num
  · refine le_antisymm (⊤ : SimpleGraph Bool).conductance_le_one ?_
    refine ((⊤ : SimpleGraph Bool).le_conductance_iff top_bool_ne_bot).2 fun S hpos h2 => ?_
    have hcheck : ∀ T : Finset Bool, 0 < (⊤ : SimpleGraph Bool).vol T →
        2 * (⊤ : SimpleGraph Bool).vol T ≤ (⊤ : SimpleGraph Bool).totalVol →
          (⊤ : SimpleGraph Bool).vol T ≤ #((⊤ : SimpleGraph Bool).interedges T Tᶜ) := by decide
    simpa using (by exact_mod_cast hcheck S hpos h2 :
      ((⊤ : SimpleGraph Bool).vol S : ℝ) ≤ #((⊤ : SimpleGraph Bool).interedges S Sᶜ))

end CslibFrontierTests.MarkovChainConductance
