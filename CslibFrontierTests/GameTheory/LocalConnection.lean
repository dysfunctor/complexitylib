/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BallPath
import CslibFrontier.GameTheory.NetworkFormation.LocalConnection.Exercises
import CslibFrontier.GameTheory.NetworkFormation.PairwiseStable
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Tests and boundary witnesses for the local connection game

Ordinary `module` client exercising `Cslib.GameTheory.LocalConnection` through its public API:

* **Disconnection boundary (`Fin 3`):** the empty profile `fun _ => ∅` has
  `SimpleGraph.dist 0 1 = 0` under Mathlib's junk convention, yet `socialECost α = ⊤`, so it is
  neither a pure Nash equilibrium nor socially optimal for any `α`.
* **Sharpness of `|V| ≥ 3` in `isStableNetwork_top_iff`:** on `Fin 2`, `⊤ = starGraph 0` is stable
  at `α = 5 > 1`, whereas on `Fin 3` it is unstable.
* **Star and clique equilibria and optima (`Fin 4`, `α = 1` and `α = 3`):** both
  `starCenterProfile` and `starLeafProfile` are pure Nash equilibria for `α ≥ 1`, and
  `networkCost_one_starGraph_div_top` evaluates to `7 / 6 < 4 / 3` on `Fin 4`.
* **Price of stability strictly above `1` (`Fin 3`, `α = 3 / 2`):** every pure Nash equilibrium on
  `Fin 3` at `α = 3 / 2` has real social cost `11`, strictly exceeding the optimal complete-graph
  cost `21 / 2` (exact price of stability `22 / 21`).
* **Odd-diameter sharpness on `P₄` (`Fin 4`, `α = 2`):** `path4Profile` (`0 — 1 — 2 — 3`, with
  `1` sponsoring `{0, 2}` and `2` sponsoring `{3}`) is a pure Nash equilibrium of diameter `3`,
  witnessing `2 * √2 < 3 = √(4 · 2 + 1)` (tightness of `IsPureNash.diam_le_sqrt_four_mul_add_one`
  and the odd-parity `+ 1` term omitted in [TardosWexler2007], Theorem 19.5).
-/


namespace CslibFrontierTests.GameTheory.LocalConnection

open Finset SimpleGraph Cslib.GameTheory.LocalConnection
open scoped ENNReal

/-! ### 1. Disconnection boundary on `Fin 3` -/

/-- The empty strategy profile on `Fin 3`, forming `⊥`. -/
abbrev emptyThree : Profile (Fin 3) :=
  fun _ => ∅

/-- Mathlib's `SimpleGraph.dist` returns `0` on unreachable vertices of `emptyThree`. -/
theorem dist_emptyThree_zero : (formedGraph emptyThree).dist 0 1 = 0 := by
  simp only [formedGraph_empty, dist_bot]

/-- `socialECost` evaluates to `⊤` on the disconnected profile `emptyThree`. -/
theorem socialECost_emptyThree_eq_top (α : ℝ) : socialECost α emptyThree = ⊤ := by
  rw [socialECost_eq_top_iff]
  simp only [formedGraph_empty, not_connected_bot, not_false_eq_true]

/-- For every `α : ℝ` (in particular `α > 0`), the empty profile on `Fin 3` is not a pure Nash
equilibrium. -/
theorem not_isPureNash_emptyThree (α : ℝ) : ¬ IsPureNash α emptyThree :=
  fun hs => hs.socialECost_ne_top (socialECost_emptyThree_eq_top α)

/-- For every `α : ℝ`, the empty profile on `Fin 3` is not socially optimal. -/
theorem not_isSocialOptimum_emptyThree (α : ℝ) : ¬ IsSocialOptimum α emptyThree := by
  intro hopt
  have hle := hopt (starCenterProfile 0)
  rw [socialECost_emptyThree_eq_top α, top_le_iff, socialECost_eq_top_iff,
    formedGraph_starCenterProfile] at hle
  exact hle (connected_starGraph 0)

/-! ### 2. Sharpness of `3 ≤ Fintype.card V` for clique stability -/

/-- On `Fin 2`, `⊤` coincides with `starGraph 0` and remains stable at `α = 5 > 1`. -/
theorem isStableNetwork_top_fin2_five : IsStableNetwork 5 (⊤ : SimpleGraph (Fin 2)) := by
  have htop_eq : (⊤ : SimpleGraph (Fin 2)) = starGraph 0 := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp
  rw [htop_eq]
  exact isStableNetwork_starGraph (by norm_num) 0

/-- On `Fin 3`, `⊤` is not stable at `α = 5 > 1`. -/
theorem not_isStableNetwork_top_fin3_five : ¬ IsStableNetwork 5 (⊤ : SimpleGraph (Fin 3)) := by
  rw [isStableNetwork_top_iff (by norm_num) (by decide)]
  norm_num

/-! ### 3. Star and clique equilibria at `α = 1`, `α = 3 / 2`, and `α = 3` -/

example : IsPureNash 1 (starCenterProfile (0 : Fin 4)) :=
  isPureNash_starCenterProfile (by norm_num) 0

example : IsPureNash 1 (starLeafProfile (0 : Fin 4)) :=
  isPureNash_starLeafProfile (by norm_num) 0

example : IsPureNash 1 (completeProfile : Profile (Fin 4)) :=
  isPureNash_completeProfile (by norm_num) (by norm_num)

example : IsSocialOptimum 3 (starCenterProfile (0 : Fin 4)) :=
  isSocialOptimum_starCenterProfile (by norm_num) 0

example :
    networkCost 1 (starGraph (0 : Fin 4)) / networkCost 1 (⊤ : SimpleGraph (Fin 4)) = 7 / 6 := by
  rw [networkCost_one_starGraph_div_top (by decide) 0]
  simp only [Fintype.card_fin]
  norm_num

/-! ### 4. Strict `PoS > 1` witness on `Fin 3` for `1 < α < 2` (`α = 3 / 2`) -/

/-- On `Fin 3` at `α = 3 / 2`, the optimal complete-graph profile has social cost `21 / 2`. -/
theorem socialCost_completeProfile_fin3 :
    socialCost (3 / 2) (completeProfile : Profile (Fin 3)) = 21 / 2 := by
  rw [noDoubleEdges_completeProfile.socialCost_eq_networkCost, formedGraph_completeProfile,
    networkCost_top]
  simp only [Fintype.card_fin]
  norm_num

/-- On `Fin 3` at `α = 3 / 2`, **every** pure Nash equilibrium `s` has social cost `11`, strictly
exceeding the optimal cost `21 / 2` (exact price of stability `22 / 21 > 1`). -/
theorem socialCost_eq_eleven_of_isPureNash_fin3 {s : Profile (Fin 3)}
    (hs : IsPureNash (3 / 2) s) :
    socialCost (3 / 2) s = 11 := by
  let G := formedGraph s
  have hc : G.Connected := hs.connected
  have hm_ge : 2 ≤ G.edgeSet.ncard := hc.card_sub_one_le_ncard_edgeSet
  have hm_le : G.edgeSet.ncard ≤ 3 := by
    rw [ncard_edgeSet_eq_card_edgeFinset]
    exact G.card_edgeFinset_le_card_choose_two.trans (by decide)
  have hm_ne3 : G.edgeSet.ncard ≠ 3 := by
    intro h3
    rw [ncard_edgeSet_eq_card_edgeFinset] at h3
    have htop_card : #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide
    have hG_top : G = ⊤ := by
      rw [← edgeFinset_inj]
      exact eq_of_subset_of_card_le (edgeFinset_mono le_top) (by omega)
    have hstab : IsStableNetwork (3 / 2) (⊤ : SimpleGraph (Fin 3)) := ⟨s, hG_top, hs⟩
    have hle1 := (isStableNetwork_top_iff (by norm_num) (by decide)).mp hstab
    linarith
  have hm2 : G.edgeSet.ncard = 2 := by omega
  have hlow := two_mul_card_mul_le_sum_dist_add_two_mul_edges hc.preconnected
  rw [Fintype.card_fin, hm2] at hlow
  have hup : (∑ u : Fin 3, ∑ v : Fin 3, G.dist u v) + 2 * 2 ≤ 12 := by
    have hadj_sum : 2 * 2 = ∑ u : Fin 3, ∑ v : Fin 3, if G.Adj u v then 1 else 0 := by
      have hdeg := G.sum_degrees_eq_twice_card_edges
      rw [← ncard_edgeSet_eq_card_edgeFinset, hm2] at hdeg
      rw [← hdeg]
      refine sum_congr rfl fun u _ => ?_
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
    have h12 : (12 : ℕ) = ∑ u : Fin 3, ∑ v : Fin 3, if u ≠ v then 2 else 0 := by decide
    rw [hadj_sum, h12, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases huv : u = v
    · subst huv
      simp only [SimpleGraph.dist_self, SimpleGraph.irrefl, ↓reduceIte, ne_eq, not_true_eq_false,
        le_refl]
    · simp only [ne_eq, huv, not_false_eq_true, ↓reduceIte]
      by_cases hadj : G.Adj u v
      · simp only [hadj, ↓reduceIte, dist_eq_one_iff_adj.mpr hadj, le_refl]
      · simp only [hadj, ↓reduceIte, add_zero]
        obtain ⟨p, hp, hplen⟩ := (hc u v).exists_path_of_dist
        have hlt : p.length < 3 := by simpa only [Fintype.card_fin] using hp.length_lt
        omega
  have hdist8 : (∑ u : Fin 3, ∑ v : Fin 3, G.dist u v) = 8 := by omega
  rw [hs.socialCost_eq_networkCost (by norm_num), networkCost_def, hm2]
  have hcast : (∑ u : Fin 3, ∑ v : Fin 3, (G.dist u v : ℝ)) =
      ((∑ u : Fin 3, ∑ v : Fin 3, G.dist u v : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, hdist8]
  norm_num

/-! ### 5. `P₄` at `α = 2`: diameter `3 > 2√2` pure NE (`Theorem 19.5` parity witness) -/

/-- The four-vertex path profile has diameter three, attained between its endpoints. -/
theorem diam_pathFourProfile : (formedGraph path4Profile).diam = 3 := by
  have hd : (pathGraph 4).ediam = 3 := by
    refine le_antisymm (ediam_le_of_edist_le fun i j => ?_) ?_
    · rw [edist_pathGraph]
      exact_mod_cast (show (j : ℕ) - i + (i - j) ≤ 3 by have := i.isLt; have := j.isLt; omega)
    · have h := edist_le_ediam (G := pathGraph 4) (u := 0) (v := 3)
      rw [edist_pathGraph] at h
      norm_num at h ⊢
      exact h
  rw [formedGraph_path4Profile, SimpleGraph.diam, hd]
  rfl

/-- On `path4Profile`, `2 * √2 < diam` (witnessing the odd-diameter `+ 1` parity gap in
[TardosWexler2007], Theorem 19.5), while `diam = √(4 · 2 + 1)` with equality. -/
theorem two_mul_sqrt_two_lt_diam_pathFourProfile :
    2 * Real.sqrt 2 < ((formedGraph path4Profile).diam : ℝ) := by
  rw [diam_pathFourProfile, Nat.cast_ofNat]
  have hlt_sq : (2 * Real.sqrt 2) ^ 2 < (3 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

theorem diam_pathFourProfile_eq_sqrt_nine :
    ((formedGraph path4Profile).diam : ℝ) = Real.sqrt (4 * 2 + 1) := by
  rw [diam_pathFourProfile]
  have h9 : (4 * 2 + 1 : ℝ) = (3 : ℝ) ^ 2 := by norm_num
  rw [h9, Real.sqrt_sq (by norm_num)]
  norm_num

/-- At the threshold price two, the internally sponsored four-vertex path is a pure equilibrium. -/
theorem isPureNash_two_pathFourProfile : IsPureNash 2 path4Profile :=
  isPureNash_path4Profile le_rfl

/-- The four players' costs in the threshold equilibrium are `6, 8, 6, 6`. -/
example (u : Fin 4) : playerCost 2 path4Profile u = (![6, 8, 6, 6] : Fin 4 → ℝ) u := by
  rw [playerCost_def, formedGraph_path4Profile, Fin.sum_univ_four]
  fin_cases u <;> norm_num [SimpleGraph.dist, edist_pathGraph, path4Profile]

end CslibFrontierTests.GameTheory.LocalConnection

/-!
# Checked witnesses for local connection exercises and bilateral pairwise stability

Kernel-checked examples (with zero `native_decide` and zero internal unfolding) exercising
`CslibFrontier.GameTheory.NetworkFormation.LocalConnection.Exercises` and
`CslibFrontier.GameTheory.NetworkFormation.PairwiseStable`:

1. **Unilateral vs. bilateral path stability contrast (Exercises 19.4 and 19.5):**
   `pathGraph 6` is not unilaterally stable at `α = 30`, whereas it is bilaterally pairwise stable
   at `α = 30 = 6 · 5`.
2. **Non-star unilateral equilibrium for `α > 2` (Exercise 19.6):**
   `path4Profile` is a pure Nash equilibrium at `α = 5 / 2` forming `pathGraph 4`, which is not a
   star.
3. **Large-`α` tree characterization boundary (Exercise 19.7):**
   on `Fin 3`, `K₃` (`completeProfile`) is a non-tree pure Nash equilibrium at `α = 1`, whereas
   for `α = 10 > 3²` every pure Nash equilibrium is a tree and satisfies `PoA ≤ 5` (ruling out
   `completeProfile`).
4. **Bilateral model boundaries (Section 19.5.1 and Exercise 19.8):**
   the empty graph `⊥` on `Fin 3` is vacuously pairwise stable with infinite social cost; stars and
   cliques achieve bilateral `PoS = 1`; and `spiderGraph 2 2` is connected and pairwise stable at
   `α = 9 > 2 · 2²`, instantiating both the bilateral `O(√α)` upper bound and the `α < √n`
   super-constant PoA refutation of Theorem 19.6 for pairwise stability.
-/


namespace CslibFrontierTests.GameTheory.LocalConnectionBilateral

open SimpleGraph Cslib.GameTheory Cslib.GameTheory.LocalConnection
  Cslib.GameTheory.BilateralLocalConnection
open scoped ENNReal

/-- **Unilateral vs. bilateral path contrast (`pathGraph 6`, `α = 30`)**: `pathGraph 6` is not
unilaterally stable (Exercise 19.4), yet is bilaterally pairwise stable (Exercise 19.5). -/
theorem path6_unilateral_vs_bilateral :
    ¬ IsStableNetwork (30 : ℝ) (pathGraph 6) ∧
      IsPairwiseStable (30 : ℝ) (pathGraph 6) :=
  ⟨not_isStableNetwork_pathGraph (by omega) (by norm_num),
    isPairwiseStable_pathGraph (by omega) (by norm_num)⟩

/-- **Non-star unilateral equilibrium at `α = 5 / 2 > 2` (Exercise 19.6)**. -/
theorem nonStar_pureNash_five_halves :
    IsPureNash (5 / 2 : ℝ) path4Profile ∧
      formedGraph path4Profile = pathGraph 4 ∧
      ∀ r : Fin 4, formedGraph path4Profile ≠ starGraph r :=
  ⟨isPureNash_path4Profile (by norm_num), formedGraph_path4Profile, fun r => by
    rw [formedGraph_path4Profile]; exact pathGraph_four_ne_starGraph r⟩

/-- **Large-`α` tree boundary on `Fin 3` (Exercise 19.7)**: `K₃` is a non-tree equilibrium at
`α = 1`, whereas `α = 10 > 3²` forces every pure NE to be a tree (excluding `K₃`) with `PoA ≤ 5`.
-/
theorem fin3_large_alpha_tree_boundary :
    IsPureNash (1 : ℝ) (completeProfile : Profile (Fin 3)) ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsTree ∧
      ¬ IsPureNash (10 : ℝ) (completeProfile : Profile (Fin 3)) ∧
      (∀ s : Profile (Fin 3), IsPureNash (10 : ℝ) s →
        (formedGraph s).IsTree ∧
          ∀ s' : Profile (Fin 3),
            LocalConnection.socialECost 10 s ≤ 5 * LocalConnection.socialECost 10 s') := by
  have hK3_not_tree : ¬ (⊤ : SimpleGraph (Fin 3)).IsTree := by
    intro hT
    have hc := hT.card_edgeFinset
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hc
    norm_num at hc
  have hnot10 : ¬ IsPureNash (10 : ℝ) (completeProfile : Profile (Fin 3)) := fun hs => by
    have hT := hs.isTree_of_card_sq_lt (by rw [Fintype.card_fin]; norm_num)
    rw [formedGraph_completeProfile] at hT
    exact hK3_not_tree hT
  exact ⟨isPureNash_completeProfile (by norm_num) (by norm_num), hK3_not_tree, hnot10,
    fun s hs => ⟨hs.isTree_of_card_sq_lt (by rw [Fintype.card_fin]; norm_num),
      hs.socialECost_le_five_mul_of_card_sq_lt (by rw [Fintype.card_fin]; norm_num)⟩⟩

/-- **Bilateral model boundaries on `Fin 3`**: the disconnected empty graph `⊥` is vacuously
pairwise stable; `⊤` is pairwise stable at `α = 1 / 2`; `starGraph 0` is pairwise stable at
`α = 2` with bilateral social cost `16`. -/
theorem bilateral_fin3_boundaries :
    IsPairwiseStable (5 : ℝ) (⊥ : SimpleGraph (Fin 3)) ∧
      IsPairwiseStable (1 / 2 : ℝ) (⊤ : SimpleGraph (Fin 3)) ∧
      IsPairwiseStable (2 : ℝ) (starGraph (0 : Fin 3)) ∧
      BilateralLocalConnection.socialCost 2 (starGraph (0 : Fin 3)) = 16 := by
  refine ⟨isPairwiseStable_bot_of_three_le 5 (by simp),
    isPairwiseStable_top (by norm_num) (by norm_num),
    isPairwiseStable_starGraph (by norm_num) (0 : Fin 3), ?_⟩
  rw [socialCost_eq_networkCost, networkCost_starGraph, Fintype.card_fin]
  norm_num

/-- **Spider witness and bilateral Theorem 19.6 refutation (Exercise 19.8)**: `spiderGraph 2 2` is
connected and pairwise stable at `α = 9 > 2 · 2²`, satisfies the bilateral `O(√α)` bound, and the
spider family refutes any `O(1)` bound under `α < √n` (witnessed for threshold `10`). -/
theorem bilateral_spider_and_refutation :
    (spiderGraph 2 2).Connected ∧
      IsPairwiseStable (9 : ℝ) (spiderGraph 2 2) ∧
      ((spiderGraph 2 2).diam : ℝ) ≤ 2 * Real.sqrt 9 + 1 ∧
      ∃ (m L : ℕ) (α : ℝ),
        0 < α ∧
        α < Real.sqrt (Fintype.card (Option (Fin m × Fin L))) ∧
        (spiderGraph m L).Connected ∧
        IsPairwiseStable α (spiderGraph m L) ∧
        10 * BilateralLocalConnection.socialCost α
          (starGraph (none : Option (Fin m × Fin L))) <
          BilateralLocalConnection.socialCost α (spiderGraph m L) := by
  have hc := connected_spiderGraph 2 2
  have hps : IsPairwiseStable (9 : ℝ) (spiderGraph 2 2) :=
    isPairwiseStable_spiderGraph (by norm_num)
  exact ⟨hc, hps, hps.diam_le_two_mul_sqrt_add_one (by norm_num) hc,
    exists_isPairwiseStable_poa_gt_of_alpha_lt_sqrt_card 10⟩

/-- **Concrete quantitative spider evaluation at `L = 1` (Exercise 19.8)**: with `m = 9`
legs of length `1` (a nine-leaf star on `|V| = 10` vertices) and `α = 3 < √10`, `spiderGraph 9 1`
is a pairwise stable tree whose bilateral social cost strictly exceeds `1 / 3` times the optimal
star cost. -/
theorem bilateral_spider_L1_poa_gt_one_third :
    (1 : ℝ) ≤ 3 ∧
      (3 : ℝ) < Real.sqrt (Fintype.card (Option (Fin 9 × Fin 1))) ∧
      (spiderGraph 9 1).IsTree ∧
      IsPairwiseStable (3 : ℝ) (spiderGraph 9 1) ∧
      (1 / 3 : ℝ) * BilateralLocalConnection.socialCost (3 : ℝ)
        (starGraph (none : Option (Fin 9 × Fin 1))) <
        BilateralLocalConnection.socialCost (3 : ℝ) (spiderGraph 9 1) := by
  have h := spiderGraph_isPairwiseStable_poa_gt_div_three (L := 1) le_rfl
  have hα : 3 * ((1 : ℕ) : ℝ) ^ 2 = (3 : ℝ) := by norm_num
  have hrat : ((1 : ℕ) : ℝ) / 3 = (1 / 3 : ℝ) := by norm_num
  rw [hα, hrat] at h
  exact h

/-- **Concrete quantitative spider evaluation at `L = 6` (Exercise 19.8)**: with `m = 1944`
legs of length `6` (`|V| = 11665`) and `α = 108 < √11665`, `spiderGraph 1944 6` is a pairwise
stable tree whose bilateral social cost strictly exceeds `2` times the optimal star cost. -/
theorem bilateral_spider_L6_poa_gt_two :
    (1 : ℝ) ≤ 108 ∧
      (108 : ℝ) < Real.sqrt (Fintype.card (Option (Fin 1944 × Fin 6))) ∧
      (spiderGraph 1944 6).IsTree ∧
      IsPairwiseStable (108 : ℝ) (spiderGraph 1944 6) ∧
      (2 : ℝ) * BilateralLocalConnection.socialCost (108 : ℝ)
        (starGraph (none : Option (Fin 1944 × Fin 6))) <
        BilateralLocalConnection.socialCost (108 : ℝ) (spiderGraph 1944 6) := by
  have h := spiderGraph_isPairwiseStable_poa_gt_div_three (L := 6) (by omega)
  have hα : 3 * ((6 : ℕ) : ℝ) ^ 2 = (108 : ℝ) := by norm_num
  have hrat : ((6 : ℕ) : ℝ) / 3 = (2 : ℝ) := by norm_num
  rw [hα, hrat] at h
  exact h

end CslibFrontierTests.GameTheory.LocalConnectionBilateral

/-!
# Checked witnesses for local connection bounds (`LocalConnection.Bounds`)

These examples apply the local connection bounds through public cost equations and check the
purchases of the concrete strategy profiles.

1. **Small-`α` regime separation (`Fin 3`, `α = 1 / 2` and `α = 3 / 2`):** `completeProfile` is
   a pure NE at `α = 1 / 2` while `starCenterProfile 0` is not (Exercise 19.3 uniqueness of `K_n`),
   and for `α = 3 / 2`, `⊤` is uniquely socially optimal (`Exercise 19.1`) while stars are pure
   NEs bounded by `PoA ≤ 4 / 3`.
2. **Four-cycle `C_4` (`Fin 4`, `α = 2`):** a diameter-`2` graph that is neither complete nor a
   star, socially optimal at `α = 2` with social cost `24` (Exercise 19.2).
3. **Internal-sponsored 4-path `P_4` (`Fin 4`, `α = 3`):** a non-star tree pure Nash equilibrium
   with `socialCost 3 path4Profile = 29 > 27 = OPT`, exercising strict star uniqueness for
   `α > 2` (Exercise 19.1), the non-strict corollary of the tree bound `PoA < 5`
   (FLMPS, §5, Theorem 3), tightened Lemma 19.4 (`3d - 1`), and the `O(√α)`
   corollaries (`3√(4α + 1) - 1` and `6√α + 2`).
-/


namespace CslibFrontierTests.GameTheory.LocalConnectionBounds

open Finset SimpleGraph Cslib.GameTheory.LocalConnection
open scoped ENNReal

/-! ### 1. Small-`α` regime separation on `Fin 3` (`α = 1 / 2` vs `α = 3 / 2`) -/

/-- For `α = 1 / 2 < 1`, `completeProfile` on `Fin 3` is a pure Nash equilibrium and socially
optimal, whereas `starCenterProfile 0` is not a pure NE (since `formedGraph ≠ ⊤`). -/
theorem fin3_alpha_half_equilibria :
    IsPureNash (1 / 2 : ℝ) (completeProfile : Profile (Fin 3)) ∧
      IsSocialOptimum (1 / 2 : ℝ) (completeProfile : Profile (Fin 3)) ∧
      ¬ IsPureNash (1 / 2 : ℝ) (starCenterProfile (0 : Fin 3)) := by
  have hcNE := isPureNash_completeProfile (V := Fin 3) (α := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨hcNE, hcNE.isSocialOptimum_of_lt_one (by norm_num) (by norm_num), fun hs => ?_⟩
  have htop := hs.formedGraph_eq_top_of_lt_one (by norm_num) (by norm_num)
  have hadj : (formedGraph (starCenterProfile (0 : Fin 3))).Adj 1 2 := by
    rw [htop]
    decide
  rw [formedGraph_starCenterProfile, starGraph_adj] at hadj
  exact absurd hadj (by decide)

/-- Strict uniqueness of `⊤` at `α = 3 / 2 < 2` rejects `starGraph 0` on `Fin 3`, while
`starCenterProfile 0` satisfies `PoA ≤ 4 / 3` against `completeProfile`. -/
theorem fin3_alpha_three_halves_opt_and_poa :
    IsOptimalNetwork (3 / 2 : ℝ) (⊤ : SimpleGraph (Fin 3)) ∧
      ¬ IsOptimalNetwork (3 / 2 : ℝ) (starGraph (0 : Fin 3)) ∧
      socialCost (3 / 2 : ℝ) (starCenterProfile (0 : Fin 3)) ≤
        (4 / 3) * socialCost (3 / 2 : ℝ) (completeProfile : Profile (Fin 3)) := by
  have hopt_top : IsOptimalNetwork (3 / 2 : ℝ) (⊤ : SimpleGraph (Fin 3)) :=
    (isOptimalNetwork_iff_eq_top_of_lt_two (V := Fin 3) (by norm_num) (by norm_num)).mpr rfl
  have hnot_star : ¬ IsOptimalNetwork (3 / 2 : ℝ) (starGraph (0 : Fin 3)) := by
    rw [isOptimalNetwork_iff_eq_top_of_lt_two (by norm_num) (by norm_num)]
    intro h
    have hadj : (starGraph (0 : Fin 3)).Adj 1 2 := by
      rw [h]
      decide
    rw [starGraph_adj] at hadj
    exact absurd hadj (by decide)
  have hstar_ne := isPureNash_starCenterProfile (α := 3 / 2) (by norm_num) (0 : Fin 3)
  have htop_conn : (formedGraph (completeProfile : Profile (Fin 3))).Connected := by
    rw [formedGraph_completeProfile]
    exact connected_top
  exact ⟨hopt_top, hnot_star,
    hstar_ne.socialCost_le_four_thirds_mul_of_lt_two (by norm_num) (by norm_num) htop_conn⟩

/-! ### 2. Four-cycle `C_4` at `α = 2` (`Exercise 19.2`) -/

/-- Directed 4-cycle profile `0 → 1 → 2 → 3 → 0` on `Fin 4`: forms `C_4` (diameter `2`, `4` edges,
neither complete nor a tree/star). -/
def cycle4Profile : Profile (Fin 4)
  | 0 => LinkSet.ofFinset 0 {1}
  | 1 => LinkSet.ofFinset 1 {2}
  | 2 => LinkSet.ofFinset 2 {3}
  | 3 => LinkSet.ofFinset 3 {0}

private theorem cycle4_adj_succ (i : Fin 4) : (formedGraph cycle4Profile).Adj i (i + 1) := by
  rw [formedGraph_adj]
  left
  fin_cases i <;> simp [cycle4Profile]

theorem connected_cycle4Profile : (formedGraph cycle4Profile).Connected := by
  have hr0 : ∀ v : Fin 4, (formedGraph cycle4Profile).Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.rfl
    · exact (cycle4_adj_succ 0).reachable
    · exact (cycle4_adj_succ 0).reachable.trans (cycle4_adj_succ 1).reachable
    · exact (cycle4_adj_succ 3).symm.reachable
  exact ⟨fun u v => (hr0 u).symm.trans (hr0 v)⟩

theorem diam_cycle4Profile (u v : Fin 4) : (formedGraph cycle4Profile).dist u v ≤ 2 := by
  have hcases : v = u ∨ v = u + 1 ∨ v = (u + 1) + 1 ∨ u = v + 1 := by
    fin_cases u <;> fin_cases v <;> decide
  rcases hcases with rfl | rfl | rfl | rfl
  · simp
  · rw [dist_eq_one_iff_adj.mpr (cycle4_adj_succ u)]; omega
  · have ha := dist_eq_one_iff_adj.mpr (cycle4_adj_succ u)
    have hb := dist_eq_one_iff_adj.mpr (cycle4_adj_succ (u + 1))
    exact (connected_cycle4Profile.dist_triangle (v := u + 1)).trans (by omega)
  · rw [dist_eq_one_iff_adj.mpr (cycle4_adj_succ v).symm]; omega

/-- `C_4` is neither `⊤` nor any star `starGraph r`, yet is socially optimal at `α = 2` with
`socialCost 2 cycle4Profile = 24` (`Exercise 19.2`). -/
theorem cycle4Profile_optimal_at_two :
    IsOptimalNetwork 2 (formedGraph cycle4Profile) ∧
      IsSocialOptimum 2 cycle4Profile ∧
      socialCost 2 cycle4Profile = 24 ∧
      formedGraph cycle4Profile ≠ ⊤ ∧
      ∀ r : Fin 4, formedGraph cycle4Profile ≠ starGraph r := by
  have hopt_net : IsOptimalNetwork 2 (formedGraph cycle4Profile) :=
    isOptimalNetwork_two_iff.mpr ⟨connected_cycle4Profile, diam_cycle4Profile⟩
  have hnd : NoDoubleEdges cycle4Profile := fun u v huv hvu => by
    fin_cases u <;> fin_cases v <;> simp [cycle4Profile] at huv hvu
  have hopt_prof : IsSocialOptimum 2 cycle4Profile :=
    (hnd.isSocialOptimum_iff_isOptimalNetwork (by norm_num)).mpr hopt_net
  have hsc : socialCost 2 cycle4Profile = 24 := by
    have hopt_eq : socialCost 2 cycle4Profile = networkCost 2 (⊤ : SimpleGraph (Fin 4)) := by
      have he1 := hopt_prof completeProfile
      have he2 := (isSocialOptimum_completeProfile (V := Fin 4) (α := 2)
        (by norm_num) (by norm_num)) cycle4Profile
      have heq := le_antisymm he1 he2
      have htop_conn : (formedGraph (completeProfile : Profile (Fin 4))).Connected := by
        rw [formedGraph_completeProfile]
        exact connected_top
      rw [socialECost_eq_ofReal_of_connected (by norm_num) connected_cycle4Profile,
        socialECost_eq_ofReal_of_connected (by norm_num) htop_conn,
        ENNReal.ofReal_eq_ofReal_iff (socialCost_nonneg (by norm_num) _)
          (socialCost_nonneg (by norm_num) _)] at heq
      rwa [noDoubleEdges_completeProfile.socialCost_eq_networkCost,
        formedGraph_completeProfile] at heq
    rw [hopt_eq, networkCost_top, Fintype.card_fin, show Nat.choose 4 2 = 6 by decide]
    norm_num
  have hne_top : formedGraph cycle4Profile ≠ ⊤ := by
    intro h
    have hadj : (formedGraph cycle4Profile).Adj 0 2 := by rw [h]; decide
    rw [formedGraph_adj] at hadj
    simp [cycle4Profile] at hadj
  have hne_star : ∀ r : Fin 4, formedGraph cycle4Profile ≠ starGraph r := by
    intro r hr
    fin_cases r
    · have hadj : (formedGraph cycle4Profile).Adj 0 2 := by
        have : ¬ (starGraph (0 : Fin 4)).Adj 1 2 := by rw [starGraph_adj]; decide
        have ha : (formedGraph cycle4Profile).Adj 1 2 := cycle4_adj_succ 1
        rw [hr] at ha
        exact absurd ha this
      rw [formedGraph_adj] at hadj
      simp [cycle4Profile] at hadj
    · have ha : (formedGraph cycle4Profile).Adj 2 3 := cycle4_adj_succ 2
      rw [hr, starGraph_adj] at ha
      exact absurd ha (by decide)
    · have ha : (formedGraph cycle4Profile).Adj 0 3 := (cycle4_adj_succ 3).symm
      rw [hr, starGraph_adj] at ha
      exact absurd ha (by decide)
    · have ha : (formedGraph cycle4Profile).Adj 0 1 := cycle4_adj_succ 0
      rw [hr, starGraph_adj] at ha
      exact absurd ha (by decide)
  exact ⟨hopt_net, hopt_prof, hsc, hne_top, hne_star⟩

/-! ### 3. Internal-sponsored `P₄` (`α = 3`): suboptimal tree equilibrium (`SC = 29 > 27`) -/

theorem isTree_internalPath4 : (formedGraph path4Profile).IsTree :=
  formedGraph_path4Profile ▸ isTree_pathGraph_add_one 3

/-- At `α = 3 > 2`, `path4Profile` is a genuine non-star tree pure Nash equilibrium whose social
cost `29` strictly exceeds `OPT = 27 = networkCost 3 (starGraph 0)`. -/
theorem isPureNash_three_internalPath4 :
    IsPureNash 3 path4Profile ∧
      socialCost 3 path4Profile = 29 ∧
      socialCost 3 (starCenterProfile (0 : Fin 4)) = 27 ∧
      ¬ IsOptimalNetwork 3 (formedGraph path4Profile) := by
  refine ⟨isPureNash_path4Profile (by norm_num), ?_, ?_, ?_⟩
  · have hcost (u : Fin 4) : playerCost 3 path4Profile u = (![6, 10, 7, 6] : Fin 4 → ℝ) u := by
      rw [playerCost_def, formedGraph_path4Profile, Fin.sum_univ_four]
      fin_cases u <;> norm_num [SimpleGraph.dist, edist_pathGraph, path4Profile]
    rw [socialCost_def, Fin.sum_univ_four, hcost, hcost, hcost, hcost]
    norm_num
  · rw [(noDoubleEdges_starCenterProfile (0 : Fin 4)).socialCost_eq_networkCost,
      formedGraph_starCenterProfile, networkCost_starGraph, Fintype.card_fin]
    norm_num
  · rw [formedGraph_path4Profile, isOptimalNetwork_iff_exists_starGraph_of_two_lt (by norm_num)]
    exact fun ⟨r, hr⟩ => pathGraph_four_ne_starGraph r hr

/-- Concrete instantiation of tree `PoA ≤ 5`, tightened Lemma 19.4 (`3d - 1 = 8`), and
`PoA ≤ 3√(4α + 1) - 1 ≤ 6√α + 2` on `path4Profile` at `α = 3`. -/
theorem fin4_internalPath4_poa_bounds :
    socialCost 3 path4Profile ≤ 5 * socialCost 3 (starCenterProfile (0 : Fin 4)) ∧
      socialCost 3 path4Profile ≤
        (3 * ((formedGraph path4Profile).diam : ℝ) - 1) *
          socialCost 3 (starCenterProfile (0 : Fin 4)) ∧
      socialECost 3 path4Profile ≤
        ENNReal.ofReal (3 * Real.sqrt (4 * 3 + 1) - 1) *
          socialECost 3 (starCenterProfile (0 : Fin 4)) ∧
      socialECost 3 path4Profile ≤
        ENNReal.ofReal (6 * Real.sqrt 3 + 2) *
          socialECost 3 (starCenterProfile (0 : Fin 4)) := by
  have hs := isPureNash_three_internalPath4.1
  have hstar_conn : (formedGraph (starCenterProfile (0 : Fin 4))).Connected := by
    rw [formedGraph_starCenterProfile]
    exact connected_starGraph 0
  exact ⟨hs.socialCost_le_five_mul_of_isTree (by norm_num) isTree_internalPath4 hstar_conn,
    hs.socialCost_le_three_diam_sub_one_mul (by norm_num) hstar_conn,
    hs.socialECost_le_three_mul_sqrt_four_add_one_sub_one_mul (by norm_num) _,
    hs.socialECost_le_six_mul_sqrt_add_two_mul (by norm_num) _⟩

-- Non-vacuous check for `networkECost_formedGraph_le` and `isOptimalNetwork_iff_forall_profile`
-- under `0 ≤ α`.
example : networkECost 2 (formedGraph cycle4Profile) ≤ socialECost 2 cycle4Profile ∧
    ∀ s' : Profile (Fin 4), networkECost 2 (formedGraph cycle4Profile) ≤ socialECost 2 s' := by
  have hopt_net : IsOptimalNetwork 2 (formedGraph cycle4Profile) :=
    isOptimalNetwork_two_iff.mpr ⟨connected_cycle4Profile, diam_cycle4Profile⟩
  exact ⟨networkECost_formedGraph_le 2 (by norm_num) cycle4Profile,
    (isOptimalNetwork_iff_forall_profile (by norm_num)).mp hopt_net⟩

end CslibFrontierTests.GameTheory.LocalConnectionBounds
