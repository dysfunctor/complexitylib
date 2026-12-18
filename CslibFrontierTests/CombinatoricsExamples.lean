/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.Combinatorics.DepthReduction
import CslibFrontier.Foundations.Combinatorics.DualPolar.SymplecticTwoTwo
import CslibFrontier.Foundations.Combinatorics.Expander.AffinePlane
import CslibFrontier.Foundations.Combinatorics.Expander.Hom
import CslibFrontier.Foundations.Combinatorics.Expander.LowerBound
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Foundations.Combinatorics.Hypergeometric
import CslibFrontier.Foundations.Combinatorics.LovaszSteinCover
import CslibFrontier.Foundations.Combinatorics.MajorityVote
import CslibFrontier.Foundations.Combinatorics.PowersetTail
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import CslibFrontier.Foundations.Combinatorics.Sunflower.Pluck
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! # Concrete instances of the combinatorics toolkit

Each headline theorem of the combinatorics area is applied to a small explicit object whose
hypotheses are checked, and where possible the conclusion is compared with a direct computation:
the sunflower lemma and plucking on the edges of `K₅` and on three singletons, Valiant's depth
reduction on a path, the ball bound on the 5-cycle, the central binomial and tail bounds at
explicit sizes, the Stein–Lovász covering and transversal bounds on small non-uniform incidence
systems, the expander mixing lemma, simple rotation maps, homomorphisms and connected
components on small rotation maps, and the dual polar arrays at `C_2(2)`, `²A_3(2)`, `D_3(2)` and
the `4`-cube. This shows that the hypotheses are satisfiable and pins down
the counting conventions (for instance that `interedges` counts darts).
-/

namespace CslibFrontierTests.CombinatoricsExamples

open Cslib Finset SimpleGraph

/-! ### Sunflowers -/

-- Three edges through a common vertex are a sunflower whose core is that vertex.
private theorem isSunflower_star :
    IsSunflower ({{0, 1}, {0, 2}, {0, 3}} : Finset (Finset (Fin 5))) {0} := by
  unfold IsSunflower Set.Pairwise
  simp only [mem_coe]
  decide

-- A single petal is not a sunflower with an unrelated core, and plucking requires at least two
-- petals (`p ≥ 2`).
example :
    IsSunflower ({{0, 1}} : Finset (Finset ℕ)) {0} ∧
    ¬ IsSunflower ({{0}} : Finset (Finset ℕ)) {42} ∧
    ¬ Pluck 1 ({{0}} : Finset (Finset ℕ)) {{42}} ∧
    ¬ Pluck 0 (∅ : Finset (Finset ℕ)) {{42}} := by
  refine ⟨⟨by decide, fun _ hs _ ht hne => absurd ((mem_singleton.1 hs).trans
    (mem_singleton.1 ht).symm) hne⟩, fun h => ?_, fun h => absurd h.1 (by decide),
    fun h => absurd h.1 (by decide)⟩
  have := h.subset_of_mem (mem_singleton_self {0})
  revert this
  decide

-- The edges of `K₅` contain that sunflower directly and by the sunflower lemma (`10 > 8`), and
-- plucking with three petals leaves at most eight sets and no such sunflower.
example :
    ContainsSunflower 3 ((univ : Finset (Fin 5)).powersetCard 2) ∧
    (pluckNormalForm 3 ((univ : Finset (Fin 5)).powersetCard 2)).card ≤ 8 ∧
    ¬ ContainsSunflower 3 (pluckNormalForm 3 ((univ : Finset (Fin 5)).powersetCard 2)) :=
  ⟨containsSunflower_of_forall_card_le 3 2 _ (fun _ hs => (mem_powersetCard.1 hs).2.le) (by decide),
    card_pluckNormalForm_le (w := 2) (by decide) fun _ hs => (mem_powersetCard.1 hs).2.le,
    not_containsSunflower_pluckNormalForm (by decide) _⟩

-- Plucking the singletons `{0}, {1}, {2}` with two petals must end at `{∅}`: the normal form has
-- at most `sunflowerBound 2 1 = 1` set, and that set lies inside both `{0}` and `{1}`.
example :
    ContainsSunflower 3 ((univ : Finset (Fin 5)).powersetCard 2) ∧
    pluckNormalForm 2 ({{0}, {1}, {2}} : Finset (Finset (Fin 3))) = {∅} := by
  refine ⟨⟨{{0, 1}, {0, 2}, {0, 3}}, by decide, by decide, {0}, isSunflower_star⟩, ?_⟩
  set F : Finset (Finset (Fin 3)) := {{0}, {1}, {2}}
  have hcard : (pluckNormalForm 2 F).card ≤ 1 :=
    card_pluckNormalForm_le (w := 1) le_rfl (by decide)
  obtain ⟨t, ht, ht0⟩ := exists_subset_of_mem_pluckNormalForm (p := 2) (s := {0})
    (show {0} ∈ F by decide)
  obtain ⟨u, hu, hu1⟩ := exists_subset_of_mem_pluckNormalForm (p := 2) (s := {1})
    (show {1} ∈ F by decide)
  obtain rfl : t = u := card_le_one.1 hcard t ht u hu
  obtain rfl : t = ∅ := eq_empty_of_forall_notMem fun x hx => by
    have h0 := mem_singleton.1 (ht0 hx)
    have h1 := mem_singleton.1 (hu1 hx)
    exact absurd (h0.symm.trans h1) (by decide)
  exact eq_singleton_iff_unique_mem.2 ⟨ht, fun x hx => card_le_one.1 hcard x hx ∅ ht⟩

/-! ### Valiant's depth reduction -/

/-- The directed path `0 → 1 → 2 → 3`. -/
private def pathEdges : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 2), (2, 3)}

-- Numbering the vertices grades the path with `2 ^ 2` levels.
private theorem isGrading_pathEdges : IsGrading pathEdges (2 ^ 2) fun v => v.val :=
  ⟨fun v => v.isLt, by decide⟩

-- The whole path has no grading with two levels.
private theorem not_isGrading_pathEdges (g : Fin 4 → ℕ) : ¬ IsGrading pathEdges 2 g := by
  rintro ⟨hlt, hE⟩
  have h01 := hE (0, 1) (by decide)
  have h12 := hE (1, 2) (by decide)
  have := hlt 2
  simp only at h01 h12
  omega

-- One round of depth reduction (`k = 2`, `r = 1`) removes at most `3 / 2` of the edges; since the
-- path has no two-level grading, it removes exactly one.
example : ∃ F ⊆ pathEdges, #F = 1 ∧ ∃ g : Fin 4 → ℕ, IsGrading (pathEdges \ F) 2 g := by
  obtain ⟨F, hF, hcard, g, hg⟩ := isGrading_pathEdges.exists_sdiff (r := 1) (by norm_num)
  refine ⟨F, hF, ?_, g, hg⟩
  have h3 : #pathEdges = 3 := by decide
  rcases Nat.eq_zero_or_pos #F with h | h
  · rw [card_eq_zero.1 h, sdiff_empty] at hg
    exact absurd hg (not_isGrading_pathEdges g)
  · omega

/-! ### Balls in graphs of bounded degree -/

-- In the 5-cycle, of maximum degree `2`, the closed ball of radius `1` has at most
-- `(2 + 1) ^ 1 = 3` vertices, and the ball `{4, 0, 1}` around `0` attains the bound.
example : #{v | (cycleGraph 5).edist 0 v ≤ (1 : ℕ)} = 3 := by
  refine le_antisymm (card_edist_le_le (fun _ => cycleGraph_degree_three_le.le) 0 1) ?_
  have hsub : ({0, 1, 4} : Finset (Fin 5)) ⊆
      ({v | (cycleGraph 5).edist 0 v ≤ (1 : ℕ)} : Finset (Fin 5)) := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rw [mem_filter]
    refine ⟨mem_univ v, ?_⟩
    rcases hv with rfl | rfl | rfl
    · simp
    · rw [edist_eq_one_iff_adj.2 (by decide)]
      simp
    · rw [edist_eq_one_iff_adj.2 (by decide)]
      simp
  exact le_trans (by decide : 3 ≤ #({0, 1, 4} : Finset (Fin 5))) (card_le_card hsub)

/-! ### Central binomial coefficients, hypergeometric, and binomial tails -/

-- Central binomial and tail bounds at `m = 3`, `n = 5`, `n = 99`, and hypergeometric / majority
-- vote bounds.
example :
    Nat.centralBinom 3 = 20 ∧
    Nat.centralBinom 3 ^ 2 * 7 ≤ 16 ^ 3 ∧
    Nat.choose 5 2 = 10 ∧
    Nat.choose 5 2 ^ 2 * 6 ≤ 4 ^ 5 ∧
    10 * (univ.filter fun S : Finset (Fin 99) => S.card ≤ 49).card ≤ 6 * 2 ^ 99 ∧
    ∑ J ∈ (range 4).powersetCard 2, #(range 2 ∩ J) =
      #(range 2) * (#(range 4) - 1).choose (2 - 1) ∧
    ∑ J ∈ (range 4).powersetCard 2, #(range 2 ∩ J) = 6 ∧
    2 * #{J ∈ (range 16).powersetCard 12 | #(range 12 ∩ J) < 4} ≤ Nat.choose 16 12 ∧
    #{x ∈ (range 4).powerset | #(range 3 ∩ x) ≤ 0} = 2 ∧
    2 ^ 3 * #{x ∈ (range 4).powerset | #(range 3 ∩ x) ≤ 0} ≤ 3 ^ 3 * 2 ^ 1 ∧
    (univ.filter fun ω : Fin (2 * 1) → Fin 3 =>
      (univ.filter fun i => ω i ∈ ({0, 1} : Finset (Fin 3))).card ≤ 1).card = 5 ∧
    9 ^ 1 * (univ.filter fun ω : Fin (2 * 1) → Fin 3 =>
      (univ.filter fun i => ω i ∈ ({0, 1} : Finset (Fin 3))).card ≤ 1).card ≤
      8 ^ 1 * Fintype.card (Fin 3) ^ (2 * 1) :=
  ⟨by decide, Nat.centralBinom_sq_mul_le 3,
    by decide, choose_half_sq_mul_le 5,
    by simpa using ten_mul_card_filter_card_le_le 99 0 (by norm_num),
    sum_card_inter_powersetCard (range_subset_range.2 (by norm_num)) (by norm_num),
    by decide,
    by
      simpa using two_mul_card_filter_card_inter_lt_le (s := range 16) (U := range 12) (ℓ := 12)
        (range_subset_range.2 (by norm_num)) (by simp) (by simp) (m := 4) (by simp),
    by decide,
    by
      simpa only [card_range] using
        two_pow_mul_card_filter_card_inter_le (range_subset_range.2 (by norm_num : 3 ≤ 4)) 0,
    by decide,
    card_filter_card_filter_le_le ({0, 1} : Finset (Fin 3)) (by decide) 1⟩

-- For `m ≥ 12` the bound gives `5 * C(2m, m) ≤ 4 ^ m`, since then `2m + 1 ≥ 25`.
example (m : ℕ) (hm : 12 ≤ m) : 5 * m.centralBinom ≤ 4 ^ m := by
  refine (Nat.pow_le_pow_iff_left (n := 2) (by norm_num)).1 ?_
  calc (5 * m.centralBinom) ^ 2 = m.centralBinom ^ 2 * 25 := by ring
    _ ≤ m.centralBinom ^ 2 * (2 * m + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 16 ^ m := Nat.centralBinom_sq_mul_le m
    _ = (4 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-! ### Rotation maps and the expander mixing lemma -/

/-- The 4-cycle as a rotation map: label `true` steps forward and arrives on label `false`. -/
private def cycleFour : RotationMap (Fin 4) Bool where
  rot p := if p.2 then (p.1 + 1, false) else (p.1 - 1, true)
  rot_involutive := by
    unfold Function.Involutive
    decide

private theorem isSimple_cycleFour : cycleFour.IsSimple :=
  ⟨by decide, by decide⟩

-- The simple graph of the 4-cycle is `2`-regular, one walk step averages over the two neighbors,
-- and the complete graph with loops on four vertices has `λ = 0`, so `e({0, 1}, {2}) = 2`.
example (f : Fin 4 → ℝ) :
    cycleFour.toSimpleGraph.IsRegularOfDegree 2 ∧
    cycleFour.walk f 0 = (f 1 + f 3) / 2 ∧
    #((RotationMap.complete (Fin 4)).interedges {0, 1} {2}) = 2 := by
  refine ⟨isSimple_cycleFour.isRegularOfDegree, ?_, ?_⟩
  · rw [isSimple_cycleFour.walk_apply_eq_sum_neighborFinset,
      show cycleFour.toSimpleGraph.neighborFinset 0 = {1, 3} by decide, sum_pair (by decide)]
    simp
  · have h := (RotationMap.complete (Fin 4)).abs_card_interedges_sub_le {0, 1} {2}
    rw [RotationMap.spectralExpansion_complete, zero_mul, zero_mul, zero_div,
      abs_nonpos_iff, sub_eq_zero] at h
    have h' : (#((RotationMap.complete (Fin 4)).interedges {0, 1} {2}) : ℝ) = 2 := by
      rw [h]
      simp
    exact_mod_cast h'

-- The affine plane over `ZMod 3` (nine vertices, degree three) has `λ ≤ √(1 / 3) < 1`, so every
-- nonempty set of at most four vertices has an edge leaving it.
example (S : Finset (ZMod 3 × ZMod 3)) (hS : S.Nonempty) (hS4 : 2 * #S ≤ 9) :
    0 < #((RotationMap.affinePlane (ZMod 3)).interedges S Sᶜ) := by
  have hcard : Fintype.card (ZMod 3 × ZMod 3) = 9 := by simp [ZMod.card]
  have h := (RotationMap.affinePlane (ZMod 3)).le_card_interedges_compl_of_two_mul_card_le
    (S := S) (hcard ▸ hS4)
  have hlam : (RotationMap.affinePlane (ZMod 3)).spectralExpansion < 1 := by
    refine (RotationMap.spectralExpansion_affinePlane_le (K := ZMod 3)).trans_lt ?_
    rw [Real.sqrt_lt' one_pos]
    simp only [ZMod.card, Nat.cast_ofNat, one_div, one_pow]
    norm_num
  have hS0 : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  have hpos : (0 : ℝ) < (1 - (RotationMap.affinePlane (ZMod 3)).spectralExpansion) *
      Fintype.card (ZMod 3) * #S / 2 := by
    have : (0 : ℝ) < Fintype.card (ZMod 3) := by simp [ZMod.card]
    have : (0 : ℝ) < 1 - (RotationMap.affinePlane (ZMod 3)).spectralExpansion := by linarith
    positivity
  exact_mod_cast hpos.trans_le h

/-- The 2-cycle, with both edges joining `0` and `1`. -/
private def cycleTwo : RotationMap (Fin 2) Bool where
  rot p := if p.2 then (p.1 + 1, false) else (p.1 - 1, true)
  rot_involutive := by
    unfold Function.Involutive
    decide

/-- Reducing the 4-cycle modulo two is a homomorphism onto the 2-cycle. -/
private def modTwo : RotationMap.Hom cycleFour cycleTwo where
  toFun v := if v.val % 2 = 0 then 0 else 1
  rot_map' := by decide

-- Walks lift along the homomorphism: `1` is reachable from the image of `0`, so some vertex
-- reachable from `0` in the 4-cycle maps to `1`.
example : ∃ v, cycleFour.toSimpleGraph.Reachable 0 v ∧ modTwo v = 1 :=
  modTwo.exists_reachable_apply_eq (u := 0) (Adj.reachable ⟨by decide, true, by decide⟩)

/-- Two disjoint edges, `0 — 1` and `2 — 3`. -/
private def twoEdges : RotationMap (Fin 4) Unit :=
  RotationMap.ofInvolutive ![1, 0, 3, 2] (by unfold Function.Involutive; decide)

-- `{0, 1}` is closed under taking neighbors, so `2` is not reachable from `0`: the graph is
-- disconnected, but the connected component of `0` is connected.
example : ¬ twoEdges.toSimpleGraph.Preconnected ∧
    (twoEdges.componentGraph 0).toSimpleGraph.Preconnected := by
  refine ⟨fun h => ?_, twoEdges.preconnected_componentGraph 0⟩
  have hS : ∀ v ∈ ({0, 1} : Set (Fin 4)), ∀ i, twoEdges.neighbor v i ∈ ({0, 1} : Set (Fin 4)) := by
    rintro v (rfl | rfl) i <;> simp [twoEdges]
  have := twoEdges.mem_of_reachable hS (by simp) (h 0 2)
  simp at this

/-! ### Stein–Lovász covering and transversal bounds -/

-- Separating the primary Stein–Lovász bound `N / a + (M / v) ln a` (and its harmonic form
-- `N / a + (M / v) (H_a - 1)`) from `H_a / p` on a non-degenerate `2 × 4` incidence matrix with no
-- zero rows or columns (`N = 2`, `M = 4`, `v = 1`, `a = 2`, `p = 1 / 4`): column `0` hits both
-- rows and columns `1, 2, 3` hit row `0`, giving `N / a + (H_2 - 1) / p = 3` and
-- `N / a + (ln 2) / p = 1 + 4 ln 2 < 6 = H_2 / p`.
example :
    let hit : Fin 4 → Fin 2 → Prop := fun s w => s = 0 ∨ w = 0
    (∃ G : Finset (Fin 4),
      (∀ w ∈ (univ : Finset (Fin 2)), ∃ s ∈ G, hit s w) ∧
        (G.card : ℝ) ≤ 3 ∧ (3 : ℝ) < (harmonic 2 : ℝ) / (1 / 4 : ℝ)) ∧
    ∃ G : Finset (Fin 4),
      (∀ w ∈ (univ : Finset (Fin 2)), ∃ s ∈ G, hit s w) ∧
        (G.card : ℝ) ≤ 1 + 4 * Real.log 2 ∧
          1 + 4 * Real.log 2 < (harmonic 2 : ℝ) / (1 / 4 : ℝ) := by
  let hit : Fin 4 → Fin 2 → Prop := fun s w => s = 0 ∨ w = 0
  have hdeg : ∀ w ∈ (univ : Finset (Fin 2)),
      (1 / 4 : ℝ) * Fintype.card (Fin 4) ≤ ((univ.filter (hit · w)).card : ℝ) := by
    intro w _
    have h1 : 1 ≤ (univ.filter (hit · w)).card := by
      revert w
      decide
    have h1R : (1 : ℝ) ≤ ((univ.filter (hit · w)).card : ℝ) := by exact_mod_cast h1
    simp only [Fintype.card_fin]
    linarith
  have hH2 : (harmonic 2 : ℝ) = 3 / 2 := by
    have h2 : harmonic 2 = 3 / 2 := by
      change harmonic (1 + 1) = 3 / 2
      rw [harmonic_succ, show (1 : ℕ) = 0 + 1 from rfl, harmonic_succ, harmonic_zero]
      norm_num
    rw [h2]
    norm_num
  have hcardW : (univ : Finset (Fin 2)).card = 2 := by decide
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hGcov, hGharm⟩ := exists_cover_card_le_card_div_add_harmonic_sub_one_div hit
      (p := 1 / 4) (a := 2) (by norm_num) (by decide) hdeg
    refine ⟨G, hGcov, ?_, ?_⟩
    · rw [hcardW, hH2] at hGharm
      norm_num at hGharm
      exact_mod_cast hGharm
    · rw [hH2]
      norm_num
  · obtain ⟨G, hGcov, hGlog⟩ := exists_cover_card_le_card_div_add_log_div hit
      (p := 1 / 4) (a := 2) (by norm_num) (by decide) hdeg
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    refine ⟨G, hGcov, ?_, ?_⟩
    · rw [hcardW] at hGlog
      norm_num at hGlog
      linarith
    · rw [hH2]
      linarith

-- Sharpness at `a = 1`: on `N = 1, M = 4, v = 1` (`p = 1 / 4`),
-- `exists_cover_card_le_card_div_add_log_div` yields `|G| ≤ 1`, strictly beating `H_1 / p = 4`; on
-- two disjoint pairs `{{0, 1}, {2, 3}}` in `Fin 4` (`v = 2`, `a = 1`),
-- `exists_transversal_card_le_one_add_log` yields the exact bound `|T| ≤ 2`, strictly beating
-- `2 * (1 + ln 2)`.
example :
    (∃ G : Finset (Fin 4),
      (∀ w ∈ ({0} : Finset (Fin 1)), ∃ s ∈ G, s = 0 ∧ w = 0) ∧
        (G.card : ℝ) ≤ 1 ∧ (1 : ℝ) < (harmonic 1 : ℝ) / (1 / 4 : ℝ)) ∧
    ∃ T ⊆ (univ : Finset (Fin 4)),
      (∀ A ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))), (T ∩ A).Nonempty) ∧
        (T.card : ℝ) ≤ 2 ∧ (2 : ℝ) < 2 * (1 + Real.log 2) := by
  refine ⟨?_, ?_⟩
  · let hit : Fin 4 → Fin 1 → Prop := fun s w => s = 0 ∧ w = 0
    have hdeg : ∀ w ∈ ({0} : Finset (Fin 1)),
        (1 / 4 : ℝ) * Fintype.card (Fin 4) ≤ ((univ.filter (hit · w)).card : ℝ) := by
      intro w hw
      rw [mem_singleton.1 hw, show (univ.filter (hit · (0 : Fin 1))).card = 1 by decide]
      simp only [Fintype.card_fin]
      norm_num
    obtain ⟨G, hGcov, hGcard⟩ := exists_cover_card_le_card_div_add_log_div hit
      (p := 1 / 4) (a := 1) (by norm_num) le_rfl hdeg
    have hH1 : (harmonic 1 : ℝ) = 1 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, harmonic_succ, harmonic_zero]
      norm_num
    refine ⟨G, hGcov, ?_, ?_⟩
    · simp only [card_singleton, Nat.cast_one, Real.log_one, zero_div, add_zero, div_one] at hGcard
      exact hGcard
    · rw [hH1]
      norm_num
  · let F : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}
    obtain ⟨T, hTX, hTcov, hTcard⟩ := exists_transversal_card_le_one_add_log
      (X := (univ : Finset (Fin 4))) (F := F) (by decide) (v := 2) (a := 1)
      (by decide) (by decide) (by decide)
    have hcard : (univ : Finset (Fin 4)).card = 4 := by decide
    rw [hcard] at hTcard
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact ⟨T, hTX, hTcov, hTcard.trans_eq (by norm_num), by linarith⟩

-- Non-uniform witness: on `F = {{0, 1}, {0, 1, 2}}` in `Fin 3` (`v = 2`, `a = 2`), vertex degrees
-- are non-constant (`deg(0) = 2 ≠ 1 = deg(2)`), so uniformity fails, yet
-- `exists_transversal_card_le_one_add_log` applies directly.
example :
    (¬ ∃ d : ℕ, ∀ x ∈ (univ : Finset (Fin 3)),
        (({{0, 1}, {0, 1, 2}} : Finset (Finset (Fin 3))).filter (x ∈ ·)).card = d) ∧
      ∃ T ⊆ (univ : Finset (Fin 3)),
        (∀ A ∈ ({{0, 1}, {0, 1, 2}} : Finset (Finset (Fin 3))), (T ∩ A).Nonempty) ∧
          (T.card : ℝ) ≤ (3 : ℝ) / 2 * (1 + Real.log 2) := by
  let F : Finset (Finset (Fin 3)) := {{0, 1}, {0, 1, 2}}
  refine ⟨?_, ?_⟩
  · rintro ⟨d, hd⟩
    have h0 : d = 2 := (hd 0 (mem_univ 0)).symm.trans (by decide)
    have h2 : d = 1 := (hd 2 (mem_univ 2)).symm.trans (by decide)
    omega
  · obtain ⟨T, hTX, hTcov, hTcard⟩ := exists_transversal_card_le_one_add_log
      (X := (univ : Finset (Fin 3))) (F := F) (by decide) (v := 2) (a := 2)
      (by decide) (by decide) (by decide)
    have hcard : (univ : Finset (Fin 3)).card = 3 := by decide
    rw [hcard] at hTcard
    exact ⟨T, hTX, hTcov, by simpa using hTcard⟩

-- Arbitrary threshold `a < max_s deg(s)`: on `W = univ : Finset (Fin 3)` and `S = Fin 4` with
-- `hit s w ↔ s = 0` (`p = 1 / 4`), test `0` hits `3 > 1` elements so `hmax` fails at `a = 1`, yet
-- `exists_cover_card_le_card_div_add_log_div` applies directly and gives `|G| ≤ 3`.
example :
    let hit : Fin 4 → Fin 3 → Prop := fun s _ => s = 0
    (¬ ∀ s : Fin 4, ((univ : Finset (Fin 3)).filter (hit s ·)).card ≤ 1) ∧
      ∃ G : Finset (Fin 4),
        (∀ w ∈ (univ : Finset (Fin 3)), ∃ s ∈ G, hit s w) ∧ (G.card : ℝ) ≤ 3 := by
  let hit : Fin 4 → Fin 3 → Prop := fun s _ => s = 0
  refine ⟨fun h => absurd (h 0) (by decide), ?_⟩
  have hdeg : ∀ w ∈ (univ : Finset (Fin 3)),
      (1 / 4 : ℝ) * Fintype.card (Fin 4) ≤ ((univ.filter (hit · w)).card : ℝ) := fun _ _ => by
    rw [show (univ.filter (fun s : Fin 4 => s = 0)).card = 1 by decide]
    norm_num
  obtain ⟨G, hGcov, hGcard⟩ := exists_cover_card_le_card_div_add_log_div hit
    (p := 1 / 4) (a := 1) (by norm_num) le_rfl hdeg
  exact ⟨G, hGcov, by simpa using hGcard⟩

/-! ### Dual polar arrays and the graph `C_2(2)` -/

-- The array of `C_2(2)` (`m = 2`, `q = 2`, `s = q ^ e = 2`): `15` vertices in shells of sizes
-- `1, 6, 8`, with `b = (6, 4, 0)` and `c = (0, 1, 3)`.
example : DualPolar.vertexCount 2 (2 : ℕ) 2 = 15 ∧
    (List.range 3).map (DualPolar.shellSize 2 (2 : ℕ) 2) = [1, 6, 8] ∧
    (List.range 3).map (DualPolar.b 2 (2 : ℕ) 2) = [6, 4, 0] ∧
    (List.range 3).map (DualPolar.c (2 : ℕ)) = [0, 1, 3] := by decide

-- Its eigenvalues are `6, 1, -3`, the numbers `a_j` are `0, 1, 3`, and the spectral gap is
-- `5 / 6 = 1 - 1 / 2 + (2 + 2) / (2 * 2 * 3)`.
example : (List.range 3).map (DualPolar.eigenvalue 2 (2 : ℤ) 2) = [6, 1, -3] ∧
    (List.range 3).map (DualPolar.a 2 (2 : ℤ) 2) = [0, 1, 3] := by decide

example : DualPolar.spectralGap 2 (2 : ℚ) 2 = 5 / 6 ∧
    1 - (2 : ℚ)⁻¹ < DualPolar.spectralGap 2 2 2 := by
  refine ⟨?_, DualPolar.one_sub_inv_lt_spectralGap 2 (by norm_num) (by norm_num) (by decide)⟩
  rw [DualPolar.spectralGap_eq 2 (by norm_num) (by norm_num) (by decide)]
  norm_num [Finset.sum_range_succ]

-- The eigenvectors are `(1, 1, 1)`, `(-12, -2, 3)` and `(4, -2, 1)`, multiples of the standard
-- sequences `(1, θ / 6, …)`; they are orthogonal for the weights `1, 6, 8` of the shells.
example : (List.range 3).map (DualPolar.eigenvector 2 (2 : ℤ) 2 0) = [1, 1, 1] ∧
    (List.range 3).map (DualPolar.eigenvector 2 (2 : ℤ) 2 1) = [-12, -2, 3] ∧
    (List.range 3).map (DualPolar.eigenvector 2 (2 : ℤ) 2 2) = [4, -2, 1] := by decide

example : ∀ j l : Fin 3, j ≠ l → ∑ i ∈ range 3, DualPolar.shellSize 2 (2 : ℤ) 2 i *
    DualPolar.eigenvector 2 2 2 j i * DualPolar.eigenvector 2 2 2 l i = 0 := by decide

-- Over `ℤ` (no field needed), `hasEigenvector_intersectionMatrix` verifies that `![-12, -2, 3]`
-- is a `1`-eigenvector of `C_2(2)`'s intersection matrix, `eigenvalue_strictAntiOn` orders its
-- spectrum, and `eigenvalue_self_eq_neg_eigenvalue_zero_iff` distinguishes `D_3(2)` (`s = 1`)
-- from `C_2(2)` (`s = 2`).
example :
    (DualPolar.intersectionMatrix 2 (2 : ℤ) 2).mulVec ![-12, -2, 3] = ![-12, -2, 3] ∧
    DualPolar.eigenvalue 2 (2 : ℤ) 2 2 < DualPolar.eigenvalue 2 (2 : ℤ) 2 0 ∧
    DualPolar.eigenvalue 3 (2 : ℤ) 1 3 = -DualPolar.eigenvalue 3 (2 : ℤ) 1 0 ∧
    DualPolar.eigenvalue 2 (2 : ℤ) 2 2 ≠ -DualPolar.eigenvalue 2 (2 : ℤ) 2 0 := by
  have hev := DualPolar.hasEigenvector_intersectionMatrix 2 (q := (2 : ℤ)) (s := 2)
    (by decide) (by decide : 1 ≤ 2)
  have hmem := Module.End.mem_eigenspace_iff.mp hev.1
  have h1 : DualPolar.eigenvalue 2 (2 : ℤ) 2 1 = 1 := by decide
  have hvec : (fun i : Fin 3 => DualPolar.eigenvector 2 (2 : ℤ) 2 1 i) = ![-12, -2, 3] := by
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Matrix.mulVecLin_apply, h1, hvec] using hmem
  · exact DualPolar.eigenvalue_strictAntiOn 2 (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact (DualPolar.eigenvalue_self_eq_neg_eigenvalue_zero_iff 3 (q := (2 : ℤ)) (s := 1)
      (by decide) (by decide)).mpr rfl
  · intro h
    have h21 : (2 : ℤ) = 1 :=
      (DualPolar.eigenvalue_self_eq_neg_eigenvalue_zero_iff 2 (q := (2 : ℤ)) (s := 2)
        (by decide) (by decide)).mp h
    omega

-- The Hermitian graph `²A_3(2)` (`m = 2`, `q = 4`, `s = q ^ (1 / 2) = 2`) has the parameters of
-- a strongly regular graph `(27, 10, 1, 5)`.
example : DualPolar.vertexCount 2 (4 : ℕ) 2 = 27 ∧ DualPolar.b 2 (4 : ℕ) 2 0 = 10 ∧
    DualPolar.a 2 (4 : ℤ) 2 1 = 1 ∧ DualPolar.c (4 : ℕ) 2 = 5 := by decide

-- `D_3(2)` (`s = 1`) is bipartite: `30` vertices and the symmetric spectrum `7, 2, -2, -7`.
example : DualPolar.vertexCount 3 (2 : ℕ) 1 = 30 ∧
    (List.range 4).map (DualPolar.eigenvalue 3 (2 : ℤ) 1) = [7, 2, -2, -7] := by decide

-- At `q = 1` and `s = 1` nothing divides by `q - 1`, and the array is that of the `4`-cube:
-- `2 ^ 4` vertices, `b_j = 4 - j`, `c_j = j` and eigenvalues `4 - 2 j`.
example : DualPolar.vertexCount 4 (1 : ℕ) 1 = 16 ∧
    (List.range 5).map (DualPolar.b 4 (1 : ℕ) 1) = [4, 3, 2, 1, 0] ∧
    (List.range 5).map (DualPolar.c (1 : ℕ)) = [0, 1, 2, 3, 4] ∧
    (List.range 5).map (DualPolar.eigenvalue 4 (1 : ℤ) 1) = [4, 2, 0, -2, -4] := by decide

end CslibFrontierTests.CombinatoricsExamples
