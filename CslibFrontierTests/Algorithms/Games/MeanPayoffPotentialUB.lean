/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.Games.MeanPayoffPotentialUB
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete non-vacuity witnesses for `MeanPayoffPotentialUB`

Exercises every public definition and theorem in
`CslibFrontier.Algorithms.Games.MeanPayoffPotentialUB` on concrete finite 1-player and 2-player
games (both Player-0 winning and Player-1 negative-cycle games, a zero-weight game illustrating
the `+ 1` term in `liftedOutDegreeSum_le`, and a fractional `1 / 2` cycle-mean graph).
-/

public section

namespace CslibFrontierTests.Algorithms.Games.MeanPayoffPotentialUB

open Cslib.Algorithms.Games.MeanPayoff

/-- A 3-vertex 2-player game where Player 0 wins from every vertex with non-trivial progress
measure values `(1, 2, 0)`. -/
def winGame : MeanPayoffGame 3 where
  owner
    | ⟨0, _⟩ => Player.zero
    | ⟨1, _⟩ => Player.one
    | ⟨2, _⟩ => Player.zero
  edges
    | ⟨0, _⟩ => [⟨⟨2, by omega⟩, -1⟩, ⟨⟨1, by omega⟩, -2⟩]
    | ⟨1, _⟩ => [⟨⟨0, by omega⟩, -1⟩, ⟨⟨2, by omega⟩, 1⟩]
    | ⟨2, _⟩ => [⟨⟨2, by omega⟩, 0⟩, ⟨⟨0, by omega⟩, -2⟩]
  maxWeight := 2
  edges_nonempty u := by fin_cases u <;> simp
  weight_bound u e he := by
    fin_cases u <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl <;> decide)

/-- A 3-vertex 2-player game where Player 1 forces a negative cycle from vertices `0` and `1`
(`0 → 1 → 0` of weight `-1`), while Player 0 wins from vertex `2` (`2 → 2` of weight `+1`). -/
def mixedGame : MeanPayoffGame 3 where
  owner
    | ⟨0, _⟩ => Player.zero
    | ⟨1, _⟩ => Player.one
    | ⟨2, _⟩ => Player.zero
  edges
    | ⟨0, _⟩ => [⟨⟨1, by omega⟩, -1⟩]
    | ⟨1, _⟩ => [⟨⟨0, by omega⟩, 0⟩, ⟨⟨2, by omega⟩, 1⟩]
    | ⟨2, _⟩ => [⟨⟨2, by omega⟩, 1⟩, ⟨⟨0, by omega⟩, -1⟩]
  maxWeight := 1
  edges_nonempty u := by fin_cases u <;> simp
  weight_bound u e he := by
    fin_cases u
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide

/-- A 2-vertex 1-player digraph whose unique simple cycle `0 → 1 → 0` has mean `1 / 2`. -/
def halfCycleGame : MeanPayoffGame 2 where
  owner _ := Player.one
  edges
    | ⟨0, _⟩ => [⟨⟨1, by omega⟩, 2⟩]
    | ⟨1, _⟩ => [⟨⟨0, by omega⟩, -1⟩]
  maxWeight := 2
  edges_nonempty u := by fin_cases u <;> simp
  weight_bound u e he := by
    fin_cases u <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at he
       subst he
       decide)

/-- A 1-vertex zero-weight self-loop game (`W = 0`, `G.cap = 0`, `G.totalEdges = 1`). -/
def zeroWeightGame : MeanPayoffGame 1 where
  owner _ := Player.one
  edges _ := [⟨⟨0, by omega⟩, 0⟩]
  maxWeight := 0
  edges_nonempty _ := by simp
  weight_bound _ e he := by
    simp only [List.mem_singleton] at he
    subst he
    decide

/-! ### Exact progress-measure and cycle-mean witnesses via the public specification -/

/-- Exact progress-measure values `(1, 2, 0)` for `winGame`. -/
def winMeasure : Fin 3 → WithTop ℕ
  | ⟨0, _⟩ => WithTop.some 1
  | ⟨1, _⟩ => WithTop.some 2
  | ⟨2, _⟩ => WithTop.some 0

/-- `winMeasure` is a valid small energy progress measure on `winGame`. -/
theorem winMeasure_valid : IsValidProgressMeasure winGame winMeasure := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · fin_cases v <;> exact Or.inl (WithTop.coe_le_coe.mpr (by decide))
  · fin_cases v
    · exact ⟨⟨⟨2, by omega⟩, -1⟩, by simp [winGame], by simp [winMeasure, energyValidEdge]⟩
    · intro e he
      simp only [winGame, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [winMeasure, energyValidEdge]
    · exact ⟨⟨⟨2, by omega⟩, 0⟩, by simp [winGame], by simp [winMeasure, energyValidEdge]⟩

/-- `leastProgressMeasure winGame` equals `(1, 2, 0)`. -/
theorem winGame_least_eq : leastProgressMeasure winGame = winMeasure := by
  have hle := leastProgressMeasure_le winMeasure_valid
  have hval := leastProgressMeasure_isValid winGame
  have h2 : leastProgressMeasure winGame ⟨2, by omega⟩ = WithTop.some 0 := by
    have h2le := hle ⟨2, by omega⟩
    cases hm2 : leastProgressMeasure winGame ⟨2, by omega⟩ with
    | top =>
      rw [hm2, winMeasure] at h2le
      exact absurd (top_le_iff.mp h2le) WithTop.coe_ne_top
    | coe a =>
      rw [hm2, winMeasure, WithTop.coe_le_coe] at h2le
      exact congrArg WithTop.some (Nat.eq_zero_of_le_zero h2le)
  have h0 : leastProgressMeasure winGame ⟨0, by omega⟩ = WithTop.some 1 := by
    have h0le := hle ⟨0, by omega⟩
    cases hm0 : leastProgressMeasure winGame ⟨0, by omega⟩ with
    | top =>
      rw [hm0, winMeasure] at h0le
      exact absurd (top_le_iff.mp h0le) WithTop.coe_ne_top
    | coe a =>
      rw [hm0, winMeasure, WithTop.coe_le_coe] at h0le
      have hc0 : ∃ e ∈ ([⟨⟨2, by omega⟩, -1⟩, ⟨⟨1, by omega⟩, -2⟩] : List (Edge 3)),
          energyValidEdge (leastProgressMeasure winGame ⟨0, by omega⟩) e.weight
            (leastProgressMeasure winGame e.target) := hval.2 ⟨0, by omega⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc0
      rcases hc0 with ⟨e, rfl | rfl, hve⟩
      · dsimp only at hve
        rw [hm0, h2] at hve
        dsimp only [energyValidEdge] at hve
        exact congrArg WithTop.some (by omega)
      · dsimp only at hve
        cases hm1 : leastProgressMeasure winGame ⟨1, by omega⟩ with
        | top =>
          rw [hm0, hm1] at hve
          exact False.elim hve
        | coe b =>
          rw [hm0, hm1] at hve
          dsimp only [energyValidEdge] at hve
          omega
  have h1 : leastProgressMeasure winGame ⟨1, by omega⟩ = WithTop.some 2 := by
    have h1le := hle ⟨1, by omega⟩
    cases hm1 : leastProgressMeasure winGame ⟨1, by omega⟩ with
    | top =>
      rw [hm1, winMeasure] at h1le
      exact absurd (top_le_iff.mp h1le) WithTop.coe_ne_top
    | coe b =>
      rw [hm1, winMeasure, WithTop.coe_le_coe] at h1le
      have hve := hval.2 ⟨1, by omega⟩ ⟨⟨0, by omega⟩, -1⟩ (by simp [winGame])
      rw [hm1, h0] at hve
      dsimp only [energyValidEdge] at hve
      exact congrArg WithTop.some (by omega)
  funext u
  fin_cases u
  · exact h0
  · exact h1
  · exact h2

example : winGame.cap = 4 ∧ winGame.totalEdges = 6 := ⟨rfl, rfl⟩

private theorem mixedGame_not_win_0 :
    ¬ ∃ σ : Fin 3 → Edge 3, Player0WinsSimpleCycles mixedGame σ ⟨0, by omega⟩ := by
  rintro ⟨σ, hσv, hσw⟩
  have hσ0 : σ ⟨0, by omega⟩ = ⟨⟨1, by omega⟩, -1⟩ := by
    have hmem := hσv ⟨0, by omega⟩ rfl
    simpa [mixedGame] using hmem
  let c : List (Edge 3) := [⟨⟨1, by omega⟩, -1⟩, ⟨⟨0, by omega⟩, 0⟩]
  have hc : IsStratSimpleCycle mixedGame σ ⟨0, by omega⟩ c := by
    refine ⟨⟨⟨by simp [mixedGame], fun _ => hσ0.symm⟩,
      ⟨⟨by simp [mixedGame], fun h => by simp [mixedGame] at h⟩, trivial⟩⟩,
      by simp [c], rfl, by decide⟩
  have hw := hσw [] c trivial hc
  simp [c, walkWeight] at hw

private theorem mixedGame_not_win_1 :
    ¬ ∃ σ : Fin 3 → Edge 3, Player0WinsSimpleCycles mixedGame σ ⟨1, by omega⟩ := by
  rintro ⟨σ, hσv, hσw⟩
  have hσ0 : σ ⟨0, by omega⟩ = ⟨⟨1, by omega⟩, -1⟩ := by
    have hmem := hσv ⟨0, by omega⟩ rfl
    simpa [mixedGame] using hmem
  let p : List (Edge 3) := [⟨⟨0, by omega⟩, 0⟩]
  let c : List (Edge 3) := [⟨⟨1, by omega⟩, -1⟩, ⟨⟨0, by omega⟩, 0⟩]
  have hp : IsStratWalkFrom mixedGame σ ⟨1, by omega⟩ p :=
    ⟨⟨by simp [mixedGame], fun h => by simp [mixedGame] at h⟩, trivial⟩
  have hc : IsStratSimpleCycle mixedGame σ (walkEnd ⟨1, by omega⟩ p) c := by
    refine ⟨⟨⟨by simp [mixedGame, p, walkEnd], fun _ => hσ0.symm⟩,
      ⟨⟨by simp [mixedGame], fun h => by simp [mixedGame] at h⟩, trivial⟩⟩,
      by simp [c], rfl, by decide⟩
  have hw := hσw p c hp hc
  simp [c, walkWeight] at hw

private theorem mixedGame_least_2 :
    leastProgressMeasure mixedGame ⟨2, by omega⟩ = WithTop.some 0 := by
  let g : Fin 3 → WithTop ℕ
    | ⟨0, _⟩ => ⊤
    | ⟨1, _⟩ => ⊤
    | ⟨2, _⟩ => WithTop.some 0
  have hg : IsValidProgressMeasure mixedGame g := by
    refine ⟨fun v => ?_, fun v => ?_⟩
    · fin_cases v
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (WithTop.coe_le_coe.mpr (Nat.zero_le _))
    · fin_cases v
      · exact ⟨⟨⟨1, by omega⟩, -1⟩, by simp [mixedGame], trivial⟩
      · intro _ _
        trivial
      · exact ⟨⟨⟨2, by omega⟩, 1⟩, by simp [mixedGame], by simp [g, energyValidEdge]⟩
  have hle := leastProgressMeasure_le hg ⟨2, by omega⟩
  cases hm2 : leastProgressMeasure mixedGame ⟨2, by omega⟩ with
  | top =>
    rw [hm2] at hle
    exact absurd (top_le_iff.mp hle) WithTop.coe_ne_top
  | coe a =>
    rw [hm2] at hle
    exact congrArg WithTop.some (Nat.eq_zero_of_le_zero (WithTop.coe_le_coe.mp hle))

example : leastProgressMeasure mixedGame ⟨0, by omega⟩ = ⊤ := by
  by_contra hne
  exact mixedGame_not_win_0
    ((leastProgressMeasure_ne_top_iff_player0WinsSimpleCycles mixedGame ⟨0, by omega⟩).mp hne)

example : leastProgressMeasure mixedGame ⟨1, by omega⟩ = ⊤ := by
  by_contra hne
  exact mixedGame_not_win_1
    ((leastProgressMeasure_ne_top_iff_player0WinsSimpleCycles mixedGame ⟨1, by omega⟩).mp hne)

/-- The unique simple cycle `0 → 1 → 0` of `halfCycleGame`, with mean `1 / 2`. -/
def halfCycle : List (Edge 2) :=
  [⟨⟨1, by omega⟩, 2⟩, ⟨⟨0, by omega⟩, -1⟩]

/-- `halfCycle` is a simple cycle in `halfCycleGame`. -/
theorem halfCycle_isSimpleCycle :
    IsSimpleCycle halfCycleGame ⟨0, by omega⟩ halfCycle :=
  ⟨by simp [IsWalkFrom, halfCycle, halfCycleGame], by simp [halfCycle], rfl, by decide⟩

/-- The Karp minimum cycle mean of `halfCycleGame` is `1 / 2`. -/
theorem halfCycleGame_karp_eq :
    karpMinCycleMean halfCycleGame (by omega) = (1 : ℚ) / 2 := by
  apply le_antisymm
  · have hle := karpMinCycleMean_le_cycleMean halfCycleGame (by omega) ⟨0, by omega⟩
      halfCycle halfCycle_isSimpleCycle
    simpa [cycleMean, halfCycle, walkWeight] using hle
  · refine (threshold_le_karpMinCycleMean_iff_exists_potential halfCycleGame (by omega) 1 2
      (by omega)).mpr ⟨fun u => if u.val = 0 then 0 else 3, fun u e he => ?_⟩
    fin_cases u <;>
      (simp only [thresholdGame, halfCycleGame, List.map_cons, List.map_nil,
        List.mem_singleton] at he
       subst he
       decide)

/-! ### Concrete non-vacuity witnesses for public predicates and helpers -/

example : IsCapped 4 (WithTop.some 4) ∧ IsCapped 4 ⊤ ∧ ¬ IsCapped 4 (WithTop.some 5) :=
  ⟨Or.inl (WithTop.coe_le_coe.mpr le_rfl), Or.inr rfl, by
    rintro (h | h)
    · exact absurd (WithTop.coe_le_coe.mp h) (by omega)
    · exact WithTop.coe_ne_top h⟩
example : energyRank 4 (WithTop.some 2) = 2 ∧ energyRank 4 ⊤ = 5 := ⟨rfl, rfl⟩
example : energyValidEdge (WithTop.some 1) (-1) (WithTop.some 0) ∧
    ¬ energyValidEdge (WithTop.some 0) (-1) (WithTop.some 0) := by
  simp [energyValidEdge]
example : IsAllowedEdge winGame (inducedStrategy0 winGame (leastProgressMeasure winGame))
    ⟨1, by omega⟩ ⟨⟨0, by omega⟩, -1⟩ :=
  ⟨by simp [winGame], fun h => by simp [winGame] at h⟩

/-! ### Concrete non-vacuity witnesses exercising winning/losing separation and traces -/

private def shiftedMeasure : Fin 3 → WithTop ℕ
  | ⟨0, _⟩ => WithTop.some 2
  | ⟨1, _⟩ => WithTop.some 3
  | ⟨2, _⟩ => WithTop.some 1

example : ∀ u : Fin 3, leastProgressMeasure winGame u ≤ shiftedMeasure u := by
  intro u
  have hvalid : IsValidProgressMeasure winGame shiftedMeasure := by
    refine ⟨fun v => ?_, fun v => ?_⟩
    · fin_cases v <;> exact Or.inl (WithTop.coe_le_coe.mpr (by decide))
    · fin_cases v
      · exact ⟨⟨⟨2, by omega⟩, -1⟩, by simp [winGame], by simp [shiftedMeasure, energyValidEdge]⟩
      · intro e he
        simp only [winGame, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp [shiftedMeasure, energyValidEdge]
      · exact ⟨⟨⟨2, by omega⟩, 0⟩, by simp [winGame], by simp [shiftedMeasure, energyValidEdge]⟩
  exact leastProgressMeasure_le hvalid u

example : ¬ ∃ g : Fin 3 → WithTop ℕ,
    IsValidProgressMeasure mixedGame g ∧ g ⟨0, by omega⟩ ≠ ⊤ := by
  rw [← leastProgressMeasure_ne_top_iff_exists_progressMeasure,
    leastProgressMeasure_ne_top_iff_player0WinsSimpleCycles]
  exact mixedGame_not_win_0

example : ∃ σ : Fin 3 → Edge 3, Player0WinsSafePrefix mixedGame σ ⟨2, by omega⟩ := by
  refine (leastProgressMeasure_ne_top_iff_player0WinsSafePrefix mixedGame ⟨2, by omega⟩).mp ?_
  rw [mixedGame_least_2]
  exact WithTop.coe_ne_top

example : ¬ ∃ σ : Fin 3 → Edge 3, Player0WinsSafePrefix mixedGame σ ⟨1, by omega⟩ := by
  rw [← leastProgressMeasure_ne_top_iff_player0WinsSafePrefix,
    leastProgressMeasure_ne_top_iff_player0WinsSimpleCycles]
  exact mixedGame_not_win_1

private theorem winGame_mem_liftTrace_0 : (⟨0, by omega⟩ : Fin 3) ∈ liftTrace winGame := by
  refine (mem_liftTrace_iff_leastProgressMeasure_ne_zero winGame ⟨0, by omega⟩).mpr ?_
  rw [winGame_least_eq]
  decide

example : (⟨1, by omega⟩ : Fin 3) ∈ liftTrace winGame ∧
    (⟨2, by omega⟩ : Fin 3) ∉ liftTrace winGame := by
  constructor
  · refine (mem_liftTrace_iff_leastProgressMeasure_ne_zero winGame ⟨1, by omega⟩).mpr ?_
    rw [winGame_least_eq]
    decide
  · rw [mem_liftTrace_iff_leastProgressMeasure_ne_zero, winGame_least_eq]
    decide

example : ¬ IsValidProgressMeasure winGame (fun _ => ((0 : ℕ) : WithTop ℕ)) := by
  rw [← liftTrace_eq_nil_iff]
  exact List.ne_nil_of_mem winGame_mem_liftTrace_0

private theorem zeroWeightGame_liftTrace_eq_nil : liftTrace zeroWeightGame = [] := by
  refine (liftTrace_eq_nil_iff zeroWeightGame).mpr ⟨fun _ => Or.inl le_rfl, fun u e he => ?_⟩
  simp only [zeroWeightGame, List.mem_singleton] at he
  subst he
  simp [energyValidEdge]

example : liftedOutDegreeSum zeroWeightGame = 0 := by
  simp [liftedOutDegreeSum, zeroWeightGame_liftTrace_eq_nil]

private theorem outDegree_le_sum_of_mem {n : ℕ} (G : MeanPayoffGame n) {u : Fin n}
    {L : List (Fin n)} (hu : u ∈ L) :
    (G.edges u).length ≤ (L.map fun v => (G.edges v).length).sum := by
  induction L with
  | nil => cases hu
  | cons v tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hu with rfl | htl
    · exact Nat.le_add_right _ _
    · exact le_trans (ih htl) (Nat.le_add_left _ _)

example : 0 < liftedOutDegreeSum winGame := by
  have hle : (winGame.edges ⟨0, by omega⟩).length ≤ liftedOutDegreeSum winGame :=
    outDegree_le_sum_of_mem winGame winGame_mem_liftTrace_0
  have hdeg : (winGame.edges ⟨0, by omega⟩).length = 2 := rfl
  omega

example : (liftTrace winGame).count ⟨1, by omega⟩ ≤ 2 := by
  have h := liftTrace_count_le_rank winGame ⟨1, by omega⟩
  rwa [winGame_least_eq, winMeasure, energyRank, WithTop.untopD_coe] at h

example : liftedOutDegreeSum zeroWeightGame ≤ 1 := by
  simpa [zeroWeightGame, MeanPayoffGame.totalEdges] using liftedOutDegreeSum_le zeroWeightGame

example : IsValidPotential halfCycleGame (bellmanFordPotential halfCycleGame) :=
  (karpMinCycleMean_nonneg_iff_bellmanFordPotential halfCycleGame (by omega)).mp (by
    rw [halfCycleGame_karp_eq]
    norm_num)

private theorem isSimpleCycle_of_strat_halfCycleGame {σ : Fin 2 → Edge 2} {u : Fin 2}
    {c : List (Edge 2)} (hc : IsStratSimpleCycle halfCycleGame σ u c) :
    IsSimpleCycle halfCycleGame u c := by
  have hw : ∀ v p, IsStratWalkFrom halfCycleGame σ v p → IsWalkFrom halfCycleGame v p := by
    intro v p hp
    induction p generalizing v with
    | nil => trivial
    | cons e rest ih => exact ⟨hp.1.1, ih e.target hp.2⟩
  exact ⟨hw u c hc.1, hc.2⟩

/-- Even on a positive-mean cycle, a zero denominator is not a winning threshold. -/
example (p : ℤ) : ¬ ∃ σ, Player0WinsThreshold halfCycleGame p 0 σ ⟨0, by omega⟩ := by
  rintro ⟨σ, hq, _⟩
  exact lt_irrefl 0 hq

example : leastProgressMeasure (thresholdGame halfCycleGame 1 2) ⟨0, by omega⟩ ≠ ⊤ := by
  refine (player0WinsThreshold_iff_leastProgressMeasure_ne_top halfCycleGame 1 2 (by omega)
    ⟨0, by omega⟩).mp ⟨fun _ => ⟨⟨0, by omega⟩, 0⟩, by decide,
      fun u hu => by simp [halfCycleGame] at hu, fun pwalk c _ hc => ?_⟩
  have hcm := karpMinCycleMean_le_cycleMean halfCycleGame (by omega) _ c
    (isSimpleCycle_of_strat_halfCycleGame hc)
  rw [halfCycleGame_karp_eq] at hcm
  norm_num
  exact hcm

example : leastProgressMeasure (thresholdGame halfCycleGame 1 1) ⟨0, by omega⟩ = ⊤ := by
  by_contra hne
  rcases (player0WinsThreshold_iff_leastProgressMeasure_ne_top halfCycleGame 1 1 (by omega)
    ⟨0, by omega⟩).mpr hne with ⟨σ, _, _, hwin⟩
  have hc_strat : IsStratSimpleCycle halfCycleGame σ ⟨0, by omega⟩ halfCycle :=
    ⟨⟨⟨by simp [halfCycleGame], fun h => by simp [halfCycleGame] at h⟩,
      ⟨⟨by simp [halfCycleGame], fun h => by simp [halfCycleGame] at h⟩, trivial⟩⟩,
      by simp [halfCycle], rfl, by decide⟩
  have hle := hwin [] halfCycle trivial hc_strat
  simp [cycleMean, halfCycle, walkWeight] at hle
  norm_num at hle

example : IsValidPotential (thresholdGame halfCycleGame 1 2)
    (bellmanFordPotential (thresholdGame halfCycleGame 1 2)) :=
  (threshold_le_karpMinCycleMean_iff_bellmanFordPotential halfCycleGame (by omega) 1 2
    (by omega)).mp (by
    rw [halfCycleGame_karp_eq]
    norm_num)

example : ¬ IsValidPotential (thresholdGame halfCycleGame 1 1)
    (bellmanFordPotential (thresholdGame halfCycleGame 1 1)) := by
  intro h
  have hle := (threshold_le_karpMinCycleMean_iff_bellmanFordPotential halfCycleGame (by omega) 1 1
    (by omega)).mpr h
  rw [halfCycleGame_karp_eq] at hle
  norm_num at hle

end CslibFrontierTests.Algorithms.Games.MeanPayoffPotentialUB
