/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.NormalizedAtomRows.Sharp
public import CslibFrontier.Computability.LogSpaceDerandomization.PolynomialAtomCutoffs
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyCutoffs
import Mathlib.Tactic.Linarith

/-!
# The row functions of the tasks without a second signal

The preparations, the detector scores and the auxiliary scores are functions of an entry and of a
rank. Each is a row function.

## Main results

* `exists_prep_rowFunction`, `exists_score_rowFunction`, `exists_aux_rowFunction`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib Cslib.RowCompression
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.NormalizedRow

variable (HP : FourthRootHierarchyParams 16 1 16 32 8)

/-- An entry function times the rank gate is a row function. -/
private theorem exists_gated_rowFunction {φ : ℝ → ℝ} {e T R L : ℝ} (hφ : RowEntry φ e T R L)
    (hmargin : 3 * HP.η₂ < e) (he : e ≤ T) : ∃ L' : ℝ,
    RowFunction (fun x _ q => φ x * HP.ρ q) e HP.η₂ HP.η T (2 * R) L' := by
  obtain ⟨Lρ, _, hr⟩ := exists_entryOutput_rowFunction HP
  have h := hr hφ hmargin he one_pos
  have heq (x q : ℝ) : φ x * HP.ρ q = entryOutput HP φ 1 x 1 q := by
    have hc : clip (1 / 1) = 1 := by norm_num [clip]
    rw [entryOutput, hc, div_one]
  set L' := 2 * L + 4 * R / 1 + 2 * R * Lρ
  have hL' : 0 ≤ L' := by
    have := (abs_nonneg _).trans (h.root_dist 0 0 0 1 0 0)
    simpa using this
  refine ⟨L', ⟨h.flat_pos, h.flat_lt, h.margin, h.entry_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun x _ q => by rw [heq]; exact h.nonneg _ _ _
  · exact fun hx => by rw [heq]; exact h.entry_zero hx
  · exact fun hq => by rw [heq]; exact h.gate_zero hq
  · exact fun hq hq' => by rw [heq, heq]; exact h.gate_flat hq hq'
  · exact fun hx hx' => by rw [heq, heq]; exact h.saturates hx hx'
  · intro x v q x' v' q'
    rw [heq, heq]
    refine (h.root_dist x 1 q x' 1 q').trans (mul_le_mul_of_nonneg_left ?_ hL')
    rw [sub_self, abs_zero, add_zero]
    linarith [abs_nonneg (v - v')]
  · exact fun x _ q => by rw [heq]; exact h.root_le _ _ _

private theorem eta_lt : 3 * HP.η₂ < HP.δ₀ := by linarith [HP.η₂_lt]

private theorem delta_lt : HP.δ₀ < HP.θ / 100 := HP.δ₀_lt_δ₁.trans HP.δ₁_lt

/-- A switch is an entry function. -/
private theorem exists_switch_rowEntry {α β : ℝ} (h : α < β) : ∃ L : ℝ,
    RowEntry (polynomialSwitch4 α β) α β 1 L := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_polynomialSwitch4_root α β
  exact ⟨K, ⟨polynomialSwitch4_nonneg α β, fun d hd => polynomialSwitch4_of_le h hd,
    fun d d' hd hd' => by rw [polynomialSwitch4_of_ge h hd, polynomialSwitch4_of_ge h hd'],
    fun d => Real.rpow_le_one (polynomialSwitch4_nonneg _ _ _) (polynomialSwitch4_le_one _ _ _)
      (by norm_num),
    fun d d' => by simpa [Real.dist_eq] using hK.dist_le_mul d d'⟩⟩

/-- **The preparations are row functions.** -/
theorem exists_prep_rowFunction : ∃ L : ℝ, RowFunction
    (fun x _ q => polynomialPrepCutoff4 HP.θ x * HP.ρ q) (HP.θ / 2) HP.η₂ HP.η HP.θ 2 L := by
  have hθ := HP.θ_pos
  obtain ⟨L, hL⟩ := exists_switch_rowEntry (α := HP.θ / 2) (β := 3 * HP.θ / 4) (by linarith)
  have hL' : RowEntry (polynomialPrepCutoff4 HP.θ) (HP.θ / 2) HP.θ 1 L :=
    ⟨hL.nonneg, hL.zero, fun d d' hd hd' => hL.saturates d d' (by linarith) (by linarith),
      hL.root_le, hL.root_dist⟩
  have h := exists_gated_rowFunction HP hL' (by linarith [eta_lt HP, delta_lt HP]) (by linarith)
  simpa using h

/-- **The scores of the detectors are row functions.** -/
theorem exists_score_rowFunction : ∃ L : ℝ, RowFunction
    (fun x _ q => HP.ϕ x * HP.ρ q) HP.δ₀ HP.η₂ HP.η HP.θ 2 L := by
  obtain ⟨⟨K, hK⟩, _⟩ := HP.cutoff_roots HP.ϕ (by simp)
  have hδ : HP.δ₁ ≤ HP.θ := by linarith [HP.δ₁_lt, HP.θ_pos]
  have hϕ : RowEntry HP.ϕ HP.δ₀ HP.θ 1 K := ⟨HP.ϕ_nonneg, HP.ϕ_zero,
    fun d d' hd hd' => by rw [HP.ϕ_one d (hδ.trans hd), HP.ϕ_one d' (hδ.trans hd')],
    fun d => Real.rpow_le_one (HP.ϕ_nonneg d) (HP.ϕ_le_one d) (by norm_num),
    fun d d' => by simpa [Real.dist_eq] using hK.dist_le_mul d d'⟩
  have h := exists_gated_rowFunction HP hϕ (eta_lt HP)
    (by linarith [delta_lt HP, HP.θ_pos])
  simpa using h

/-- **The auxiliary scores are row functions.** -/
theorem exists_aux_rowFunction : ∃ L : ℝ, RowFunction
    (fun x _ q => polynomialAuxCutoff4 HP.θ x q) (HP.θ / 8) (HP.θ / 50) (HP.θ / 100) HP.θ 1 L := by
  have hθ := HP.θ_pos
  obtain ⟨L, hL, h⟩ := exists_abs_polynomialAuxCutoff4_root_sub_le HP.θ
  refine ⟨L, ⟨by linarith, by linarith, by linarith, by linarith,
    fun x _ q => polynomialAuxCutoff4_nonneg _ _ _,
    fun hx => polynomialAuxCutoff4_eq_zero_of_entry_le hθ hx,
    fun hq => polynomialAuxCutoff4_eq_zero_of_rank_ge hθ hq, fun hq hq' => ?_, fun hx hx' => ?_,
    fun x v q x' v' q' => ?_, fun x _ q => ?_⟩⟩
  · rw [polynomialAuxCutoff4_of_rank_le hθ hq, polynomialAuxCutoff4_of_rank_le hθ hq']
  · unfold polynomialAuxCutoff4
    rw [polynomialSwitch4_of_ge (α := HP.θ / 8) (β := HP.θ / 4) (by linarith)
        (le_trans (by linarith) hx),
      polynomialSwitch4_of_ge (α := HP.θ / 8) (β := HP.θ / 4) (by linarith)
        (le_trans (by linarith) hx')]
  · refine (h x q x' q').trans (mul_le_mul_of_nonneg_left ?_ hL)
    linarith [abs_nonneg (v - v')]
  · exact Real.rpow_le_one (polynomialAuxCutoff4_nonneg _ _ _) (polynomialAuxCutoff4_le_one _ _ _)
      (by norm_num)

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
