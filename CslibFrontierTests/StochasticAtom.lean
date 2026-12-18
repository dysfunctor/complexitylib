/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

import CslibFrontier.Computability.LogSpaceDerandomization.SignedResidualBins
import CslibFrontier.Computability.LogSpaceDerandomization.SourceRelease
import CslibFrontier.Computability.LogSpaceDerandomization.StochasticAtom
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for stochastic atoms, signed residual bins, and source release

Concrete boundary witnesses across:
- `StochasticAtom`: 2-draw failing gate with normalizer `1/2`, exact mean, row support `< 2`,
  and dyadic bin weights
- `SignedResidualBins`: negative/oversized/zero residuals, top clipping vs fine-bin support,
  negative preparation clipping to `1/2`, raw-rank row gate, and distinct left-child substitution
- `SourceRelease`: sharp `f / u = 2` cost (`97/2` vs `97/4`) and nonzero concrete correction atom
-/

namespace CslibFrontierTests.StochasticAtom

section DenseAtomAndBins

open Finset Matrix Cslib.LogSpaceDerandomization Cslib Cslib.Probability
open scoped BigOperators

private noncomputable def k : ℝ → ℝ := fun d => if d ≤ 1 / 2 then 0 else d
private noncomputable def ρ : ℝ → ℝ := fun r => if r < 1 / 1000 then 1 else 0

private theorem ρ_eq_one (r : ℝ) (hr : r ≤ 1 / 2000) : ρ r = 1 := by
  unfold ρ; split_ifs with h
  · rfl
  · exact absurd (by linarith) h

private theorem ρ_eq_zero (r : ℝ) (hr : 1 / 1000 ≤ r) : ρ r = 0 := by
  unfold ρ; split_ifs with h
  · exact absurd hr (not_le.mpr h)
  · rfl

private abbrev Y : Bool → Fin 3 → Prop := fun s v => v = 1 ∨ (s = true ∧ v = 2)
private noncomputable def G : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 0, 0, 0; 0, 0, 0]

-- Two-draw atom: gate fails on `true`, normalizer is `1/2`, mean is exact `1`, row support `< 2`.
example : denseAtom Y Y k (fun _ => 1) ρ 2 1 G false 0 1 = 2 ∧
    denseAtom Y Y k (fun _ => 1) ρ 2 1 G true 0 1 = 0 ∧
    𝔼 s ∈ ({s | Y s 1} : Finset Bool),
      denseAtom Y Y k (fun _ => 1) ρ 2 1 G s 0 1 = k (G 0 1 / 1) := by
  have hrf : ({w | Y false w} : Finset (Fin 3)) = {1} := by decide
  have hrt : ({w | Y true w} : Finset (Fin 3)) = {1, 2} := by decide
  have hgf : rowGate ρ 2 1 G {w | Y false w} 0 = 1 := by
    have h : kthLargest 2 ({w | Y false w} : Finset (Fin 3)) (fun w => G 0 w / 1) = 0 := by
      refine le_antisymm (not_lt.mp fun hlt => ?_) kthLargest_nonneg
      have := (lt_kthLargest_iff (by norm_num) le_rfl).mp hlt
      rw [hrf] at this; exact absurd (this.trans (card_filter_le _ _)) (by simp)
    rw [rowGate, h]; exact ρ_eq_one 0 (by norm_num)
  have hgt : rowGate ρ 2 1 G {w | Y true w} 0 = 0 := by
    have h : 1 ≤ kthLargest 2 ({w | Y true w} : Finset (Fin 3)) (fun w => G 0 w / 1) := by
      rw [le_kthLargest_iff (by norm_num) (by norm_num), hrt]
      have : ({x ∈ ({1, 2} : Finset (Fin 3)) | (1 : ℝ) ≤ G 0 x / 1}) = {1, 2} := by
        ext x; fin_cases x <;> simp [G]
      rw [this]; rfl
    rw [rowGate]; exact ρ_eq_zero _ (by linarith)
  have hdraws : ({s | Y s 1} : Finset Bool) = univ := by decide
  have hnorm : atomNormalizer Y Y (fun _ => 1) ρ 2 1 G 0 1 = 1 / 2 := by
    rw [atomNormalizer, hdraws]
    simp only [atomPrep, one_mul, Fintype.expect_bool, hgt, hgf]; norm_num
  have hY : ∀ s, Y s 1 := fun _ => Or.inl rfl
  have hk : k (G 0 1 / 1) = 1 := by norm_num [k, G]
  have hfalse : denseAtom Y Y k (fun _ => 1) ρ 2 1 G false 0 1 = 2 := by
    simp only [denseAtom, hY false, ↓reduceIte, hnorm, hgf, hk]; norm_num
  have htrue : denseAtom Y Y k (fun _ => 1) ρ 2 1 G true 0 1 = 0 := by
    simp only [denseAtom, hY true, ↓reduceIte, hgt]; simp
  refine ⟨hfalse, htrue, ?_⟩
  rw [hdraws, Fintype.expect_bool, hfalse, htrue, hk]; norm_num

example (s : Bool) : #{y | denseAtom Y Y k (fun _ => 1) ρ 2 1 G s 0 y ≠ 0} < 2 :=
  card_filter_denseAtom_ne_zero_lt (fun _ _ h => h) (by norm_num)
    (fun d hd => by simp only [k, ite_eq_left_iff]; exact fun h => absurd hd h)
    (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 2) ρ_eq_zero s 0

private noncomputable def χ : ℝ → ℝ := fun t => max 0 (min 1 (2 * t - 1))
private noncomputable def b : ℕ → ℝ := fun k => (1 / 2) ^ k

example : binWeight χ b 0 (3 / 8) = 0 ∧ binWeight χ b 1 (3 / 8) = 1 / 2 ∧
    binWeight χ b 2 (3 / 8) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [binWeight, χ, b]

end DenseAtomAndBins

section SignedResidualBins

open Matrix Cslib.LogSpaceDerandomization Finset
open scoped BigOperators

private noncomputable def base : Matrix (Fin 2) (Fin 2) ℝ :=
  of fun x y => if x = 0 ∧ y = 1 then 1 else if x = 1 ∧ y = 0 then 100 else 0
private noncomputable def correction : Matrix (Fin 2) (Fin 2) ℝ :=
  of fun x y => if x = 0 ∧ y = 1 then 3 else 0
private noncomputable abbrev raw := CorrectionRowRecipe.residual base correction correction 0
private noncomputable def switch (d : ℝ) : ℝ := min 1 (max 0 (2 * d - 1))
private noncomputable def scales (i : ℕ) : ℝ := (1 / 2) ^ i
private noncomputable def route (w : ℝ) : ℝ := min 1 (max 0 (w / 4))
private noncomputable abbrev cutoff := boundedRoutedBinCutoff switch scales 3
private abbrev full (_ : Unit) (_ : Fin 2) : Prop := True
private noncomputable def prep (_ : Unit × Unit) : Matrix (Fin 2) (Fin 2) ℝ :=
  of fun x y => if x = y then 20 else -7

-- Signed/oversized/zero residuals, top clipping vs fine-bin vanishing, negative prep to `1/2`,
-- raw-rank row gate, and distinct left-child substitution.
example : raw 0 1 = -2 ∧ raw 1 0 = 100 ∧ raw 0 0 = 0 := by
  norm_num [CorrectionRowRecipe.residual, base, correction, Fin.sum_univ_two]

example : cutoff 0 route (raw 1 0) = 9 / 4 ∧ cutoff 0 route (raw 0 1) = 0 ∧
    cutoff 0 route (raw 0 0) = 0 ∧ cutoff 1 route (raw 1 0) = 0 := by
  norm_num [boundedRoutedBinCutoff, routedBinCutoff, Cslib.binWeight,
    switch, scales, route, CorrectionRowRecipe.residual, base, correction, Fin.sum_univ_two]

example :
    DenseRowRecipe.normalized (cutoff 0 route) (fun _ => 1) 1 1
      full full full raw prep ((), ()) 1 0 = 9 / 2 ∧
    DenseRowRecipe.normalized (cutoff 0 route) (fun _ => 1) 1 1
      full full full raw prep ((), ()) 0 0 = 0 ∧
    DenseRowRecipe.normalized (cutoff 0 route) (fun r => if r ≤ 4 then 1 else 0) 1 1
      full full full raw prep ((), ()) 1 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [DenseRowRecipe.normalized, CorrectionRowRecipe.normalizer, full, prep,
      boundedRoutedBinCutoff, routedBinCutoff, Cslib.binWeight, rowGate,
      switch, scales, route, CorrectionRowRecipe.residual, base, correction, Fin.sum_univ_two]
  · norm_num [DenseRowRecipe.normalized, boundedRoutedBinCutoff, routedBinCutoff,
      CorrectionRowRecipe.residual, base, correction, Fin.sum_univ_two]
  · norm_num [DenseRowRecipe.normalized, rowGate, kthLargest, full,
      CorrectionRowRecipe.residual, base, correction, Fin.sum_univ_two,
      Fin.univ_succ, filter_insert, filter_singleton]

example :
    ResidualBinTask.value switch scales 3 0 route (fun d => if 0 < d then 1 else 0)
      (fun _ => 1) 1 full full full (fun _ => base) (fun _ => correction) (fun _ => correction)
      (fun _ => 0) prep .preparation ((), ()) 0 1 = 0 ∧
    ResidualBinTask.value switch scales 3 0 route (fun _ => 1)
      (fun _ => 1) 1 full full full (fun _ => base) (fun _ => correction) (fun _ => correction)
      (fun _ => 0) prep .normalized ((), ()) 1 0 = 9 / 2 ∧
    ResidualBinTask.value switch scales 3 0 route (fun _ => 1)
      (fun _ => 1) 1 full full full (fun _ => base) (fun _ => correction)
      (fun _ => 0) (fun _ => base) prep .raw ((), ()) 0 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [ResidualBinTask.value, DenseRowRecipe.preparation, atomPrep, rowGate,
      scales, CorrectionRowRecipe.residual, base, correction, Fin.sum_univ_two]
  · norm_num [ResidualBinTask.value, DenseRowRecipe.normalized, CorrectionRowRecipe.normalizer,
      full, prep, boundedRoutedBinCutoff, routedBinCutoff, Cslib.binWeight, rowGate,
      switch, scales, route, CorrectionRowRecipe.residual, base, correction, Fin.sum_univ_two]
  · norm_num [ResidualBinTask.value, CorrectionRowRecipe.residual, base, correction,
      Fin.sum_univ_two]

end SignedResidualBins

section SourceRelease

open Finset Matrix Cslib.LogSpaceDerandomization Cslib
open scoped BigOperators

private def error (σ : Fin 2) (_ _ : Fin 2) : ℝ := if σ = 0 then 2 else 3

private noncomputable def releasedTableError : ℝ :=
  (2 * (1 / 2))⁻¹ * 𝔼 σ : Fin 2, ∑ x : Fin 2,
    ∑ z ∈ ({z | z = σ} : Finset (Fin 2)) with x = σ,
      ∑ y ∈ ({y | y = 0} : Finset (Fin 2)), |error σ z y| ^ 4

-- Sharp `f / u = 2` factor (`97/2 = 2 * 97/4`).
example : releasedTableError = 97 / 2 ∧
    rowNormPow 4 2 1 (fun σ z : Fin 2 => z = σ)
      (fun (_ : Fin 2) (y : Fin 2) => y = 0) error = 97 / 4 := by
  constructor <;>
    norm_num [releasedTableError, rowNormPow, error, expect_eq_sum_div_card, sum_filter,
      Fin.sum_univ_two, filter_eq']

-- Concrete nonzero correction atom (`atom ((), ()) 0 1 = 1` and vector mass `97/2`).
private def G2 (x z : Fin 2) : ℝ := if x = 0 ∧ z = 1 then 1 else 0
private noncomputable def score (v _ : ℝ) : ℝ := if v = 0 then 0 else 1
private noncomputable def gate (r : ℝ) : ℝ := if r < 1 then 1 else 0
private abbrev full2 (_ : Unit) (_ : Fin 2) : Prop := True
private noncomputable def atom (d : Unit × Unit) (x z : Fin 2) : ℝ :=
  correctionAtom score gate 3 2 1 G2 full2 full2 full2 id (fun _ => 1) (fun _ => 1) (fun _ => 1)
    d x z

example : atom ((), ()) 0 1 = 1 ∧
    (2 * (1 / 2) : ℝ)⁻¹ * 𝔼 σ : Fin 2, ∑ x : Fin 2,
      ∑ z ∈ (univ : Finset (Fin 2)) with atom ((), ()) x z ≠ 0, |error σ z 0| ^ 4 = 97 / 2 := by
  have hinc (z : Fin 2) : incomingGate score gate 3 2 1 G2 univ univ z = 1 := by
    have hcard : #{x : Fin 2 | 1 ≤ auxScore score 3 1 G2 univ x z} < 2 := by
      fin_cases z <;> norm_num [auxScore, score, G2, univ_fin2, filter_insert, filter_singleton]
    have hlt : kthLargest 2 univ (fun x => auxScore score 3 1 G2 univ x z) < 1 :=
      lt_of_not_ge fun h => hcard.not_ge ((le_kthLargest_iff (by decide) zero_lt_one).mp h)
    exact ite_eq_left hlt
  have hatom (d : Unit × Unit) (x z : Fin 2) : atom d x z = G2 x z := by
    have hnorm : correctionNormalizer score gate 3 2 1 G2 full2 full2 full2 (fun _ => 1)
        (fun _ => 1) x z = 1 := by
      simp [correctionNormalizer, correctionPrep, rowGate, full2, hinc]
    norm_num [atom, correctionAtom, rowGate, full2, hinc, hnorm]
  refine ⟨by rw [hatom]; norm_num [G2], ?_⟩
  simp only [hatom]
  norm_num [error, G2, expect_eq_sum_div_card, sum_filter, Fin.sum_univ_two, filter_eq']

end SourceRelease

end CslibFrontierTests.StochasticAtom
