/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

-- upstream: local-only (tests)
-- Non-module: `decide` unfolds `FrameChannel.eval` and `retentionBox`.

import CslibFrontier.Computability.LogSpaceDerandomization.PairwiseIndependentHash.FrameRetention
import CslibFrontier.Probability.PairwiseIndependentHash.FrameSubstitution
import Mathlib.Tactic.NormNum.Prime

/-!
# Tests for frame-conditioned retention and affine substitution

* Over `𝔽₃` with `H = r = 1`, frame conditioning breaks pairwise independence: joint retention is
  `1 / 3 ≠ (2 / 3) ^ 2`, within the pair bound `2 / 3`.
* Substituting `2 y + 1` over `𝔽₃` preserves joint retention (`2` of `6` channels), whereas the
  degenerate constant substitution `α = 0` changes it to `4` of `6`, showing `α ≠ 0` is essential.
* Frame-conditioned channels over `𝔽₅` drive the column detector.
-/

namespace CslibFrontierTests.FrameRetention

open Finset Matrix Cslib.LogSpaceDerandomization Cslib.Probability

private instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ### Frame density and failure of pairwise independence -/

example : frameDensity 3 2 1 = 8 / 9 := by
  rw [frameDensity_eq_prod (by norm_num)]
  norm_num

example : Fintype.card (Frame 3 2 2) = 48 := by
  rw [card_frame le_rfl]
  decide

private theorem frameDensity_three : frameDensity 3 1 1 = 2 / 3 := by
  rw [frameDensity_eq_prod le_rfl]
  norm_num

private theorem card_both :
    #{A : FrameChannel 3 1 1 | A.eval 0 ∈ retentionBox 3 1 2 ∧ A.eval 1 ∈ retentionBox 3 1 2} =
      2 := by
  decide

example :
    dens {A : FrameChannel 3 1 1 | A.eval 0 ∈ retentionBox 3 1 2 ∧ A.eval 1 ∈ retentionBox 3 1 2} =
      1 / 3 ∧ (1 / 3 : ℚ≥0) ≠ (2 / 3) ^ 2 := by
  refine ⟨?_, by norm_num⟩
  have hcard : Fintype.card (FrameChannel 3 1 1) = 6 := by decide
  rw [dens, card_both, hcard]
  norm_num

example :
    (dens {A : FrameChannel 3 1 1 |
      A.eval 0 ∈ retentionBox 3 1 2 ∧ A.eval 1 ∈ retentionBox 3 1 2} : ℝ) ≤ 2 / 3 := by
  have h := dens_eval_mem_and_eval_mem_le (P := 3) (H := 1) (r := 1) (L₁ := 2) (L₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (w := 0) (y := 1) (by decide)
  rw [frameDensity_three] at h
  norm_num at h
  exact h

private theorem channels :
    RetentionChannels
      (fun (s : FrameChannel 5 2 1) (v : ZMod 5) ↦
        frameRetains 5 2 ⌈(5 : ℕ) * (1 / 2 : ℝ)⌉₊ s (id v))
      (fun (s : FrameChannel 5 2 1) (v : ZMod 5) ↦
        frameRetains 5 2 ⌈(5 : ℕ) * (1 / 2 : ℝ)⌉₊ s (id v)) ((1 / 2) ^ 2)
      ((((⌈(5 : ℕ) * (1 / 2 : ℝ)⌉₊ : ℕ) : ℝ) / (5 : ℕ)) ^ 2) 1 (2 ^ 2) (2 ^ (2 + 1)) 8 :=
  retentionChannels_frameRetains_of_lt Function.injective_id (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

example (G : Matrix (ZMod 5) (ZMod 5) ℝ) (y : ZMod 5) :
    columnDetector
      (fun (s : FrameChannel 5 2 1) (v : ZMod 5) ↦
        frameRetains 5 2 ⌈(5 : ℕ) * (1 / 2 : ℝ)⌉₊ s (id v))
      (fun (s : FrameChannel 5 2 1) (v : ZMod 5) ↦
        frameRetains 5 2 ⌈(5 : ℕ) * (1 / 2 : ℝ)⌉₊ s (id v))
      (fun t ↦ min (max t 0) 1) (fun _ ↦ 1) 20 1 ((1 / 2) ^ 2) G y ≤ 1 / 4 := by
  refine not_lt.mp (mt (lt_card_of_lt_columnDetector channels (by norm_num)
    (fun t ↦ le_min (le_max_right _ _) zero_le_one) (fun t ↦ min_le_right _ _) (δ₀ := 0)
    (fun t ht ↦ by rw [max_eq_right ht, min_eq_left zero_le_one]) (fun _ ↦ le_rfl)
    (by norm_num)) fun h ↦ ?_)
  have hcard : (#({x | 0 * (1 / 2) ^ 2 < G x y} : Finset (ZMod 5)) : ℝ) ≤ 5 := by
    exact_mod_cast (card_le_univ _).trans (by simp)
  norm_num at h hcard
  linarith

/-! ### Affine substitution invariance and `α = 0` boundary failure -/

private def chan : FrameChannel 5 2 2 :=
  (![1, 2], ⟨![![1, 0], ![0, 1]], by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp [Fin.sum_univ_two] at h0 h1
    fin_cases i <;> simpa⟩)

example : (chan.affineSubst 1 (α := 2) (by decide)).eval 3 = ![3, 1] := by
  rw [FrameChannel.eval_affineSubst]
  decide

private abbrev Both (e : ZMod 3 → Fin 1 → ZMod 3) : Prop :=
  e 0 ∈ retentionBox 3 1 2 ∧ e 1 ∈ retentionBox 3 1 2

-- `α = 2` preserves joint retention (`2` of `6`), while `α = 0` changes it to `4` of `6`.
example :
    #{A : FrameChannel 3 1 1 | Both A.eval} = 2 ∧
    #{A : FrameChannel 3 1 1 | Both fun y ↦ A.eval (2 * y + 1)} = 2 ∧
    #{A : FrameChannel 3 1 1 | Both fun y ↦ A.eval (0 * y + 1)} = 4 := by
  decide

end CslibFrontierTests.FrameRetention
