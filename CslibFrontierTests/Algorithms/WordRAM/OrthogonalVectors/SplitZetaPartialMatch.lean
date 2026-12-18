/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch

/-!
# Tests and non-vacuity witnesses for `SplitZetaPartialMatch`

Exercises positive and negative `PartialMatch` instances, ragged-length `List Bool` and
`List WildcardSym` boundary cases, `pmToOV` count/decision preservation, concrete finite
admissible-width execution witnesses (`FitsWidth`, `AutoFitsWidth`, `OVFitsWidth`, `InputFits`,
and `ExecutesList` instantiation at `w = 16`), and concrete subquadratic exponent witnesses
(`c = 3 / 2 < log_3 6`).
-/

public section

namespace CslibFrontierTests.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch

open Cslib.Algorithms.WordRAM.OrthogonalVectors
open Cslib.Complexity
open Cslib.WordRAM

/-! ## 1. Concrete positive, negative, and ragged-boundary `PartialMatch` & `pmToOV` witnesses -/

/-- Non-trivial ragged instance: database vectors of lengths `0`, `2`, `3`, and queries of lengths
`1`, `3`, `4` exercising implicit trailing `false` database bits and trailing `.star` query bits. -/
def sampleRaggedYes : PartialMatchInstance where
  dim := 3
  db := [[], [true, false], [true, true, false]]
  queries :=
    [ [.zero]                                  -- matches `[]` (`x[0] = false`)
    , [.one, .star, .zero]                     -- matches `[true, false]` and `[true, true, false]`
    , [.zero, .zero, .zero, .one]              -- matches none (requires `x[3] = true`)
    , [.star, .one, .zero]                     -- matches `[true, true, false]`
    ]

/-- Negative instance (`sampleNo ∉ PartialMatch`) with non-empty database and non-empty queries. -/
def sampleNo : PartialMatchInstance where
  dim := 3
  db := [[true, false, true], [false, true, false]]
  queries := [[.zero, .zero, .star], [.one, .one, .one]]

example : sampleRaggedYes ∈ PartialMatch := by decide

example : sampleNo ∉ PartialMatch := by decide

example : sharpPartialMatch sampleRaggedYes = [1, 2, 0, 1] := by decide

example : sharpPartialMatch sampleNo = [0, 0] := by decide

example : sharpOV (pmToOV sampleRaggedYes) = [1, 2, 0, 1] := by decide

example : pmToOV sampleRaggedYes ∈ OV :=
  (pmToOV_mem_OV_iff sampleRaggedYes).mpr (by decide)

example : pmToOV sampleNo ∉ OV :=
  mt (pmToOV_mem_OV_iff sampleNo).mp (by decide)

example : OV.dim (pmToOV sampleRaggedYes) ≤ 2 * pmEffectiveDim sampleRaggedYes :=
  dim_pmToOV_le sampleRaggedYes

/-! ## 2. Concrete Word-RAM width-admissibility and `ExecutesList` execution witnesses -/

example : sampleRaggedYes.FitsWidth 2 16 ∧ InputFits 16 (sampleRaggedYes.encodeFlat 2) := by
  have hfit : sampleRaggedYes.FitsWidth 2 16 := by decide
  exact ⟨hfit, sampleRaggedYes.inputFits 2 hfit⟩

example : sampleRaggedYes.AutoFitsWidth 16 ∧ InputFits 16 sampleRaggedYes.encodeAutoFlat := by
  have hfit : sampleRaggedYes.AutoFitsWidth 16 := by decide
  exact ⟨hfit, sampleRaggedYes.autoInputFits hfit⟩

/-- Concrete ragged `#OV` instance for testing `sharpOV`, `OVFitsWidth`, and
`exists_sharpOV_zeta_program`. -/
def sampleOVPair : OVInstance :=
  ⟨[[true, false, false], [], [false, true, true]],
   [[false, true, false], [false, false, false], [true, true]]⟩

example : sharpOV sampleOVPair = [2, 3, 1] := by decide

example : OVFitsWidth sampleOVPair 16 ∧ InputFits 16 (encodeOVFlat sampleOVPair) := by
  have hfit : OVFitsWidth sampleOVPair 16 := by decide
  exact ⟨hfit, ovInputFits sampleOVPair hfit⟩

/-- Concrete non-vacuous execution witness instantiating
`exists_sharpPartialMatch_splitZeta_program` on `sampleRaggedYes` at word width `w = 16`,
producing a halting `ExecutesList` run returning `[1, 2, 0, 1]`. -/
example : ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ (p : PartialMatchInstance × ℕ) => p.1.encodeFlat p.2)
        (fun p _ =>
          C * (p.1.db.length * (pmEffectiveDim p.1 + 1) +
            (min p.2 (pmEffectiveDim p.1) + 1) * 3 ^ min p.2 (pmEffectiveDim p.1) *
              2 ^ (pmEffectiveDim p.1 - min p.2 (pmEffectiveDim p.1)) +
            p.1.queries.length *
              (pmEffectiveDim p.1 + 2 ^ (pmEffectiveDim p.1 - min p.2 (pmEffectiveDim p.1)) + 1) +
            1))
        (fun p w => p.1.FitsWidth p.2 w)
        (fun p => sharpPartialMatch p.1) ∧
      ∃ steps, ExecutesList 16 prog (.init (sampleRaggedYes.encodeFlat 2)) [1, 2, 0, 1] steps ∧
        steps ≤ C * 160 := by
  obtain ⟨r, C, prog, hnw, hrf, hcomp⟩ := exists_sharpPartialMatch_splitZeta_program
  have hfit : sampleRaggedYes.FitsWidth 2 16 := by decide
  obtain ⟨steps, hexec, htime⟩ :=
    hcomp (sampleRaggedYes, 2) 16 hfit (sampleRaggedYes.inputFits 2 hfit)
  dsimp only at hexec
  have hout : sharpPartialMatch sampleRaggedYes = [1, 2, 0, 1] := by decide
  rw [hout] at hexec
  exact ⟨r, C, prog, hnw, hrf, hcomp, steps, hexec, htime⟩

/-- Concrete non-vacuous execution witness instantiating `exists_sharpPartialMatch_subquad_program`
on `sampleRaggedYes` at word width `w = 16`. -/
example : ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ I => I.encodeAutoFlat)
        (fun I _ =>
          C * (I.db.length * (pmEffectiveDim I + 1) +
            (I.optimalSplitDim + 1) * 3 ^ I.optimalSplitDim *
              2 ^ (pmEffectiveDim I - I.optimalSplitDim) +
            I.queries.length *
              (pmEffectiveDim I + 2 ^ (pmEffectiveDim I - I.optimalSplitDim) + 1) + 1))
        PartialMatchInstance.AutoFitsWidth
        sharpPartialMatch ∧
      ∃ steps, ExecutesList 16 prog (.init sampleRaggedYes.encodeAutoFlat) [1, 2, 0, 1] steps ∧
        steps ≤ C * 116 := by
  obtain ⟨r, C, prog, hnw, hrf, hcomp⟩ := exists_sharpPartialMatch_subquad_program
  have hfit : sampleRaggedYes.AutoFitsWidth 16 := by decide
  obtain ⟨steps, hexec, htime⟩ := hcomp sampleRaggedYes 16 hfit (sampleRaggedYes.autoInputFits hfit)
  have hout : sharpPartialMatch sampleRaggedYes = [1, 2, 0, 1] := by decide
  rw [hout] at hexec
  exact ⟨r, C, prog, hnw, hrf, hcomp, steps, hexec, htime⟩

/-- Concrete non-vacuous execution witness instantiating `exists_sharpOV_zeta_program` on
`sampleOVPair` at word width `w = 16`, returning `[2, 3, 1]`. -/
example : ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ p => encodeOVFlat p)
        (fun p _ =>
          C * (p.left.length * (OV.dim p + 1) + (OV.dim p + 1) * 2 ^ OV.dim p +
            p.right.length * (OV.dim p + 1) + 1))
        OVFitsWidth
        sharpOV ∧
      ∃ steps, ExecutesList 16 prog (.init (encodeOVFlat sampleOVPair)) [2, 3, 1] steps ∧
        steps ≤ C * 57 := by
  obtain ⟨r, C, prog, hnw, hrf, hcomp⟩ := exists_sharpOV_zeta_program
  have hfit : OVFitsWidth sampleOVPair 16 := by decide
  obtain ⟨steps, hexec, htime⟩ := hcomp sampleOVPair 16 hfit (ovInputFits sampleOVPair hfit)
  have hout : sharpOV sampleOVPair = [2, 3, 1] := by decide
  rw [hout] at hexec
  exact ⟨r, C, prog, hnw, hrf, hcomp, steps, hexec, htime⟩

/-! ## 3. Concrete subquadratic moderate-dimension witnesses (`c = 3 / 2 > log_3 4`, `< log_3 6`) -/

/-- Non-trivial moderate-dimension regime `c = 3 / 2 = 1.5` (strictly above naive ternary Yates
`2 log_3 2 ≈ 1.2619`, strictly below `log_3 6 ≈ 1.6309`): verifies `3 / 2 < Real.logb 3 6` and
the strict subquadratic exponent `< 2`. -/
theorem three_halves_lt_logb_three_six : (3 : ℝ) / 2 < Real.logb 3 6 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  have hsq : ((3 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) < (6 : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

example : max (1 : ℝ) (1 + (3 : ℝ) / 2 - Real.logb 3 2) < 2 :=
  splitZeta_exponent_lt_two three_halves_lt_logb_three_six

/-- Concrete finite instance satisfying `(pmEffectiveDim I : ℝ) ≤ (3 / 2) * Real.logb 2 N` (`N = 8`,
`log_2 8 = 3`, `d = 4 ≤ 4.5`), exercising `splitZeta_optimal_time_le_rpow`. -/
def sampleLogDimPM : PartialMatchInstance where
  dim := 4
  db := [[true, false, true, false], [false, false, true, true], [true, true, false, false]]
  queries := [[.one, .star, .one, .zero], [.star, .zero, .star, .one], [.zero, .one, .zero, .zero]]

example :
    let d := pmEffectiveDim sampleLogDimPM
    let d1 := sampleLogDimPM.optimalSplitDim
    let N := sampleLogDimPM.db.length + sampleLogDimPM.queries.length + 2
    sampleLogDimPM.db.length * (d + 1) + (d1 + 1) * 3 ^ d1 * 2 ^ (d - d1) +
        sampleLogDimPM.queries.length * (d + 2 ^ (d - d1) + 1) + 1 ≤
      6 * (d + 2) * ⌈(N : ℝ) ^ max (1 : ℝ) (1 + (3 : ℝ) / 2 - Real.logb 3 2)⌉₊ := by
  refine splitZeta_optimal_time_le_rpow sampleLogDimPM ?_
  have hd : pmEffectiveDim sampleLogDimPM = 4 := by decide
  have hN : sampleLogDimPM.db.length + sampleLogDimPM.queries.length + 2 = 8 := by decide
  have hlog : Real.logb 2 (8 : ℝ) = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [hd, Nat.cast_ofNat, hN, Nat.cast_ofNat, hlog]
  norm_num

example :
    let d := OV.dim sampleOVPair
    let N := sampleOVPair.left.length + sampleOVPair.right.length + 2
    sampleOVPair.left.length * (d + 1) + (d + 1) * 2 ^ d + sampleOVPair.right.length * (d + 1) + 1 ≤
      3 * (d + 1) * ⌈(N : ℝ) ^ max (1 : ℝ) (3 / 2)⌉₊ := by
  refine sharpOV_zeta_time_le_rpow sampleOVPair ?_
  have hd : OV.dim sampleOVPair = 3 := by decide
  have hN : sampleOVPair.left.length + sampleOVPair.right.length + 2 = 8 := by decide
  have hlog : Real.logb 2 (8 : ℝ) = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  rw [hd, Nat.cast_ofNat, hN, Nat.cast_ofNat, hlog]
  norm_num

end CslibFrontierTests.Algorithms.WordRAM.OrthogonalVectors.SplitZetaPartialMatch
