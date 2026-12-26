/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.MachineLearning.UniformLearning.DecisionTreeClass
public import CslibFrontier.MachineLearning.UniformLearning.LowDegree
import CslibFrontier.Computability.DecisionTree.Truncate
import CslibFrontier.Foundations.BooleanAnalysis.Concentration
import CslibFrontier.Foundations.BooleanAnalysis.Monotone
import CslibFrontier.Tactic.LinarithCast

/-!
# Classes learned by the low-degree algorithm

The following statistical bounds for [O'Donnell, Corollaries 3.32–3.35][ODonnell2014]
hold for arbitrary failure probability `δ > 0`. The circuit versions in
`UniformLearning.LowDegreeTime` apply these bounds to the output of a single
polynomial-time machine, including enumeration of the masks.

## Main results

* `lowDegreeLearner_learns_totalInfluence_le` uses the influence bound of Proposition 3.2.
* `lowDegreeLearner_learns_monotone` uses total influence at most the square root of the dimension.
* `lowDegreeLearner_learns_noiseSensitivity_le` uses the noise bound of Proposition 3.3.
* `lowDegreeLearner_learns_decisionTreeClass` uses the truncation bound of Proposition 3.17.

## Usage

For decision trees, a function `f : (ι → Bool) → Bool` enters
`UniformLearning.decisionTreeClass ι s` through a tree `t` with `t.Computes f` and
`t.leafCount ≤ s`; any tree may be used, including one that repeats a query. Choose the degree
`t` with `2 s ≤ ε 2 ^ (t + 1)`, for instance `t = ⌈log₂ (s / ε)⌉`, and the number of examples `m`
from the bound in `UniformLearning.lowDegreeLearner_learns_decisionTreeClass`, for instance its
`Nat.ceil`. The checked client
[`CslibFrontierTests/UniformLearningDecisionTree.lean`](https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontierTests/UniformLearningDecisionTree.lean)
puts the conjunction of two of three bits in the class of trees with three leaves and applies the
sample step at degree `3` with error and confidence `1 / 2`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open BitString Finset PACLearning

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sample bound for [O'Donnell, Corollary 3.32][ODonnell2014].
With `ε (t + 1) ≥ 2 K`,
`lowDegreeLearner` of degree `t` from `m ≥ (4 N / ε) log (2 N / δ)` uniform random examples learns
the Boolean functions whose total influence, read as signs, is at most `K`, with error `ε` and
confidence `1 - δ`; only the number of examples, the error and the confidence are certified. -/
theorem lowDegreeLearner_learns_totalInfluence_le {K ε δ : ℝ} {t m : ℕ} (hε : 0 < ε) (hδ : 0 < δ)
    (ht : 2 * K ≤ ε * (t + 1))
    (hm : 4 * #{S : Finset ι | #S ≤ t} / ε * Real.log (2 * #{S : Finset ι | #S ≤ t} / δ) ≤ m) :
    Learns (lowDegreeLearner ι t m) {f | totalInfluence (fun x => signVal (f x)) ≤ K} ε δ :=
  lowDegreeLearner_learns hε hδ hm fun _ hf =>
    sum_fourierCoeff_sq_le_of_totalInfluence_le hf (by linarith)

/-- Sample bound for [O'Donnell, Corollary 3.33][ODonnell2014].
With `ε (t + 1) ≥ 2 √n`,
`lowDegreeLearner` of degree `t` from `m ≥ (4 N / ε) log (2 N / δ)` uniform random examples learns
the monotone Boolean functions of `n` coordinates, with error `ε` and confidence `1 - δ`; only the
number of examples, the error and the confidence are certified. -/
theorem lowDegreeLearner_learns_monotone {ε δ : ℝ} {t m : ℕ} (hε : 0 < ε) (hδ : 0 < δ)
    (ht : 2 * √(Fintype.card ι) ≤ ε * (t + 1))
    (hm : 4 * #{S : Finset ι | #S ≤ t} / ε * Real.log (2 * #{S : Finset ι | #S ≤ t} / δ) ≤ m) :
    Learns (lowDegreeLearner ι t m) {f | Monotone f} ε δ :=
  (lowDegreeLearner_learns_totalInfluence_le hε hδ ht hm).mono
    (fun _ hf => totalInfluence_le_sqrt_card_of_monotone hf) le_rfl le_rfl

/-- Sample bound for [O'Donnell, Corollary 3.34][ODonnell2014].
For a noise rate
`η ≤ 1 / 2` with `η (t + 1) ≥ 1`, `lowDegreeLearner` of degree `t` from
`m ≥ (4 N / ε) log (2 N / δ)` uniform random examples learns the Boolean functions of noise
sensitivity at most `ε / 6` at rate `η`, with error `ε` and confidence `1 - δ`; only the number of
examples, the error and the confidence are certified. -/
theorem lowDegreeLearner_learns_noiseSensitivity_le {η ε δ : ℝ} {t m : ℕ} (hε : 0 < ε)
    (hδ : 0 < δ) (hη : η ≤ 1 / 2) (ht : 1 ≤ η * (t + 1))
    (hm : 4 * #{S : Finset ι | #S ≤ t} / ε * Real.log (2 * #{S : Finset ι | #S ≤ t} / δ) ≤ m) :
    Learns (lowDegreeLearner ι t m) {f | noiseSensitivity η f ≤ ε / 6} ε δ :=
  lowDegreeLearner_learns hε hδ hm fun f (hf : noiseSensitivity η f ≤ ε / 6) =>
    (sum_fourierCoeff_sq_le_three_mul_noiseSensitivity hη ht f).trans (by linarith)

/-- Sample bound for [O'Donnell, Corollary 3.35][ODonnell2014].
With
`2 s ≤ ε 2 ^ (t + 1)`, `lowDegreeLearner` of degree `t` from `m ≥ (4 N / ε) log (2 N / δ)` uniform
random examples learns the functions computed by decision trees with at most `s` leaves, with error
`ε` and confidence `1 - δ`; only the number of examples, the error and the confidence are
certified. The book's size is the number of leaves of a tree that never repeats a query; here `s`
bounds `leafCount` of any tree, which gives the same class because pruning removes repeated queries
without adding leaves (`DecisionTree.leafCount_prune_le`). -/
theorem lowDegreeLearner_learns_decisionTreeClass {s t m : ℕ} {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (ht : 2 * s ≤ ε * 2 ^ (t + 1))
    (hm : 4 * #{S : Finset ι | #S ≤ t} / ε * Real.log (2 * #{S : Finset ι | #S ≤ t} / δ) ≤ m) :
    Learns (lowDegreeLearner ι t m) (decisionTreeClass ι s) ε δ :=
  lowDegreeLearner_learns hε hδ hm fun _ ⟨T, hT, hs⟩ => by
    rw [← DecisionTree.computes_iff.1 hT]
    refine (DecisionTree.sum_fourierCoeff_sq_le_leafCount_div _ (by simp) T t).trans ?_
    rw [div_le_div_iff₀ (by positivity) two_pos]
    cast_linarith

end Cslib.MachineLearning.UniformLearning
