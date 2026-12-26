/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Minimax
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Probability.PMF.UniformBridge

/-!
# Fixing coins on a finite set of inputs

Apply the averaging direction of Yao's principle [Yao1977] to the uniform law on a finite set.
The resulting deterministic strategy belongs to the support, so it retains any space, depth
or correctness guarantee that holds there. The strategy distribution may have infinite support.
The input set may be empty, in which case every strategy has zero failures.

## Main results

* `Cslib.Probability.PMF.exists_mem_support_card_filter_le` bounds the number of failures.
* `Cslib.Probability.PMF.exists_mem_support_sum_hammingDist_le` counts coordinate errors.
* `Cslib.Probability.exists_mem_support_le_card_filter` counts successes from an error bound.

## References

* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
-/

public section

variable {A X : Type*} {ε : ℝ}

namespace Cslib.Probability.PMF

/-- A strategy failing with probability at most `ε` on each input in `s` can be fixed to
a supported deterministic strategy failing on at most `|s| ε` inputs in `s`. -/
theorem exists_mem_support_card_filter_le
    (μ : PMF A) (s : Finset X) (bad : A → X → Prop) [∀ a, DecidablePred (bad a)]
    (h : ∀ x ∈ s, (μ.toOuterMeasure {a | bad a x}).toReal ≤ ε) :
    ∃ a ∈ μ.support, ((s.filter (bad a)).card : ℝ) ≤ s.card * ε := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · obtain ⟨a, ha⟩ := μ.support_nonempty
    exact ⟨a, ha, by simp⟩
  obtain ⟨a, ha, hle⟩ := exists_mem_support_toOuterMeasure_le μ (uniformOfFinset s hs) bad
    fun x hx => h x ((PMF.mem_support_uniformOfFinset_iff _ _).mp hx)
  exact ⟨a, ha, card_filter_le_of_toOuterMeasure_uniformOfFinset_le s hs (bad a) hle⟩

/-- Given a pointwise error bound for each coordinate of each word, one choice of coins
bounds the total Hamming distance to the target words. The same coins serve every input. -/
theorem exists_mem_support_sum_hammingDist_le [Fintype X] {ι : Type*} [Fintype ι]
    {Y : ι → Type*} [∀ i, DecidableEq (Y i)] (μ : PMF A) (target : X → ∀ i, Y i)
    (output : A → X → ∀ i, Y i)
    (h : ∀ x i, (μ.toOuterMeasure {a | output a x i ≠ target x i}).toReal ≤ ε) :
    ∃ a ∈ μ.support, (∑ x, (hammingDist (target x) (output a x) : ℝ)) ≤
      ε * Fintype.card ι * Fintype.card X := by
  obtain ⟨a, ha, hbad⟩ := exists_mem_support_card_filter_le μ (Finset.univ : Finset (X × ι))
    (fun a y => output a y.1 y.2 ≠ target y.1 y.2) fun y _ => h y.1 y.2
  refine ⟨a, ha, ?_⟩
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.card_univ, Fintype.card_prod] at hbad
  simpa only [hammingDist, Finset.card_filter, Nat.cast_sum, Nat.cast_mul, ne_comm, mul_comm,
    mul_left_comm, mul_assoc] using hbad

end Cslib.Probability.PMF

open Cslib.Probability in
/-- From a pointwise error bound, choose a supported strategy that succeeds on at least
`|s| (1 - ε)` inputs. -/
theorem Cslib.Probability.exists_mem_support_le_card_filter
    (μ : Convexity.StdSimplex ℝ A) (s : Finset X) (good : A → X → Prop)
    [∀ a, DecidablePred (good a)] (h : ∀ x ∈ s, μ.errorProb (fun a => good a x) ≤ ε) :
    ∃ a ∈ μ.weights.support, (s.card : ℝ) * (1 - ε) ≤ (s.filter (good a)).card := by
  obtain ⟨a, ha, hle⟩ := PMF.exists_mem_support_card_filter_le (PMF.ofStdSimplex μ) s
    (fun a x => ¬good a x) (ε := ε) fun x hx => by
      simpa only [PMF.toOuterMeasure_toReal_ofStdSimplex_setOf, not_not] using h x hx
  refine ⟨a, Finsupp.mem_support_iff.mpr fun hzero => ?_, ?_⟩
  · exact (PMF.mem_support_iff _ _).mp ha (by simp [hzero])
  rw [mul_sub, mul_one, sub_le_iff_le_add]
  exact (congrArg (Nat.cast : ℕ → ℝ) (Finset.card_filter_add_card_filter_not
    (s := s) (good a))).symm.trans_le (by rw [Nat.cast_add]; exact add_le_add le_rfl hle)
