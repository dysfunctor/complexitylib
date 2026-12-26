/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Trellis.ForwardBackward
public import CslibFrontier.Foundations.Data.Code.TrellisRate
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Entropy.Guessing

/-!
# Symbol-by-symbol decoding on a trellis

Send a word of independent tags through a finite-state encoder and a memoryless channel, and let the
path end in a permitted set of states. The Viterbi algorithm finds a likeliest word. The algorithm
of Bahl, Cocke, Jelinek and Raviv (BCJR) instead finds, for each time, the probability of every tag
given the whole received word. This file proves that its output is exactly that probability. It also
proves that choosing the most probable tag is wrong least often at that time.

`Cslib.Code.Trellis.Encoder.sum_pathWeight_eq_forward_backward` gives the sums over paths. Here the
weight of a branch is the prior probability of its tag times the probability of the received output.

The source treats binary tags and a trellis that starts and ends in the zero state. Here the tags
form any finite type, their laws may change with time, the end is any set of states, and different
tags may lead to the same state. The channel has finitely many outputs, where the source also allows
densities. The source states the decoding rule (8.8–9) without the claim that it makes the fewest
errors, which is proved here.

## Main definitions

* `Cslib.Code.Trellis.Encoder.branchWeight`: the weight `γ` of a branch.
* `Cslib.Code.Trellis.Encoder.symbolWeight`: the weight the algorithm gives to a tag at a time.
* `Cslib.Code.Trellis.Encoder.symbolLaw`: the joint law of the received word and the tag at a time.

## Main results

* `Cslib.Code.Trellis.Encoder.conditionalSnd_symbolLaw`: normalized over the tags, the weights are
  the posterior probabilities.
* `Cslib.Code.Trellis.Encoder.symbolLaw_error_le`: choosing a tag of largest weight has the least
  probability of error among deterministic rules.

## References

* [J. G. Proakis and M. Salehi, *Digital Communications*][ProakisSalehi2008], §8.8, pp. 541–544
-/

public section

namespace Cslib.Code.Trellis.Encoder

open Cslib.Probability
open scoped ENNReal

variable {σ α β Y : Type*} [Finite Y] {n : ℕ} (G : Encoder σ α β)
  (s : σ) (p : Fin n → PMF α) (W : β → PMF Y)

/-- The weight of a branch at time `i`: the prior probability of its tag times the probability of
the output received at that time, [ProakisSalehi2008], (8.8–16). -/
@[expose] noncomputable def branchWeight (y : Fin n → Y) (i : Fin n) (t : σ) (a : α) : ℝ≥0∞ :=
  p i a * W (G.label t a) (y i)

private theorem pathWeight_branchWeight : ∀ {n : ℕ} (p : Fin n → PMF α) (y : Fin n → Y) (s : σ)
    (u : Fin n → α), G.pathWeight s (List.ofFn (G.branchWeight p W y)) (List.ofFn u) =
      (∏ i, p i (u i)) * PMF.pi (W ∘ G.encodeBlock s (List.Vector.ofFn u)) y
  | 0, p, y, s, u => by simp [pathWeight]
  | n + 1, p, y, s, u => by
    have h := pathWeight_branchWeight (fun i => p i.succ) (fun i => y i.succ) (G.tr s (u 0))
      (fun i => u i.succ)
    rw [List.ofFn_succ, List.ofFn_succ, pathWeight]
    refine (congrArg _ h).trans ?_
    simp only [PMF.pi_apply, Fin.prod_univ_succ, branchWeight]
    rw [mul_mul_mul_comm]
    rfl

variable (T : Set σ)

/-- The joint law of the received word and the tag at time `i`. The tags are independent with laws
`p`, conditioned on the path from `s` ending in `T`, and the labels of the path are sent over the
memoryless channel `W`. -/
@[expose] noncomputable def symbolLaw [Finite α]
    (h : ∃ u ∈ {u : Fin n → α | G.mtr s (List.ofFn u) ∈ T}, u ∈ (PMF.pi p).support) (i : Fin n) :
    PMF ((Fin n → Y) × α) :=
  ((PMF.pi p).filter _ h).bind fun u =>
    (PMF.pi (W ∘ G.encodeBlock s (List.Vector.ofFn u))).map (·, u i)

variable [Fintype α] [Fintype σ] [DecidableEq σ]

/-- The weight that the algorithm gives to tag `a` at time `i`, [ProakisSalehi2008], (8.8–9). The
forward recursion starts in state `s` and the backward recursion in the states of `T`. -/
@[expose] noncomputable def symbolWeight (y : Fin n → Y) (i : Fin n) (a : α) : ℝ≥0∞ :=
  ∑ t, G.forward (Pi.single s 1) ((List.ofFn (G.branchWeight p W y)).take i) t *
    G.branchWeight p W y i t a *
    G.backward (T.indicator 1) ((List.ofFn (G.branchWeight p W y)).drop (i + 1)) (G.tr t a)

variable (h : ∃ u ∈ {u : Fin n → α | G.mtr s (List.ofFn u) ∈ T}, u ∈ (PMF.pi p).support)

private theorem symbolLaw_apply (y : Fin n → Y) (i : Fin n) (a : α) :
    G.symbolLaw s p W T h i (y, a) = G.symbolWeight s p W T y i a *
      (∑' u, {u : Fin n → α | G.mtr s (List.ofFn u) ∈ T}.indicator (PMF.pi p) u)⁻¹ := by
  classical
  have hmap (u : Fin n → α) (q : PMF (Fin n → Y)) :
      q.map (·, u i) (y, a) = if u i = a then q y else 0 := by
    rw [PMF.map_apply, tsum_eq_single y (by simp +contextual [eq_comm])]
    simp [eq_comm]
  rw [symbolWeight, ← sum_pathWeight_eq_forward_backward]
  simp only [symbolLaw, PMF.bind_apply, hmap, PMF.filter_apply, tsum_fintype, Pi.single_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul,
    Finset.sum_filter, pathWeight_branchWeight, ← PMF.pi_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : G.mtr s (List.ofFn u) ∈ T <;> by_cases hi : u i = a <;> simp [hu, hi]
  ring

/-- **The forward–backward algorithm computes posterior probabilities**, [ProakisSalehi2008], §8.8.
Given a received word `y` that can occur, the probability that the tag at time `i` is `a` is its
`symbolWeight` divided by the sum of these weights over all tags. -/
theorem conditionalSnd_symbolLaw (y : Fin n → Y) (i : Fin n)
    (hy : y ∈ ((G.symbolLaw s p W T h i).map Prod.fst).support) (a : α) :
    PMF.conditionalSnd (G.symbolLaw s p W T h i) y a =
      G.symbolWeight s p W T y i a / ∑ b, G.symbolWeight s p W T y i b := by
  have hc : (∑' u, {u : Fin n → α | G.mtr s (List.ofFn u) ∈ T}.indicator (PMF.pi p) u)⁻¹ ≠ ∞ := by
    obtain ⟨u, hu, hp⟩ := h
    rw [ENNReal.inv_ne_top, Ne, tsum_eq_zero_iff, not_forall]
    exact ⟨u, by rwa [Set.indicator_of_mem hu]⟩
  have hc0 : (∑' u, {u : Fin n → α | G.mtr s (List.ofFn u) ∈ T}.indicator (PMF.pi p) u)⁻¹ ≠ 0 := by
    intro h0
    rw [PMF.mem_support_iff, PMF.map_fst_apply] at hy
    exact hy (by simp only [symbolLaw_apply, h0, mul_zero, tsum_zero])
  rw [PMF.conditionalSnd_apply _ _ hy, PMF.map_fst_apply, tsum_fintype]
  simp only [symbolLaw_apply, ← Finset.sum_mul]
  exact ENNReal.mul_div_mul_right _ _ hc0 hc

/-- **Symbol-by-symbol maximum a posteriori decoding.** Choosing for each received word a tag of
largest `symbolWeight` is the rule [ProakisSalehi2008], (8.8–9). It makes the tag at time `i` wrong
with the least probability among all deterministic rules, which the source does not state. -/
theorem symbolLaw_error_le (i : Fin n) (d : (Fin n → Y) → α)
    (hd : ∀ y a, G.symbolWeight s p W T y i a ≤ G.symbolWeight s p W T y i (d y))
    (g : (Fin n → Y) → α) :
    ((G.symbolLaw s p W T h i).toOuterMeasure {z | d z.1 ≠ z.2}).toReal ≤
      ((G.symbolLaw s p W T h i).toOuterMeasure {z | g z.1 ≠ z.2}).toReal :=
  PMF.errorProb_le_of_apply_le _ d g fun y => by
    rw [symbolLaw_apply, symbolLaw_apply]
    exact mul_le_mul_left (hd y _) _

end Cslib.Code.Trellis.Encoder
