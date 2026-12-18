/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.ReverseInfluenceSampling.Sampling

/-!
# Reverse influence sampling as an oracle program

In Algorithm 1 of [BorgsBrautbarChayesLucier2016], arXiv:1212.0884v5, §3, p. 6,
a completed traversal is retained even if it uses the last of the budget. Draw the
next root only when the budget remains positive. The input rows are padded when
empty as in `rrRow`. We extend the stopping rule to budget zero by drawing no samples.
The result is indexed by an upper bound on the number of draws. Unused coordinates
contain the empty set, which cannot be a reverse sample.

We compare the output law with applying greedy to the random prefix of an independent
tape. The tape occurs only in the analysis. The program requests individual edge
trials with the original real-valued probabilities. Machine time is outside this result.

## Main definitions

* `rrBuild` generates samples until the budget is exhausted.
* `reverseInfluenceSampling` applies greedy selection to the completed samples.

## Main results

* `card_reverseInfluenceSampling` gives the exact size for every candidate list.
* `IndependentCascadeModel.evalWith_rrBuild` gives the law of the retained samples.
* `IndependentCascadeModel.evalWith_reverseInfluenceSampling` identifies the output law
  with greedy selection on the stopped prefix of independent samples.
* `IndependentCascadeModel.reverseInfluenceSampling_approx` gives the probability bound.

## References

* [BorgsBrautbarChayesLucier2016], arXiv:1212.0884v5, §3, Algorithm 1 and Theorem 3.1, p. 6.
-/

public section

namespace Cslib.GameTheory.Network

open Cslib.OracleComp Cslib.Probability Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  (incoming : V → List V)

/-- Run at most `N` reverse searches, stopping when the inspection budget `B`
is spent. Empty entries after the stopping index require no calls. -/
@[expose] noncomputable def rrBuild : (N B : ℕ) →
    ProbOracleComp (fun _ : V × V => Bool) (Fin N → Finset V)
  | 0, _ => pure fun _ => ∅
  | N + 1, B => do
    if B = 0 then return fun _ => ∅
    let Z ← rrDraw incoming
    let tail ← rrBuild N (B - rrCost incoming Z)
    return Fin.cons Z tail

/-- Algorithm 1 with padded inspections and greedy selection in the specified vertex
order. Each search costs at least one slot, so the program uses `N = B` as its
bound on the number of draws. -/
@[expose] noncomputable def reverseInfluenceSampling (B k : ℕ) (xs : List V) :
    ProbOracleComp (fun _ : V × V => Bool) (Finset V) :=
  rrSeeds (rrCost incoming) B k xs <$> rrBuild incoming B B

/-- Every execution selects as many distinct candidates as the seed budget permits,
even with adversarial edge replies or an incomplete candidate list. -/
theorem card_reverseInfluenceSampling {B k : ℕ} {xs : List V} {S : Finset V}
    (hS : S ∈ (reverseInfluenceSampling incoming B k xs).support) :
    S.card = min k xs.toFinset.card := by
  obtain ⟨ω, -, rfl⟩ := mem_supportWith_map_iff.mp hS
  exact card_rrSeeds _ _ _ _ ω

namespace IndependentCascadeModel

variable {G : Digraph V} (IC : IndependentCascadeModel G)

/-- Exact distribution of the completed searches. Each returned set on the stopped
prefix has its original coordinate, including all repeated sets. -/
theorem evalWith_rrBuild (hadj : ∀ v w, G.Adj w v → w ∈ incoming v)
    (hn : ∀ v, (incoming v).Nodup) (N B : ℕ) :
    evalWith IC.rrHandler (rrBuild incoming N B) =
      (PMF.pi (fun _ : Fin N => IC.rrLaw)).map fun ω i =>
        if i ∈ rrPrefix (rrCost incoming) B ω then ω i else ∅ := by
  induction N generalizing B with
  | zero =>
    rw [rrBuild, evalWith_pure]
    rw [← PMF.map_const (PMF.pi (fun _ : Fin 0 => IC.rrLaw))]
    congr 1
  | succ N ih =>
    by_cases hB : B = 0
    · subst B
      simp only [rrBuild, ↓reduceIte, evalWith_pure, rrPrefix, mem_filter, Nat.not_lt_zero,
        and_false]
      exact (PMF.map_const _ _).symm
    simp only [rrBuild, hB, ↓reduceIte, evalWith_bind, IC.evalWith_rrDraw incoming hadj hn,
      ih, evalWith_pure, PMF.pi_fin_succ, PMF.map_bind, PMF.bind_map, PMF.map_comp]
    congr 1 with Z : 1
    refine congrArg (fun f => (PMF.pi (fun _ : Fin N => IC.rrLaw)).map f) ?_
    funext ω i
    cases i using Fin.cases with
    | zero =>
      simp [rrPrefix, show Iio (0 : Fin (N + 1)) = ∅ from Iio_bot, Nat.pos_of_ne_zero hB]
    | succ i => simp [mem_rrPrefix_cons]

/-- Evaluating the online program gives the same set distribution as greedy on the
budget prefix of an independent tape. The program never requests its unused suffix. -/
theorem evalWith_reverseInfluenceSampling (hadj : ∀ v w, G.Adj w v → w ∈ incoming v)
    (hn : ∀ v, (incoming v).Nodup) (B k : ℕ) (xs : List V) :
    evalWith IC.rrHandler (reverseInfluenceSampling incoming B k xs) =
      (PMF.pi (fun _ : Fin B => IC.rrLaw)).map (rrSeeds (rrCost incoming) B k xs) := by
  rw [reverseInfluenceSampling, evalWith_map, IC.evalWith_rrBuild incoming hadj hn, PMF.map_comp]
  congr 1
  funext ω
  exact (rrSeeds_eq_of_eqOn_prefix (ω := ω) (cost := rrCost incoming) (B := B)
    (fun i hi => (ite_eq_left hi).symm) k xs).symm

/-- Approximation step of Theorem 3.1 of [BorgsBrautbarChayesLucier2016],
arXiv:1212.0884v5, §3, p. 6. For `0 ≤ k ≤ n`, `ε > 0` and an inspection budget
`B ≥ 2048 m_slot k ε⁻² log n`, greedy on the completed samples achieves the
guarantee against every feasible set simultaneously. Here `m_slot` is
`rrCost incoming univ`, including extra candidates and one slot per empty row.
Machine time is separate. -/
theorem reverseInfluenceSampling_approx [DecidableRel G.Adj]
    (hadj : ∀ v w, G.Adj w v → w ∈ incoming v)
    (hrows : ∀ v, (incoming v).Nodup) {k B : ℕ} {xs : List V} (hxs : xs.toFinset = univ)
    (hkn : k ≤ Fintype.card V) {ε : ℝ} (he : 0 < ε)
    (hB : 2048 * (rrCost incoming univ : ℝ) * k * ε⁻¹ ^ 2 * Real.log (Fintype.card V) ≤ B) :
    3 / 5 ≤ ((evalWith IC.rrHandler (reverseInfluenceSampling incoming B k xs)).toOuterMeasure
      {Sg | Sg.card = k ∧ ∀ T : Finset V, T.card ≤ k →
        (1 - Real.exp (-1) - ε) * IC.influence T ≤ IC.influence Sg}).toReal := by
  let : MeasurableSpace (Finset V) := ⊤
  let : MeasurableSingletonClass (Finset V) := ⟨fun _ => trivial⟩
  rw [IC.evalWith_reverseInfluenceSampling incoming hadj hrows, PMF.toOuterMeasure_map_apply,
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.toFinite _).measurableSet,
    PMF.toMeasure_pi]
  exact IC.measure_rrSeeds_approx incoming hxs hkn he hB le_rfl

end IndependentCascadeModel

end Cslib.GameTheory.Network
