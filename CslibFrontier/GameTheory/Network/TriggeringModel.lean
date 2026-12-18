/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.ReverseReachability
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Influence and reverse reachability under the triggering model

Each vertex independently samples a subset of its incoming neighbors. This determines
a live graph in which the final active set is the set reachable from the seeds.

## Main definitions

* `TriggeringModel.trigger` gives the joint law of the live predecessors of each vertex.
* `TriggeringModel.liveGraphLaw` combines these laws into a random graph.
* `TriggeringModel.rrLaw` samples the predecessors reachable in reverse from a uniform root.
* `TriggeringModel.activeSetProb` gives the law of the final active set for fixed seeds.
* `TriggeringModel.influence` is its expected cardinality.

## Main results

* `TriggeringModel.isSubmodular_influence` proves submodularity by averaging coverage functions.
* `TriggeringModel.influence_eq_card_mul_rr_hit` relates expected spread to reverse reachability.

## References

* [KempeKleinbergTardos2015], Definition 4.3 and Lemma 4.4, pp. 120–121.
* [TangShiXiao2015], Definition 1 and Lemma 1, p. 1541.
-/

public section

namespace Cslib.GameTheory.Network

open Cslib.Probability Finset

variable {V : Type*}

/-- Legal answers to the request for the triggering set at vertex `v`. -/
abbrev TriggeringModel.Reply (G : Digraph V) (v : V) := {R : Finset V // ∀ u ∈ R, G.Adj u v}

/-- Triggering distributions on the incoming neighbors in a directed graph.
The edges into any one vertex can have arbitrary dependence. -/
structure TriggeringModel (G : Digraph V) where
  /-- The joint choice of live predecessors of each vertex. -/
  trigger : ∀ v : V, PMF (TriggeringModel.Reply G v)

namespace TriggeringModel

/-- A reply at the target vertex determines all incoming live edges. -/
@[expose] def graph {G : Digraph V} (rows : ∀ v, Reply G v) : Digraph V :=
  ⟨fun u v => u ∈ (rows v).val⟩

variable [Fintype V] {G : Digraph V} (M : TriggeringModel G)

/-- Retain precisely the edges selected by independent vertex draws, as in
[KempeKleinbergTardos2015], Definition 4.3, p. 120. -/
@[expose] noncomputable def liveGraphLaw : PMF (Digraph V) :=
  (PMF.pi M.trigger).map graph

/-- The reverse reachable set of an independent uniform root, as in
[TangShiXiao2015], Definition 1, p. 1541. -/
@[expose] noncomputable def rrLaw [Nonempty V] : PMF (Finset V) :=
  M.liveGraphLaw.bind fun H => (PMF.uniformOfFintype V).map (liveReachableFrom H.reverse)

variable [DecidableEq V]

/-- Expected number of activated vertices including the seeds. -/
noncomputable def influence (S : Finset V) : ℝ :=
  PMF.expect M.liveGraphLaw fun H => ((liveReachable H S).card : ℝ)

/-- Probability of obtaining exactly the final active set `A` from the seeds `S`. -/
@[expose] noncomputable def activeSetProb (S A : Finset V) : ℝ :=
  (M.liveGraphLaw.toOuterMeasure {H | liveReachable H S = A}).toReal

/-- Compute influence from the distribution of final active sets. -/
theorem influence_eq_sum_activeSetProb (S : Finset V) :
    M.influence S = ∑ A : Finset V, M.activeSetProb S A * (A.card : ℝ) := by
  simpa only [PMF.map_apply_eq_toOuterMeasure, activeSetProb] using!
    (PMF.sum_map_mul M.liveGraphLaw (fun H => liveReachable H S)
      (fun A => (A.card : ℝ))).symm

/-- Averaging the activation identity of [TangShiXiao2015], Lemma 1, p. 1541,
over the uniform root gives the hit probability used for node selection. -/
theorem influence_eq_card_mul_rr_hit [Nonempty V] (S : Finset V) :
    M.influence S =
      Fintype.card V * (M.rrLaw.toOuterMeasure {R | (S ∩ R).Nonempty}).toReal :=
  expect_card_liveReachable_eq_card_mul_rr_hit M.liveGraphLaw S

/-- Every seed remains active in every realization. -/
theorem card_le_influence (S : Finset V) : (S.card : ℝ) ≤ M.influence S :=
  PMF.le_sum_toReal_mul_of_support M.liveGraphLaw fun H _ =>
    Nat.cast_le.mpr (card_le_card (subset_liveReachable H S))

/-- Adding seeds preserves each realization's reachable vertices. -/
theorem monotone_influence : Monotone M.influence :=
  fun _ _ h => PMF.sum_toReal_mul_mono_support M.liveGraphLaw fun H _ =>
    Nat.cast_le.mpr (card_le_card (monotone_liveReachable H h))

/-- Lemma 4.4 of [KempeKleinbergTardos2015], pp. 120–121. Averaging the coverage
functions of the realized graphs preserves submodularity. -/
theorem isSubmodular_influence :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular M.influence :=
  isSubmodular_sum_liveReachable _ fun _ => ENNReal.toReal_nonneg

end TriggeringModel

end Cslib.GameTheory.Network
