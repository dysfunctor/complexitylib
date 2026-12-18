/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.TriggeringModel
import CslibFrontier.GameTheory.Network.EdgeTrials
import CslibFrontier.GameTheory.Network.TriggeringModel.Cascade
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus

/-!
# Independent Cascade and Linear Threshold as triggering models

Theorems 4.5 and 4.6 of [KempeKleinbergTardos2015] state submodularity, already proved
in `InfluenceMaximization`. The triggering representations in their proofs preserve the
entire distribution of the final active set on finite digraphs, including directed cycles.

## Main definitions

* `IndependentCascadeModel.toTriggeringModel` samples independent incoming edges.
* `LinearThresholdModel.toTriggeringModel` samples at most one predecessor.

## Main results

For each model, `prob_disjoint_trigger` computes the probability of avoiding a given set.
`activeSetProb_toTriggeringModel` proves equality of final-set probabilities.
`IndependentCascadeModel.liveGraphLaw_toTriggeringModel` identifies the IC graph law with
the product of the edge laws. The IC comparison uses the existing graph-weight formula.
The LT comparison uses the cascade recursion and the probability of avoiding tried neighbors.

## References

* [KempeKleinbergTardos2015], §§4.1–4.3, pp. 120–123.
-/

public section

namespace Cslib.GameTheory.Network

open Cslib.Probability Finset

variable {V : Type*} [Fintype V] {G : Digraph V}

namespace IndependentCascadeModel

variable (IC : IndependentCascadeModel G)

open scoped Classical in
/-- The construction in the proof of [KempeKleinbergTardos2015], Theorem 4.5, p. 121.
Each incoming edge is live independently with probability `IC.edgeProb u v`. -/
noncomputable def toTriggeringModel : TriggeringModel G where
  trigger v := (PMF.pi (α := fun _ : V => Bool) fun u => IC.edgeTrial (u, v)).map fun x =>
    ⟨univ.filter fun u => G.Adj u v ∧ x u = true, fun _ hu => (mem_filter.mp hu).2.1⟩

/-- A set of predecessors misses the triggering set exactly when all its trials fail. -/
theorem prob_disjoint_trigger (v : V) (X : Finset V) :
    ((IC.toTriggeringModel.trigger v).toOuterMeasure {r | Disjoint X r.val}).toReal =
      ∏ u ∈ X, (1 - IC.edgeProb u v) := by
  classical
  rw [toTriggeringModel, PMF.toOuterMeasure_map_apply]
  let E (u : V) : Set Bool := if u ∈ X ∧ G.Adj u v then {false} else Set.univ
  have he : {x : V → Bool | Disjoint X (univ.filter fun u => G.Adj u v ∧ x u = true)} =
      {x | ∀ u, x u ∈ E u} := by
    ext x
    simp only [Set.mem_ofPred_eq, disjoint_left, mem_filter, mem_univ, true_and]
    constructor
    · intro h u
      by_cases hu : u ∈ X ∧ G.Adj u v
      · simpa [E, hu] using (show x u ≠ true from fun ht => h hu.1 ⟨hu.2, ht⟩)
      · simp [E, hu]
    · rintro h u hu ⟨ha, ht⟩
      simpa [E, hu, ha, ht] using h u
  change ((PMF.pi (α := fun _ : V => Bool) fun u => IC.edgeTrial (u, v)).toOuterMeasure
    {x | Disjoint X (univ.filter fun u => G.Adj u v ∧ x u = true)}).toReal = _
  rw [he, PMF.toOuterMeasure_pi_forall, ENNReal.toReal_prod, ← prod_mul_prod_compl X,
    prod_eq_one (s := Xᶜ) (fun u hu => by
      simp only [E, mem_compl.mp hu, false_and, ite_false, PMF.toOuterMeasure_apply,
        Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]), mul_one]
  refine prod_congr rfl fun u hu => ?_
  by_cases ha : G.Adj u v
  · simp [E, hu, ha, edgeTrial, PMF.coin_apply_toReal,
      edgeBias]
  · simp only [E, ha, and_false, ite_false, PMF.toOuterMeasure_apply, Set.indicator_univ,
      PMF.tsum_coe, ENNReal.toReal_one, IC.edgeProb_eq_zero_of_not_adj u v ha, sub_zero]

/-- Grouping independent edge trials by target preserves the entire live-graph law. -/
theorem liveGraphLaw_toTriggeringModel [DecidableEq V] :
    IC.toTriggeringModel.liveGraphLaw =
      PMF.ofRealWeights ⟨liveGraphWeight_nonneg IC, IC.sum_liveGraphWeight⟩ := by
  classical
  let e := Equiv.prodComm V V
  have swap := PMF.pi_map_piCongrLeft_symm (α := fun _ => Bool) IC.edgeTrial e
  rw [TriggeringModel.liveGraphLaw, toTriggeringModel, PMF.pi_map]
  erw [← PMF.pi_map_curry (fun p : V × V => IC.edgeTrial (e p)), ← swap,
    ← IC.map_edgeTrial_eq_liveGraphLaw]
  simp only [PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun x hx => ?_
  ext u v
  change u ∈ univ.filter (fun a => G.Adj a v ∧ x (a, v) = true) ↔ x (u, v) = true
  simp only [mem_filter, mem_univ, true_and]
  refine and_iff_right_of_imp fun hu => ?_
  by_contra ha
  have hn := (PMF.mem_support_iff _ _).mp ((PMF.mem_support_pi_iff _ _).mp hx (u, v))
  simp [hu, edgeTrial, edgeBias, PMF.coin_apply, IC.edgeProb_eq_zero_of_not_adj u v ha] at hn

variable [DecidableEq V] [DecidableRel G.Adj]

/-- The triggering representation preserves the final-set law for every valid order
of edge attempts, as required in the proof of [KempeKleinbergTardos2015], Theorem 4.5. -/
theorem activeSetProb_toTriggeringModel
    {nextEdge : Finset V → (V → Finset V) → Option (V × V)}
    (hvalid : CascadeModel.ValidNextEdge G nextEdge) (S A : Finset V) :
    IC.toTriggeringModel.activeSetProb S A = IC.toCascadeModel.activeSetProb nextEdge S A := by
  classical
  rw [IC.activeSetProb_eq_sum_liveGraphWeight hvalid, TriggeringModel.activeSetProb,
    IC.liveGraphLaw_toTriggeringModel, PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
  simp [PMF.ofRealWeights_toReal]

/-- The triggering representation preserves Independent Cascade influence. -/
theorem influence_toTriggeringModel (S : Finset V) :
    IC.toTriggeringModel.influence S = IC.influence S := by
  rw [TriggeringModel.influence_eq_sum_activeSetProb, influence, CascadeModel.influence_def]
  simp_rw [IC.activeSetProb_toTriggeringModel CascadeModel.validNextEdge_defaultNextEdge]

end IndependentCascadeModel

namespace LinearThresholdModel

variable [DecidableRel G.Adj] (L : LinearThresholdModel G)

/-- The construction in the proof of [KempeKleinbergTardos2015], Theorem 4.6, pp. 122–123.
Vertex `v` chooses one predecessor `u` with probability `L.weight u v` (the paper's
`b_{v,u}`) or no predecessor with the remaining probability. -/
noncomputable def toTriggeringModel : TriggeringModel G where
  trigger v :=
    let w : Option V → ℝ
      | none => 1 - ∑ u, L.weight u v
      | some u => L.weight u v
    let p : PMF (Option V) := PMF.ofRealWeights (w := w) ⟨by
      classical
      rintro (_ | u)
      · apply sub_nonneg.mpr
        simpa only [L.toGeneralThresholdModel_thresholdFn] using
          L.toGeneralThresholdModel.thresholdFn_le_one v univ
      · exact L.weight_nonneg u v, by rw [Fintype.sum_option]; exact sub_add_cancel _ _⟩
    p.map fun
      | none => ⟨∅, by simp⟩
      | some u => if ha : G.Adj u v then ⟨{u}, by simpa using ha⟩ else ⟨∅, by simp⟩

/-- Avoiding all of `X` has probability one minus its total incoming weight. -/
theorem prob_disjoint_trigger (v : V) (X : Finset V) :
    ((L.toTriggeringModel.trigger v).toOuterMeasure {r | Disjoint X r.val}).toReal =
      1 - ∑ u ∈ X, L.weight u v := by
  classical
  rw [← compl_compl {r : TriggeringModel.Reply G v | Disjoint X r.val},
    PMF.toOuterMeasure_toReal_compl, toTriggeringModel, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_toReal_eq_sum_ite, Fintype.sum_option]
  simp only [PMF.ofRealWeights_toReal, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
    disjoint_empty_right, not_true_eq_false, ite_false, mul_zero, zero_add]
  congr 1
  conv_rhs => rw [← univ_inter X, ← filter_mem_eq_inter, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases ha : G.Adj u v
  · simp [ha, mul_ite]
  · simp [ha, L.weight_eq_zero_of_not_adj u v ha]

variable [DecidableEq V]

/-- Equality of final active-set distributions in the proof of
[KempeKleinbergTardos2015], Theorem 4.6, including graphs with cycles. -/
theorem activeSetProb_toTriggeringModel (S A : Finset V) :
    L.toTriggeringModel.activeSetProb S A = L.toGeneralThresholdModel.activeSetProb S A := by
  rw [← L.toGeneralThresholdModel.activeSetProb_toCascadeModel
    CascadeModel.validNextEdge_defaultNextEdge]
  apply L.toTriggeringModel.activeSetProb_eq_of_survival _ _
    CascadeModel.validNextEdge_defaultNextEdge
  intro v X _ _
  have h := congrArg (fun M : GeneralThresholdModel G => M.thresholdFn v X)
    L.toGeneralThresholdModel.toGeneralThresholdModel_toCascadeModel
  simp only [CascadeModel.toGeneralThresholdModel_thresholdFn,
    L.toGeneralThresholdModel_thresholdFn] at h
  rw [L.prob_disjoint_trigger, ← h, sub_sub_cancel]

/-- The triggering representation preserves Linear Threshold influence. -/
theorem influence_toTriggeringModel (S : Finset V) :
    L.toTriggeringModel.influence S = L.toGeneralThresholdModel.influence S := by
  rw [TriggeringModel.influence_eq_sum_activeSetProb,
    GeneralThresholdModel.influence_eq_sum_activeSetProb]
  simp_rw [L.activeSetProb_toTriggeringModel]

end LinearThresholdModel

end Cslib.GameTheory.Network
