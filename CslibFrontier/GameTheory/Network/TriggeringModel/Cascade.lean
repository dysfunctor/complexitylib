/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.TriggeringModel
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal

/-!
# From local survival probabilities to final active sets

After a successful attempt at a vertex, its incoming edges no longer affect reachability.
The success event is therefore independent of the remaining exploration, even when the
incoming edges are correlated. The recursion uses unnormalized probabilities so that a
history of probability zero never requires conditioning.

## Main results

* `TriggeringModel.activeSetProb_eq_of_survival` reduces equality of final-set laws to
  equality of the probabilities that each vertex avoids every previously tried set.

## References

* [KempeKleinbergTardos2015], proofs of Theorems 4.5 and 4.6, pp. 121–123.
  The common argument via cascade recursion is specific to this formalization.
-/

public section

namespace Cslib.GameTheory.Network.TriggeringModel

open Cslib.Probability Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V} (M : TriggeringModel G)

/-- Inactive vertices have avoided all attempts so far and the process ends at `A`. -/
private def event (G : Digraph V) (A B : Finset V) (T : V → Finset V) :
    Set (∀ v, Reply G v) :=
  {x | (∀ w ∉ B, Disjoint (T w) (x w).val) ∧ liveReachable (graph x) B = A}

variable [DecidableRel G.Adj] (C : CascadeModel G)

/-- Agreement on attempts from incoming neighbors other than the target itself suffices
for equality of the full final-set distributions under any valid cascade schedule. -/
theorem activeSetProb_eq_of_survival
    (hs : ∀ v X, v ∉ X → X ⊆ G.inNeighbors v →
      ((M.trigger v).toOuterMeasure {r | Disjoint X r.val}).toReal =
      C.survivalProb v X)
    {nextEdge : Finset V → (V → Finset V) → Option (V × V)}
    (hvalid : CascadeModel.ValidNextEdge G nextEdge) (S A : Finset V) :
    M.activeSetProb S A = C.activeSetProb nextEdge S A := by
  classical
  let μ := PMF.pi M.trigger
  have h := C.activeSetProb_eq_of_step hvalid S A
    (fun B T => (μ.toOuterMeasure (event G A B T)).toReal)
    (fun B T hT => by
      have closed (x : ∀ v, Reply G v) (hx : ∀ w ∉ B, Disjoint (T w) (x w).val) :
          liveReachable (graph x) B = B := by
        refine liveReachable_eq_self_of_closed fun u hu v huv => ?_
        by_contra hv
        exact disjoint_left.mp (hx v hv) (by
          rw [hT v hv]
          exact mem_inter.mpr ⟨hu, Digraph.mem_inNeighbors.mpr ((x v).property u huv)⟩) huv
      split
      next hBA =>
        let E (w : V) : Set (Reply G w) := {r | w ∉ B → Disjoint (T w) r.val}
        have he : event G A B T = {x | ∀ w, x w ∈ E w} :=
          Set.ext fun x => and_iff_left_of_imp fun hx => (closed x hx).trans hBA
        rw [he, PMF.toOuterMeasure_pi_forall, ENNReal.toReal_prod, ← prod_compl_mul_prod B,
          prod_eq_one (s := B) (fun w hw => by
            simpa [E, hw] using congrArg ENNReal.toReal (M.trigger w).tsum_coe), mul_one]
        refine prod_congr rfl fun w hw => ?_
        have hn := mem_compl.mp hw
        simpa only [E, hn, not_false_eq_true, true_implies, hT w hn] using
          hs w (B ∩ G.inNeighbors w) (fun h => hn (mem_inter.mp h).1) inter_subset_right
      next hBA =>
        have he : event G A B T = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
          hBA ((closed x hx.1).symm.trans hx.2)
        simp [he])
    (fun B T hT u v hu hv huv hut => by
      have hvT : v ∉ T v := fun h => hv (mem_inter.mp (hT v hv h)).1
      have hsub : T v ⊆ G.inNeighbors v := Subset.trans (hT v hv) inter_subset_right
      let T' := Function.update T v (insert u (T v))
      -- R records a first success at v. The new active set makes its row irrelevant.
      let R : Set (Reply G v) := {r | Disjoint (T v) r.val ∧ u ∈ r.val}
      let P : Set (∀ w, Reply G w) := {x | x v ∈ R}
      let F := event G A (insert v B) T'
      let D := event G A B T'
      have hf (x : ∀ w, Reply G w) :
          x ∈ F ↔ (∀ w ≠ v, w ∉ B → Disjoint (T w) (x w).val) ∧
            liveReachable (graph x) (insert v B) = A := by
        simp +contextual only [event, mem_insert, not_or, ne_eq, not_false_eq_true,
          Function.update_of_ne, and_imp, Set.mem_ofPred_eq, F, T']
      have hd (x : ∀ w, Reply G w) :
          x ∈ D ↔ u ∉ (x v).val ∧ x ∈ event G A B T := by
        simp only [D, event, T', Set.mem_ofPred_eq]
        rw [Function.forall_update_iff T (a := v) (b := insert u (T v))
          (fun w X => w ∉ B → Disjoint X (x w).val),
          ← and_forall_ne (p := fun w => w ∉ B → Disjoint (T w) (x w).val) v]
        simp only [hv, not_false_eq_true, disjoint_insert_left, forall_const, ne_eq, and_assoc]
      have he : event G A B T = (P ∩ F) ∪ D := by
        ext x
        rw [Set.mem_union, Set.mem_inter_iff, hf, hd]
        by_cases hx : u ∈ (x v).val
        · have hr := liveReachable_insert_of_adj (H := graph x) hu (v := v) hx
          simp only [event, Set.mem_ofPred_eq, P, R, ← hr]
          rw [← and_forall_ne (p := fun w => w ∉ B → Disjoint (T w) (x w).val) v]
          simp only [hv, not_false_eq_true, forall_const, ne_eq, and_assoc, hx, and_true,
            not_true_eq_false, false_and, or_false]
        · exact ⟨fun h => Or.inr ⟨hx, h⟩, fun h => (h.resolve_left fun a => hx a.1.2).2⟩
      have hdis : Disjoint (P ∩ F) D :=
        Set.disjoint_left.mpr fun x h h' => ((hd x).mp h').1 h.1.2
      have hi : μ.toOuterMeasure (P ∩ F) = μ.toOuterMeasure P * μ.toOuterMeasure F := by
        refine PMF.toOuterMeasure_pi_inter_eq_mul M.trigger
          (show Disjoint ({v} : Set V) {v}ᶜ from disjoint_compl_right)
          (fun x y h => ?_) (fun x y h => ?_)
        · exact propext (show x v ∈ R ↔ y v ∈ R by rw [h v rfl])
        · apply propext
          change x ∈ F ↔ y ∈ F
          rw [hf, hf, liveReachable_congr_inEdges (H₁ := graph x) (H₂ := graph y)
            (mem_insert_self v B) (fun a b hb => by simp only [graph, h b hb])]
          exact and_congr_left' (forall_congr' fun w => forall_congr' fun hw =>
            by rw [h w hw])
      have hp : μ.toOuterMeasure P = (M.trigger v).toOuterMeasure R := by
        change μ.toOuterMeasure ((fun x => x v) ⁻¹' R) = _
        rw [← PMF.toOuterMeasure_map_apply, PMF.pi_map_eval]
      -- The mass of a first success is the decrease in survival probability.
      have hr : ((M.trigger v).toOuterMeasure R).toReal =
          C.prob v u (T v) * C.survivalProb v (T v) := by
        let N : Set (Reply G v) := {r | Disjoint (insert u (T v)) r.val}
        have he' : {r : Reply G v | Disjoint (T v) r.val} = R ∪ N := by
          ext r
          simp only [Set.mem_union, R, N, Set.mem_ofPred_eq, disjoint_insert_left]
          tauto
        have hn : Disjoint R N := Set.disjoint_left.mpr fun _ a b =>
          (disjoint_insert_left.mp b).1 a.2
        have h := hs v (T v) hvT hsub
        rw [he', PMF.toOuterMeasure_union_of_disjoint _ hn] at h
        ennreal_to_real at h
        rw [show ((M.trigger v).toOuterMeasure N).toReal = _ from
          hs v (insert u (T v)) (fun h => hv (insert_subset hu
            ((hT v hv).trans inter_subset_left) h))
            (insert_subset (Digraph.mem_inNeighbors.mpr huv) hsub),
          C.survivalProb_insert v hut] at h
        rw [eq_sub_of_add_eq h, mul_one_sub, sub_sub_cancel, mul_comm]
      rw [he, PMF.toOuterMeasure_union_of_disjoint _ hdis, hi]
      ennreal_to_real
      rw [hp, hr])
  rw [h, activeSetProb, liveGraphLaw, PMF.toOuterMeasure_map_apply]
  simp [μ, event, Set.preimage]

end Cslib.GameTheory.Network.TriggeringModel
