/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Network.InfluenceMaximization
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.PMF.Simplex
public import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Independent Cascade edge trials

## Main definitions

* `IndependentCascadeModel.edgeBias` gives the success probability of an ordered pair.
* `IndependentCascadeModel.edgeTrial` gives the corresponding Bernoulli law.

## Main results

* `IndependentCascadeModel.map_edgeTrial_eq_liveGraphLaw` identifies the graph sampled
  by independent edge trials with the product weights of [Kleinberg2007], §24.4, p. 625.

## References

* [Kleinberg2007], §24.4, pp. 625–626.
-/

public section

namespace Cslib.GameTheory.Network.IndependentCascadeModel

open Cslib.Probability

/-- Activation probability of the directed edge from `u` to `v`, as a Bernoulli bias. -/
@[expose] def edgeBias {W : Type*} {D : Digraph W} (model : IndependentCascadeModel D)
    (u v : W) : Set.Icc (0 : ℝ) 1 :=
  ⟨model.edgeProb u v, model.edgeProb_nonneg u v, model.edgeProb_le_one u v⟩

/-- Law of the reply to an ordered edge query, shared by the DFS and its simulation. -/
@[expose] noncomputable def edgeTrial {W : Type*} {D : Digraph W}
    (model : IndependentCascadeModel D) (e : W × W) : PMF Bool :=
  PMF.coin (model.edgeBias e.1 e.2)

/-- Sampling all ordered pairs independently produces the live-edge product law. -/
theorem map_edgeTrial_eq_liveGraphLaw {W : Type*} [Fintype W] [DecidableEq W] {D : Digraph W}
    (model : IndependentCascadeModel D) :
    (PMF.pi model.edgeTrial).map (fun t => Digraph.mk fun u v => t (u, v) = true) =
      PMF.ofRealWeights ⟨liveGraphWeight_nonneg model, model.sum_liveGraphWeight⟩ := by
  classical
  let graph (t : W × W → Bool) : Digraph W := ⟨fun u v => t (u, v) = true⟩
  have hinj : Function.Injective graph := by
    intro t t' ht
    funext ⟨u, v⟩
    have he := congrArg (fun H : Digraph W => H.Adj u v) ht
    simpa [graph] using he
  ext H
  let t (e : W × W) := decide (H.Adj e.1 e.2)
  have he : H = graph t := by ext u v; simp [graph, t]
  rw [he, PMF.map_apply_of_injective _ hinj]
  ennreal_to_real
  rw [PMF.pi_apply, ENNReal.toReal_prod, PMF.ofRealWeights_toReal, liveGraphWeight]
  exact Finset.prod_congr rfl fun e _ => by
    simp [edgeTrial, edgeBias, graph, PMF.coin_apply_toReal]

end Cslib.GameTheory.Network.IndependentCascadeModel
