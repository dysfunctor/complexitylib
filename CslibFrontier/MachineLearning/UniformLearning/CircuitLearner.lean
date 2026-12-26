/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.MachineLearning.UniformLearning.MembershipQuery
import Cslib.Computability.Circuit.Boolean.Complexity

/-!
# Uniform learning with circuit output

In [O'Donnell, Definition 3.27][ODonnell2014] a randomized learner receives the accuracy
and returns a circuit. It may see either uniform labeled examples or answers to adaptive
membership queries. We use bounded batches and finite uniform random seeds, whose sizes may
depend on the requested accuracy. Unused examples and random bits may be ignored.

The query simulation of a sample learner returns the very same circuit on every run.
Conversely, the completeness of the De Morgan basis lets a function-valued sample learner
be represented with circuit output. This is an existence statement for fixed input dimension.
Neither uniform computability across parameters nor efficiency of circuit construction follows.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], §3.4, pp. 78–79.
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open PACLearning Cslib.Probability Circuits

/-- The requested accuracy in the uniform learning model. Zero allows exact learning. -/
abbrev Accuracy := ↥(Set.Icc (0 : ℝ) (1 / 2))

/-- A sample learner returning a single-output De Morgan circuit. The seed is independent
of the `m ε` uniform labeled examples. -/
abbrev SampleCircuitLearner (n : ℕ) (Ω : Accuracy → Type) (m : Accuracy → ℕ) :=
  ∀ ε, Ω ε → LabeledSample (BitString n) Bool (m ε) → Circuit Boolean.signature n 1

/-- A randomized membership-query learner returning a circuit. At each accuracy and seed,
a tree can select its next query using the answers received so far. -/
abbrev QueryCircuitLearner (n : ℕ) (Ω : Accuracy → Type) :=
  ∀ ε, Ω ε → DecisionTree (BitString n) (Circuit Boolean.signature n 1)

variable {n : ℕ} {Ω : Accuracy → Type} {m : Accuracy → ℕ}

/-- Read a circuit-valued query learner as a function-valued one. -/
def QueryCircuitLearner.toQueryLearner (A : QueryCircuitLearner n Ω) (ε : Accuracy) :
    QueryLearner (Fin n) (Ω ε) :=
  fun ω => (A ε ω).map fun c x => c.eval Boolean.interpretation x 0

/-- **Uniform learning with queries** [O'Donnell, Definition 3.27][ODonnell2014].
For each target the output circuit has error at most `ε` except with probability at most
`δ`, taken as `1/10` in the book. -/
def QueryCircuitLearner.Learns (A : QueryCircuitLearner n Ω)
    (C : ConceptClass (BitString n) Bool) (ε : Accuracy) [Fintype (Ω ε)] [Nonempty (Ω ε)]
    (δ : ℝ := 1 / 10) : Prop :=
  (A.toQueryLearner ε).Learns (PMF.uniformOfFintype (Ω ε)) C ε δ

namespace SampleCircuitLearner

variable (A : SampleCircuitLearner n Ω m)

/-- Simulate random examples by querying an independent batch of uniform inputs. -/
def toQueries : QueryCircuitLearner n (fun ε => Ω ε × (Fin (m ε) → BitString n)) :=
  fun ε p => DecisionTree.queryAll (fun f => A ε p.1 (examples f p.2))
    (List.ofFn p.2) (fun _ => false)

/-- The simulation preserves the output circuit itself, including on repeated samples. -/
theorem eval_toQueries (ε : Accuracy) (p : Ω ε × (Fin (m ε) → BitString n))
    (f : BooleanFunction n) :
    (A.toQueries ε p).eval f = A ε p.1 (examples f p.2) :=
  DecisionTree.eval_queryAll_of_congr (fun _ _ h =>
    congrArg (A ε p.1) (funext fun j => by
      rw [examples_apply, examples_apply, h (p.2 j) (List.mem_ofFn.2 ⟨j, rfl⟩)])) _ f

/-- No more queries than examples are needed. -/
theorem queriesAtMost_toQueries (ε : Accuracy) :
    (A.toQueries.toQueryLearner ε).QueriesAtMost (m ε) := by
  intro p
  rw [QueryCircuitLearner.toQueryLearner, DecisionTree.depth_map]
  exact (DecisionTree.depth_queryAll_le _ _ _).trans_eq List.length_ofFn

/-- **Uniform learning from random examples** [O'Donnell, Definition 3.27][ODonnell2014].
The failure probability is over independent random coins and uniform examples. -/
def Learns (C : ConceptClass (BitString n) Bool) (ε : Accuracy)
    [Fintype (Ω ε)] [Nonempty (Ω ε)] (δ : ℝ := 1 / 10) : Prop :=
  ∀ f ∈ C, ((PMF.uniformOfFintype (Ω ε × (Fin (m ε) → BitString n))).toOuterMeasure
    {p | (ε : ℝ) < uniformError f
      (fun y => (A ε p.1 (examples f p.2)).eval Boolean.interpretation y 0)}).toReal ≤ δ

/-- Membership queries subsume random examples with identical accuracy and confidence. -/
theorem learns_toQueries_iff {C : ConceptClass (BitString n) Bool} {ε : Accuracy}
    [Fintype (Ω ε)] [Nonempty (Ω ε)] {δ : ℝ} :
    A.toQueries.Learns C ε δ ↔ A.Learns C ε δ := by
  rw [QueryCircuitLearner.Learns, QueryLearner.learns_iff, Learns]
  simp only [QueryCircuitLearner.toQueryLearner, DecisionTree.eval_map, eval_toQueries]

/-- A sample learner returning an arbitrary Boolean function admits a circuit-valued
realization for every accuracy, seed and sample. No size or time bound is asserted. -/
theorem exists_computes (B : ∀ ε, Ω ε → Learner (BitString n) Bool (m ε)) :
    ∃ A : SampleCircuitLearner n Ω m, ∀ ε ω S,
      (A ε ω S).Computes Boolean.interpretation (single (B ε ω S)) := by
  choose c hc using fun ε ω S => Interpretation.IsComplete.exists_computes_single
    (I := Boolean.interpretation) (B ε ω S)
  exact ⟨c, hc⟩

-- At accuracy zero, a single label distinguishes a fixed function from its complement.
private example (g : BooleanFunction n) :
    ∃ A : SampleCircuitLearner n (fun _ => Unit) (fun _ => 1),
      A.toQueries.Learns {g, fun x => !(g x)} ⟨0, le_rfl, by norm_num⟩ := by
  let B : Learner (BitString n) Bool 1 :=
    fun S y => if (S 0).2 = g (S 0).1 then g y else !(g y)
  obtain ⟨A, hA⟩ := exists_computes (Ω := fun _ => Unit) (m := fun _ => 1) fun _ _ => B
  refine ⟨A, A.learns_toQueries_iff.mpr ?_⟩
  intro f hf
  have hB (x : Fin 1 → BitString n) : B (examples f x) = f := by
    rcases hf with rfl | hf
    · simp [B, examples_apply]
    change f = _ at hf
    subst f
    simp [B, examples_apply]
  have h (p : Unit × (Fin 1 → BitString n)) (ε : Accuracy) :
      (fun y => (A ε p.1 (examples f p.2)).eval Boolean.interpretation y 0) = f := by
    funext y
    rw [hA ε p.1 (examples f p.2) y, single_apply, hB]
  simp [h]

end SampleCircuitLearner

end Cslib.MachineLearning.UniformLearning
