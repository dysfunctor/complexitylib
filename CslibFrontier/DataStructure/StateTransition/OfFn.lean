/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.StateTransition

/-!
# Admissibility independence for `StateTransitionSpec.ofFn`

Deterministic client interpretation via `Cslib.DataStructure.StateTransitionSpec.runClient` depends
only on the transition function of `Cslib.DataStructure.StateTransitionSpec.ofFn`, not on its
admissibility predicate.

## Main results

* `Cslib.DataStructure.StateTransitionSpec.runClient_ofFn_valid`: two `ofFn` specifications sharing
  a transition function yield identical client runs regardless of their admissibility predicates.
-/

public section

namespace Cslib.DataStructure.StateTransitionSpec

universe u v w y

/-- Interpreting a client under `ofFn` depends only on `stepFn`, not on the admissibility
predicate. -/
theorem runClient_ofFn_valid {State : Type u} {Op : Type v} {Result : Op → Type w}
    (stepFn : (s : State) → (o : Op) → State × Result o)
    (valid₁ valid₂ : State → Op → Prop) {α : Type y}
    (s : State) (p : PFunctor.FreeM ⟨Op, Result⟩ α) :
    (ofFn stepFn valid₁).runClient s p = (ofFn stepFn valid₂).runClient s p := by
  induction p using PFunctor.FreeM.induction generalizing s with
  | pure _ => rfl
  | lift_bind o _ ih =>
    exact congrArg (fun ((a, s', os) : α × State × List Op) => (a, s', o :: os))
      (ih (stepFn s o).2 (stepFn s o).1)

end Cslib.DataStructure.StateTransitionSpec
