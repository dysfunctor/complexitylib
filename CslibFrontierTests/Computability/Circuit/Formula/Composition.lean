/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Formula.Composition

/-!
# Tests for block composition of Boolean functions and formulas

Concrete evaluation of `AND₂ ⋄ OR₂` and boundary witness showing `NoNullary` is necessary for exact
depth addition (`const true` composed with `OR₂` has strict inequality `0 < 0 + 1`).
-/

namespace Cslib.Tests.FormulaComposition

open Cslib Cslib.BooleanFunction Cslib.Circuits
open scoped Cslib.Circuits

example :
    let and2 : BooleanFunction 2 := fun x => x 0 && x 1
    let or2 : BooleanFunction 2 := fun x => x 0 || x 1
    (and2 ⋄ or2) ![true, false, false, true] = true ∧
    (and2 ⋄ or2) ![true, false, false, false] = false := by
  decide

/-- Boundary witness showing `NoNullary` is necessary for exact depth addition: composing the
nullary constant formula `const true` with `fOr2` has weighted depth `0 < 0 + 1`. -/
example :
    let fConst : Formula Boolean.signature 2 := Formula.gate (.const true) Fin.elim0
    let fOr2 : Formula Boolean.signature 2 :=
      Formula.gate .or ![Formula.input 0, Formula.input 1]
    (fConst.blockCompose fOr2).depthWith Boolean.binaryCost <
      fConst.depthWith Boolean.binaryCost + fOr2.depthWith Boolean.binaryCost := by
  intro fConst fOr2
  have h0 : (fConst.blockCompose fOr2).depthWith Boolean.binaryCost = 0 := by
    simp [fConst, Formula.blockCompose_gate, Formula.depthWith_gate, Boolean.binaryCost]
  have h1 : fConst.depthWith Boolean.binaryCost = 0 := by
    simp [fConst, Formula.depthWith_gate, Boolean.binaryCost]
  have h2 : fOr2.depthWith Boolean.binaryCost = 1 := by
    simp [fOr2, Formula.depthWith_gate, Formula.depthWith_input, Boolean.binaryCost,
      Fin.univ_succ]
  omega

/-- `leafCount` counts nullary constant gates whereas `leafSize` counts only input leaves, and
`size` coincides definitionally with `cost (fun _ => 1)`. -/
example :
    let fConst : Formula Boolean.signature 2 := Formula.gate (.const true) Fin.elim0
    let fOr2 : Formula Boolean.signature 2 :=
      Formula.gate .or ![Formula.input 0, Formula.input 1]
    fConst.leafSize = 0 ∧ fConst.leafCount = 1 ∧ fConst.size = fConst.cost (fun _ => 1) ∧
      fOr2.leafSize = 2 ∧ fOr2.leafCount = 2 ∧
      fConst.leafCount = fConst.leafSize +
        fConst.cost (fun op => if Boolean.signature.Arity op = 0 then 1 else 0) := by
  refine ⟨by decide, by decide, rfl, by decide, by decide,
    Formula.leafCount_eq_leafSize_add_cost_nullary _⟩

end Cslib.Tests.FormulaComposition
