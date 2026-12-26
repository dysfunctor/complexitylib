/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Program.Map

/-!
# Composing structured-program maps

`Cslib.Program.Code.map` fuses two consecutive instruction and test translations into a single
translation by their function compositions.

## Main results

* `Cslib.Program.Code.map_map`: composing two `Code.map` passes equals mapping by the composed
  operation and test translations.
-/

public section

namespace Cslib.Program

/-- Composing two `Code.map` translations maps once by the composed operation and test functions. -/
theorem Code.map_map {Op₁ Test₁ Op₂ Test₂ Op₃ Test₃ : Type*}
    (op₁ : Op₁ → Op₂) (test₁ : Test₁ → Test₂)
    (op₂ : Op₂ → Op₃) (test₂ : Test₂ → Test₃)
    (c : Code Op₁ Test₁) :
    (c.map op₁ test₁).map op₂ test₂ = c.map (op₂ ∘ op₁) (test₂ ∘ test₁) := by
  induction c <;> simp only [Code.map, Function.comp_apply, *]

end Cslib.Program
