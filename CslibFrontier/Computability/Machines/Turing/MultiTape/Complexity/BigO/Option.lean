/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Option

/-!
# Parameterized option elimination with retained input

The arbitrary-resource rule `Turing.MultiTapeTM.ComputableInOWithOutput.optionElimWithInput` is
provided
by the native option primitives, also used by polynomial-time option elimination. This entry
point retains the quantitative `fun_prop` calculus for existing clients. The selected handler
receives the original input and its payload; time and charged space remain independent.
`Turing.MultiTapeTM.ComputableInOWithOutput.optionMap_linear` lifts a linear payload function to an
option.
-/

public section

attribute [fun_prop] Turing.MultiTapeTM.ComputableInOWithOutput.optionElimWithInput

namespace Turing.MultiTapeTM.ComputableInOWithOutput

/-- Mapping a linear payload function over an option is linear in the encoded option. -/
theorem optionMap_linear {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInDegree f encA encB 1 1) :
    ComputableInOWithOutput (Option.map f) (encOption encA) (encOption encB)
      (fun o => (encOption encA o).length) fun o => (encOption encA o).length := by
  have hsome := (ComputableInDegree.optionSome (enc₁ := encB) (enc := encOption encB)).comp
    (hf.comp (ComputableInDegree.snd (encOption encA) encA))
  have hnone : ComputableInDegree (fun _ : Option α => none)
      (encOption encA) (encOption encB) 1 1 := (ComputableInDegree.const none).mono
  exact ((ComputableInDegree.optionElim_one (body := fun _ a => some (f a))
    ComputableInDegree.id' hnone hsome).of_enc_eq (g := Option.map f)
      fun o => by cases o <;> rfl).inO_one

end Turing.MultiTapeTM.ComputableInOWithOutput
