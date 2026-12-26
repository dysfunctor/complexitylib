/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi

/-!
# Additional Encoded-Length Lemmas for `encFinFn`

Companion length lemmas for `Turing.MultiTapeTM.encFinFn` kept in a small leaf module to avoid
invalidating downstream importers of
`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/DPi.lean`.

## Main results

* `Turing.MultiTapeTM.length_encFinFn_of_forall`: exact encoded length when every entry has the
  same encoded bit length.
* `Turing.MultiTapeTM.length_encFinFn_entry_le`: each individual entry is no longer than the
  enclosing `Turing.MultiTapeTM.encFinFn` encoding.
-/

public section

namespace Turing.MultiTapeTM

/-- Exact encoded length of a `Fin count` table whose entries all encode to length `k`. -/
theorem length_encFinFn_of_forall (count : ℕ) {Value : Type} (enc : Value ↪ List Bool)
    (values : Fin count → Value) {k : ℕ} (h : ∀ i, (enc (values i)).length = k) :
    (encFinFn count enc values).length = count * (2 * k + 1) := by
  simpa only [encFinFn_apply, List.length_ofFn] using
    length_encList_of_forall enc (List.ofFn values) fun value hvalue => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hvalue
      exact h i

/-- Every encoded entry of a `Fin count` table is no longer than its enclosing `encFinFn` word. -/
theorem length_encFinFn_entry_le {count : ℕ} {Value : Type} (enc : Value ↪ List Bool)
    (values : Fin count → Value) (i : Fin count) :
    (enc (values i)).length ≤ (encFinFn count enc values).length := by
  rw [length_encFinFn]
  have h := Finset.single_le_sum (f := fun j => 2 * (enc (values j)).length + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

end Turing.MultiTapeTM

end
