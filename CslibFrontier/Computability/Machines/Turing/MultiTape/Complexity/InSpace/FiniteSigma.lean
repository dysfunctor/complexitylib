/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite

/-!
# Values of finitely many types

The value of a dependent pair over a finite index, within a budget.

## Main definitions

* `Turing.MultiTapeTM.untag`: the value, if it has a given type.

## Main results

* `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_tag`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_tagOf`,
  `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_untag`: the pairing, the index and the
  value.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpaceWithOutput Cslib.Encoding

variable {κ : Type} [Finite κ] {Z : κ → Type} (enc : ∀ k, Z k ↪ List Bool)

variable {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}

/-- A value of one type, as a tagged value. -/
theorem ComputableInSpaceWithOutput.budget_tag (k : κ) {f : α → Z k}
    (hf : ComputableInSpaceWithOutput f encA (enc k) S) :
    ComputableInSpaceWithOutput (fun a => (⟨k, f a⟩ : Σ k, Z k)) encA
      (encSigma (encFinite κ) enc) S :=
  (budget_prod (budget_const (encB := encFinite κ) k)
    (hf.of_enc_eq (encC := encBits) (g := fun a => enc k (f a)) fun _ => rfl)).of_enc_eq fun _ =>
      rfl

/-- The tag of a tagged value. -/
theorem ComputableInSpaceWithOutput.budget_tagOf {f : α → Σ k, Z k}
    (hf : ComputableInSpaceWithOutput f encA (encSigma (encFinite κ) enc) S) :
    ComputableInSpaceWithOutput (fun a => (f a).1) encA (encFinite κ) S :=
  (hf.of_enc_eq (encC := encProd (encFinite κ) encBits)
    (g := fun a => ((f a).1, enc (f a).1 (f a).2)) fun _ => rfl).fst'

open Classical in
/-- The value of a tagged value, if it has the type `k`. -/
noncomputable def untag (k : κ) (x : Σ k, Z k) : Option (Z k) :=
  if h : x.1 = k then some (h ▸ x.2) else none

omit [Finite κ] in
theorem untag_mk (k : κ) (z : Z k) : untag k ⟨k, z⟩ = some z := by simp [untag]

theorem ComputableInSpaceWithOutput.budget_untag (k : κ) {f : α → Σ k, Z k}
    (hf : ComputableInSpaceWithOutput f encA (encSigma (encFinite κ) enc) S) :
    ComputableInSpaceWithOutput (fun a => untag k (f a)) encA (encSilentOption (enc k)) S := by
  classical
  have hpair := hf.of_enc_eq (encC := encProd (encFinite κ) encBits)
    (g := fun a => ((f a).1, enc (f a).1 (f a).2)) fun _ => rfl
  have hsome := budget_optionSome hpair.snd'
  have hnone : ComputableInSpaceWithOutput (fun _ : α => (none : Option (List Bool))) encA
    (encSilentOption encBits) S := budget_const none
  refine (budget_ite (budget_finite (encC := encBool) (fun k' => decide (k' = k))
    (budget_tagOf enc hf)) hsome hnone).of_enc_eq fun a => ?_
  rcases f a with ⟨k', z⟩
  by_cases h : k' = k
  · subst h
    simp [untag]
  · simp [untag, h]

end Turing.MultiTapeTM
