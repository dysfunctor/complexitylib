/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators

/-!
# Splicing deciders

A decidable problem `A` that is constant on a problem `B` has a decider that is fast and small on
`B`: decide `B` first, answer the constant on `B`, and run a decider of `A` elsewhere. On `B` the
time and space of the spliced machine are those of the test for `B`, up to a constant factor and the
input length (`Turing.MultiTapeTM.exists_decider_ite_of_indicator_eq`). The bounds of the decider of
`A` are irrelevant there. Machine-level complexity cores for `P` and `PSPACE` use this to pass from
machines to classes.

## Main results

* `Turing.MultiTapeTM.exists_decider_ite_of_indicator_eq`: the spliced decider of `A`, with its time
  and space on `B`.
-/

public section

namespace Turing.MultiTapeTM

/-- Splicing a decider of `B` with a decider of `A` when `indicator A` is constant `b` on `B`
produces a decider of `A` whose time and space on `B` scale linearly in the test's bounds plus
`|enc x| + 1`. -/
theorem exists_decider_ite_of_indicator_eq {β : Type} {enc : β ↪ List Bool}
    {A B : Set β} (hA : IsDecidable A enc) {c : β → Bool} {Tc Sc : β → ℕ}
    (hcO : ComputableInOWithOutput c enc encBool Tc Sc) (hcB : ∀ x, x ∈ B ↔ c x = true)
    {b : Bool} (hBA : ∀ x ∈ B, indicator A x = b) :
    ∃ (k k' : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k' Bool State),
      (∀ a, tm.Computes (enc a) [indicator A a]) ∧
      ∀ x ∈ B, tm.ComputesInTimeAndSpace (enc x) [indicator A x]
        (k * (Tc x + (enc x).length + 1)) (k * (Sc x + (enc x).length + 1)) := by
  obtain ⟨tA, sA, hAc⟩ := hA
  have hAO : ComputableInOWithOutput (indicator A) enc encBool tA (fun a => tA a + sA a) :=
    .of_bounds hAc 1 (fun _ => by omega) (fun _ => by omega) fun a =>
      le_trans (hAc.length_le a) (by omega)
  have hite := hcO.ite (ComputableInOWithOutput.const (encMid := encBool) b) hAO
  have heq : (fun x => if c x then b else indicator A x) = indicator A := funext fun x => by
    split_ifs with hx
    · exact (hBA x ((hcB x).mpr hx)).symm
    · rfl
  rw [heq] at hite
  obtain ⟨k, ⟨k', State, hfin, tm, htm⟩, -⟩ := hite
  refine ⟨k, k', State, hfin, tm, fun a => (htm a).1, fun x hxB => ?_⟩
  have hx := htm x
  simp only [(hcB x).mp hxB, ↓reduceIte] at hx
  exact hx

end Turing.MultiTapeTM
