/-
Copyright (c) 2026 lean-canny contributors, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Binary-counted folds in polynomial space

`Nat.fold` visits the indices below a binary count in increasing order. The step receives the
original input, current index and accumulator. Its native computation may use arbitrary time in
polynomial space. A polynomial bound on all encoded accumulator prefixes suffices for the fold;
the count itself need not be polynomially bounded.

## Main results

* `Turing.MultiTapeTM.ComputableInPolySpace.natFold`: a fold with bounded accumulators.
* `Turing.MultiTapeTM.ComputableInPolySpace.natFold_spec`: a prefix invariant gives both
  the space certificate and the final postcondition.
* `Turing.MultiTapeTM.ComputableInPolySpace.rangeFold`: fold over `0, …, n y - 1` for unary `n`,
  with a polynomial-space combine step and no `Inhabited` assumptions.
* `Turing.MultiTapeTM.ComputableInPolySpace.anyRange`,
  `Turing.MultiTapeTM.ComputableInPolySpace.allRange`: Boolean scans over `List.range (n y)` for
  unary `n`.

## References

Adapted from the lean-canny contributors' Computation/TidyBoundedFold.lean at
[`2a50a2ee`](https://github.com/SamuelSchlesinger/lean-canny/blob/2a50a2ee00ae0699cc3f0c2bff5100c4687d2d8e/LeanCanny/Computation/TidyBoundedFold.lean).
The port uses the standard `Nat.fold` and the existing plain space calculus, with no separate
machine or computability predicate.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolySpace

variable {α β : Type} {encIn : α ↪ List Bool} {encState : β ↪ List Bool}

private def advance (step : α → ℕ → β → β) (p : α × ℕ × β) : α × ℕ × β :=
  (p.1, p.2.1 + 1, step p.1 p.2.1 p.2.2)

private theorem iterate_advance (step : α → ℕ → β → β) (x : α) (init : β) (k : ℕ) :
    (advance step)^[k] (x, 0, init) = (x, k, k.fold (fun i _ a => step x i a) init) := by
  induction k with
  | zero => simp only [Function.iterate_zero_apply, Nat.fold_zero]
  | succ k ih => rw [Function.iterate_succ_apply', ih, Nat.fold_succ]; rfl

/-- A fold over a binary count is polynomial-space when its step and seed are polynomial-space
and every accumulator prefix has polynomially bounded encoded length. -/
theorem natFold [Inhabited α] [Inhabited β]
    {step : α → ℕ → β → β} {init : α → β} {count bound : α → ℕ}
    (hcount : ComputableInPolyTime count encIn encNat)
    (hinit : ComputableInPolySpace init encIn encState)
    (hstep : ComputableInPolySpace (fun p : α × ℕ × β => step p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encNat encState)) encState)
    (hbound : PolyBounded (fun x => (encIn x).length) bound)
    (hstates : ∀ x k, k ≤ count x →
      (encState (k.fold (fun i _ a => step x i a) (init x))).length ≤ bound x) :
    ComputableInPolySpace
      (fun x => (count x).fold (fun i _ a => step x i a) (init x)) encIn encState := by
  have hadvance : ComputableInPolySpace (advance step)
      (encProd encIn (encProd encNat encState)) (encProd encIn (encProd encNat encState)) :=
    (of_polyTime (by polytime)).prod ((of_polyTime (by polytime)).prod hstep)
  have hstart : ComputableInPolySpace (fun x => (x, 0, init x))
      encIn (encProd encIn (encProd encNat encState)) :=
    id'.prod ((of_polyTime (by polytime)).prod hinit)
  have hrun := iterate hcount hstart hadvance
    (B := fun x => 2 * (encIn x).length + 2 * (encNat (count x)).length + bound x + 2)
    (by growth_poly) (fun x k hk => by
    rw [iterate_advance]
    have hi := length_encNat_mono hk
    have ha := hstates x k hk
    simp only [length_encProd]
    omega)
  have hout : ComputableInPolySpace (fun p : α × ℕ × β => p.2.2)
      (encProd encIn (encProd encNat encState)) encState := of_polyTime (by polytime)
  exact (hout.comp hrun).congr fun x => by rw [iterate_advance]

/-- A prefix invariant proves the fold's polynomial-space certificate and its final
postcondition. The invariant and bound are proof data; only the count, seed and step run. -/
theorem natFold_spec [Inhabited α] [Inhabited β]
    {step : α → ℕ → β → β} {init : α → β} {count bound : α → ℕ}
    (hcount : ComputableInPolyTime count encIn encNat)
    (hinit : ComputableInPolySpace init encIn encState)
    (hstep : ComputableInPolySpace (fun p : α × ℕ × β => step p.1 p.2.1 p.2.2)
      (encProd encIn (encProd encNat encState)) encState)
    (invariant : α → ℕ → β → Prop)
    (hzero : ∀ x, invariant x 0 (init x))
    (hnext : ∀ x k a, k < count x → invariant x k a → invariant x (k + 1) (step x k a))
    (hbound : PolyBounded (fun x => (encIn x).length) bound)
    (hsize : ∀ x k a, k ≤ count x → invariant x k a → (encState a).length ≤ bound x) :
    ComputableInPolySpace
      (fun x => (count x).fold (fun i _ a => step x i a) (init x)) encIn encState ∧
      ∀ x, invariant x (count x) ((count x).fold (fun i _ a => step x i a) (init x)) := by
  have htrace (x : α) (k : ℕ) (hk : k ≤ count x) :
      invariant x k (k.fold (fun i _ a => step x i a) (init x)) := by
    induction k with
    | zero => simpa only [Nat.fold_zero] using hzero x
    | succ k ih =>
      rw [Nat.fold_succ]
      exact hnext x k _ (by omega) (ih (by omega))
  exact ⟨natFold hcount hinit hstep hbound (fun x k hk => hsize x k _ hk (htrace x k hk)),
    fun x => htrace x (count x) le_rfl⟩

private theorem fold_min_eq {α β : Type} (comb : β → α → β) (init : β) {n : ℕ} (f : ℕ → α) :
    ∀ m ≤ n, m.fold (fun i _ acc => comb acc (f (min n i))) init =
      m.fold (fun i _ acc => comb acc (f i)) init
  | 0, _ => by simp
  | m + 1, hm => by
      rw [Nat.fold_succ, Nat.fold_succ, fold_min_eq comb init f m (by omega),
        Nat.min_eq_right (by omega)]

private theorem fold_or_eq_any (f : ℕ → Bool) :
    ∀ m, m.fold (fun i _ acc => acc || f i) false = (List.range m).any f
  | 0 => by simp
  | m + 1 => by
      rw [Nat.fold_succ, fold_or_eq_any f m, List.range_succ, List.any_append, List.any_cons,
        List.any_nil, Bool.or_false]

/-- Fold over indices `0, …, n y - 1` in polynomial space, taking `n` in unary and bounding
the encoded accumulator along all prefixes. -/
theorem rangeFold {γ α β : Type}
    {enc : γ ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {n bound : γ → ℕ} {f : γ → ℕ → α} (comb : β → α → β) (init : β)
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolySpace (fun p : γ × ℕ => f p.1 p.2) (encProd enc encUnary) encA)
    (hcomb : ComputableInPolySpace (fun p : β × α => comb p.1 p.2) (encProd encB encA) encB)
    (hbound : PolyBounded (fun y => (enc y).length) bound)
    (hstates : ∀ y m, m ≤ n y →
      (encB (m.fold (fun i _ acc => comb acc (f y i)) init)).length ≤ bound y) :
    ComputableInPolySpace
      (fun y => (n y).fold (fun i _ acc => comb acc (f y i)) init) enc encB := by
  rcases isEmpty_or_nonempty γ with hγ | ⟨⟨y₀⟩⟩
  · exact of_polyTime (ComputableInPolyTime.of_finite _)
  let _ : Inhabited γ := ⟨y₀⟩
  let _ : Inhabited β := ⟨init⟩
  have hstep : ComputableInPolySpace
      (fun p : γ × ℕ × β => comb p.2.2 (f p.1 (min (n p.1) p.2.1)))
      (encProd enc (encProd encNat encB)) encB :=
    hcomb.comp
      ((of_polyTime (f := fun p : γ × ℕ × β => p.2.2) (by polytime)).prod
        (hf.comp (of_polyTime (f := fun p : γ × ℕ × β => (p.1, min (n p.1) p.2.1))
          (by polytime))))
  exact (natFold (step := fun y i acc => comb acc (f y (min (n y) i)))
    (init := fun _ => init) (count := n) (bound := bound)
    (by polytime) (of_polyTime (by polytime)) hstep hbound
    (fun y m hm => by
      rw [fold_min_eq comb init (f y) m hm]
      exact hstates y m hm)).congr fun y => fold_min_eq comb init (f y) (n y) le_rfl

/-- Existential scan over `List.range (n y)` in polynomial space, for unary `n`. -/
theorem anyRange {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {f : γ → ℕ → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolySpace (fun p : γ × ℕ => f p.1 p.2) (encProd enc encUnary) encBool) :
    ComputableInPolySpace (fun y => (List.range (n y)).any (f y)) enc encBool :=
  (rangeFold (· || ·) false (bound := fun _ => 1) hn hf
    (of_polyTime ComputableInPolyTime.bool_or) (.const 1) fun _ _ _ => by simp).congr
    fun y => fold_or_eq_any (f y) (n y)

/-- Universal scan over `List.range (n y)` in polynomial space, for unary `n`. -/
theorem allRange {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {f : γ → ℕ → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolySpace (fun p : γ × ℕ => f p.1 p.2) (encProd enc encUnary) encBool) :
    ComputableInPolySpace (fun y => (List.range (n y)).all (f y)) enc encBool :=
  ((of_polyTime ComputableInPolyTime.bool_not).comp
    (anyRange (f := fun y i => !f y i) hn
      ((of_polyTime ComputableInPolyTime.bool_not).comp hf))).congr fun y => by
      simp [List.all_eq_not_any_not]

end Turing.MultiTapeTM.ComputableInPolySpace
