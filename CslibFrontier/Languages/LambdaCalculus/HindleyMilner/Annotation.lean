/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Region
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.TypeSlotPosition

/-!
# Source types inside one region

Index both results and binders by their positions in a preorder array. One
valuation supplies every slot, so an equation at an application relates the
actual types of both children. Indices are relative to the syntax rows.

## Main results

* `Region.Annotated.types` projects to a typing.
* `Region.Annotated.unabstract` recovers the enclosing parameters.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open LocallyNameless.Untyped

namespace Region

universe u v

variable {Base : Type u} {X : Type v} {db : Results Base}
  {Δ : List (Mono Base X)} {a : Mono Base X} {r : Region} {i : ℕ}
  {τ : ℕ → Mono Base X}

/-- Joint typing equations at a row and its descendants. -/
@[expose] def Annotated (db : Results Base) (τ : ℕ → Mono Base X) :
    List (Mono Base X) → ℕ → Region → Prop
  | Δ, i, .bvar j => Δ[j]? = some (τ (2 * i))
  | _, i, .fvar j => Instance (db j) (τ (2 * i))
  | Δ, i, .abs b =>
    τ (2 * i) = .arrow (τ (2 * i + 1)) (τ (2 * (i + 1))) ∧
    Annotated db τ (τ (2 * i + 1) :: Δ) (i + 1) b
  | Δ, i, .app f x =>
    τ (2 * (i + 1)) = .arrow (τ (2 * (i + 1 + f.nodeCount))) (τ (2 * i)) ∧
    Annotated db τ Δ (i + 1) f ∧ Annotated db τ Δ (i + 1 + f.nodeCount) x

theorem Annotated.types (h : Annotated db τ Δ i r) :
    Types db Δ r (τ (2 * i)) := by
  induction r generalizing i Δ with
  | bvar | fvar => exact h
  | abs _ ih => exact ⟨_, _, h.1, ih h.2⟩
  | app _ _ fn arg => exact ⟨_, h.1 ▸ fn h.2.1, arg h.2.2⟩

theorem Annotated.unabstract (h : Annotated db τ [] 0 (abstract Δ.length r))
    (res : τ 0 = curry Δ a) :
    Annotated db τ Δ Δ.length r ∧ τ (2 * Δ.length) = a := by
  induction Δ generalizing r a with
  | nil => exact ⟨h, res⟩
  | cons d ds ih =>
    obtain ⟨ann, eq⟩ := ih (r := .abs r) (a := .arrow d a) h res
    rw [Annotated, eq, Ty.arrow.injEq] at ann
    rw [List.length_cons]
    exact ⟨ann.1.1 ▸ ann.2, ann.1.2.symm⟩

/-- The body starts five rows after the inserted check. -/
theorem Annotated.check_body {d b : Region} (h : Annotated db τ Δ i (check d b)) :
    Annotated db τ Δ (i + 5) b ∧ τ (2 * (i + 5)) = τ (2 * i) := by
  simp only [check, Annotated, Term.nodeCount, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.some.injEq] at h
  obtain ⟨arg, ⟨body, ⟨fst, snd, eq⟩, ok⟩, _⟩ := h
  rw [arg] at body
  rw [body] at fst
  obtain ⟨l, r⟩ := Ty.arrow.inj fst
  rw [← r] at snd
  exact ⟨ok, l.trans (eq.trans (Ty.arrow.inj snd).2.symm)⟩

/-- Apply the numerical assignment to the shape of a translated term. -/
@[expose] def annotation (τ : ℕ → Mono Base X) (i : ℕ) (t : Term Empty) :=
  TypeAssignment.ofSlots t (τ ∘ TypeSlot.position i)

theorem annotation_root {t : Term Empty} : (annotation τ i t).root = τ (2 * i) := by
  rw [annotation, TypeAssignment.ofSlots_root]
  rfl

end Region

end Cslib.LambdaCalculus.HindleyMilner
