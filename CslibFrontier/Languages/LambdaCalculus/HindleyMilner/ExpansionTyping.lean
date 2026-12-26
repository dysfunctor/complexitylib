/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.ExpansionSize
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Principal

/-!
# Let expansion preserves every result type

The invariant relates each expanded template to a scheme whose instances are
exactly the types available to that template under the shared stack. At a let,
a valid proposed scheme can be replaced by a more general one. In the reverse
direction the checked copy gives a typing of the definition, hence one
principal scheme that accommodates every use of the template.

## Main results

* `typing_expand_iff` relates ordinary HM to a simultaneous STLC assignment under
  any fixed monomorphic stack.
* `IdentityTower.expansion` exhibits a family of identity terms whose
  equivalent STLC expansions have exponential size.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open LocallyNameless.Untyped

universe u v

namespace Expansion

variable {Base : Type u} {X : Type v} {Δ : List (Mono Base X)}
  {Γ : List (Scheme Base X)} {ts : List (Term Empty)} {e : Expr} {t : Term Empty}
  {a : Mono Base X}

private theorem shift_lookup (pre : List (Mono Base X)) (i : ℕ) (b : Mono Base X) :
    (pre ++ b :: Δ)[if i < pre.length then i else i+1]? = (pre ++ Δ)[i]? := by
  split
  · rename_i h
    rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · rename_i h
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      show i + 1 - pre.length = (i - pre.length) + 1 by omega, List.getElem?_cons_succ]

private theorem shift_iff (pre : List (Mono Base X)) (b : Mono Base X) :
    HasAssignment [] (pre ++ b :: Δ) (shift pre.length t) a ↔ HasAssignment [] (pre ++ Δ) t a := by
  induction t generalizing pre a with
  | fvar x => nomatch x
  | bvar i => simp only [shift, hasAssignment_bvar, shift_lookup]
  | abs t ih =>
    rw [shift, hasAssignment_abs, hasAssignment_abs]
    exact exists_congr fun d => exists_congr fun c =>
      and_congr_right fun _ => ih (a := c) (d :: pre)
  | app f x fn arg => simp only [shift, hasAssignment_app, fn, arg]

private def Presents (Δ : List (Mono Base X)) (ts : List (Term Empty))
    (Γ : List (Scheme Base X)) :=
  List.Forall₂ (fun t s => ∀ a, HasAssignment [] Δ t a ↔ s.IsInstance a) ts Γ

private theorem Presents.under (h : Presents Δ ts Γ) (b : Mono Base X) :
    Presents (b :: Δ) (ts.map (shift 0)) Γ := by
  rw [Presents, List.forall₂_map_left_iff]
  exact List.Forall₂.imp (fun _ _ ht _ => (shift_iff [] b).trans (ht _)) h

private theorem Presents.lambda (h : Presents Δ ts Γ) (b : Mono Base X) :
    Presents (b :: Δ) (.bvar 0 :: ts.map (shift 0)) (Scheme.mono b :: Γ) := by
  exact List.Forall₂.cons (fun a => by simp) (h.under b)

private theorem Presents.lookup (h : Presents Δ ts Γ) {i : ℕ} (eq : ts[i]? = some t) :
    HasAssignment [] Δ t a ↔ Typing Γ (.var i) a := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp eq
  have rel : List.Forall₂ _ ts Γ := h
  have hj : i < Γ.length := rel.length_eq ▸ hi
  have get : Γ[i]? = some Γ[i] := List.getElem?_eq_some_iff.mpr ⟨hj, rfl⟩
  exact (rel.get hi hj a).trans (Typing.var_iff_of_get get).symm

private theorem presents_let {d b : Expr} {u v : Term Empty}
    (value : ∀ a, HasAssignment [] Δ u a ↔ Typing Γ d a)
    (body : ∀ s : Scheme Base X, (∀ t, HasAssignment [] Δ u t ↔ s.IsInstance t) →
      ∀ x, HasAssignment [] (x :: Δ) v a ↔ Typing (s :: Γ) b a) :
    HasAssignment [] Δ (.app (.abs v) u) a ↔ Typing Γ (.letE d b) a := by
  rw [hasAssignment_app]
  refine Iff.trans ?_ (Typing.let_iff (P := fun z => HasAssignment [] (z :: Δ) v a)
    (fun s inst => body s (fun t => (value t).trans (inst t).symm)))
  simp [hasAssignment_abs, value]

private theorem resolve_iff (h : Presents Δ ts Γ) (eq : resolve ts e = some t) :
    HasAssignment [] Δ t a ↔ Typing Γ e a := by
  induction e generalizing ts Δ Γ a t with
  | var i => exact h.lookup eq
  | lam b ih =>
    obtain ⟨u, he, rfl⟩ := Option.map_eq_some_iff.mp eq
    rw [hasAssignment_abs]
    constructor
    · rintro ⟨d, c, rfl, valid⟩
      exact .lam ((ih (h.lambda d) he).mp valid)
    · intro typed
      cases typed with
      | lam h' => exact ⟨_, _, rfl, (ih (h.lambda _) he).mpr h'⟩
  | app f x fn arg =>
    simp only [resolve, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨_, hf, _, hx, rfl⟩ := eq
    rw [hasAssignment_app]
    constructor
    · rintro ⟨_, tf, tx⟩
      exact .app ((fn h hf).mp tf) ((arg h hx).mp tx)
    · intro typed
      cases typed with
      | app tf tx => exact ⟨_, (fn h hf).mpr tf, (arg h hx).mpr tx⟩
  | letE d b value body =>
    simp only [resolve, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨u, hd, v, hb, rfl⟩ := eq
    refine presents_let (fun _ => value h hd) fun s inst x => ?_
    have more : Presents Δ (u :: ts) (s :: Γ) := List.Forall₂.cons inst h
    exact body (more.under x) hb

private theorem inputs_present (Δ : List (Mono Base X)) :
    Presents Δ (inputs Δ.length) (Δ.map Scheme.mono) := by
  rw [Presents, List.forall₂_iff_get]
  refine ⟨by simp [inputs], fun i hi hj => ?_⟩
  simp [inputs, List.getElem?_eq_getElem (by simpa using hj : i < Δ.length)]

end Expansion

variable {Base : Type u} {X : Type v} {Δ : List (Mono Base X)} {e : Expr} {t : Term Empty}
  {a : Mono Base X}

theorem typing_expand_iff (eq : expand Δ.length e = some t) :
    Typing (Δ.map Scheme.mono) e a ↔ HasAssignment [] Δ t a :=
  (Expansion.resolve_iff (Expansion.inputs_present Δ) eq).symm

/-- The size recurrence counts an actual STLC term, still admitting
precisely the identity types. -/
theorem IdentityTower.expansion (n : ℕ) :
    ∃ t, expand 0 (IdentityTower.tower n) = some t ∧ t.LcAt 0 ∧
      2 * t.nodeCount + 3 = 7 * 3 ^ n ∧
      ∀ {Base : Type u} {X : Type v} (a : Mono Base X),
        HasAssignment [] [] t a ↔ ∃ b, a = .arrow b b := by
  obtain ⟨_, m, size, eq⟩ := IdentityTower.sizes n
  rw [expandedSize_eq] at size
  obtain ⟨t, ran, rfl⟩ := Option.map_eq_some_iff.mp size
  refine ⟨t, ran, expand_closedAt ran, eq, ?_⟩
  intro Base X a
  exact (typing_expand_iff (Δ := []) (a := a) ran).symm.trans (IdentityTower.typing_iff n)

end Cslib.LambdaCalculus.HindleyMilner
