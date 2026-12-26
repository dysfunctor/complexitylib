/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Typing

/-!
# Resolving polymorphic uses before unification

Resolve each variable into a monomorphic term. A lambda parameter stands for one
de Bruijn index. A let binding stands for its definition, with references to the
surrounding stack shifted each time a new lambda intervenes. Distinct occurrences
have distinct type slots even when the resolved terms are syntactically equal.

The translation of `let x = d in b` is `(λ_. b[d/x]) d`. The additional copy
forces `d` to be checked even when `x` has no occurrences. No fresh type names or
type information are needed to compute this translation.

## Main results

* `expand_iff_scoped` characterizes which terms can be expanded.
* `expand_closedAt` supplies the scope condition for the STLC compiler.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open LocallyNameless.Untyped

namespace Expansion

/-- Insert a new stack entry below the first `k` local binders. -/
@[expose] def shift (k : ℕ) : Term Empty → Term Empty
  | .bvar i => .bvar (if i < k then i else i + 1)
  | .fvar x => nomatch x
  | .abs t => .abs (shift (k + 1) t)
  | .app f x => .app (shift k f) (shift k x)

/-- Expand relative to a list of templates for enclosing variables. -/
@[expose] def resolve (ts : List (Term Empty)) : Expr → Option (Term Empty)
  | .var i => ts[i]?
  | .lam b => (resolve (.bvar 0 :: ts.map (shift 0)) b).map Term.abs
  | .app f x => return .app (← resolve ts f) (← resolve ts x)
  | .letE d b => do
    let t ← resolve ts d
    let u ← resolve ((t :: ts).map (shift 0)) b
    return .app (.abs u) t

/-- Initially every enclosing entry is monomorphic. -/
@[expose] def inputs (n : ℕ) : List (Term Empty) :=
  (List.range n).map Term.bvar

theorem resolve_isSome (ts : List (Term Empty)) (e : Expr) :
    (resolve ts e).isSome ↔ e.Scoped ts.length := by
  induction e generalizing ts with
  | var i => simp [resolve, Expr.Scoped]
  | lam b ih => simp only [resolve, Option.isSome_map, ih, List.length_cons, List.length_map,
      Expr.Scoped]
  | app f x fn arg =>
    simp only [resolve, Expr.Scoped, ← fn, ← arg]
    cases resolve ts f <;> cases resolve ts x <;> simp
  | letE d b value body =>
    simp only [resolve, Expr.Scoped, ← value]
    cases resolve ts d with
    | none => simp
    | some t =>
      simpa [Option.isSome_bind] using body ((t :: ts).map (shift 0))

private theorem shift_closedAt {t : Term Empty} {m k : ℕ} (lc : t.LcAt m) :
    (shift k t).LcAt (m + 1) := by
  induction t generalizing m k with
  | fvar x => nomatch x
  | bvar i =>
    simp only [shift, Term.LcAt, decide_eq_true_eq] at *
    split <;> omega
  | abs _ ih => exact ih lc
  | app _ _ fn arg =>
    simp only [shift, Term.LcAt, Bool.and_eq_true] at *
    exact ⟨fn lc.1, arg lc.2⟩

private theorem under {ts : List (Term Empty)} {n : ℕ}
    (h : ∀ t ∈ ts, t.LcAt n) :
    ∀ t ∈ ts.map (shift 0), t.LcAt (n + 1) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact shift_closedAt (h u hu)

theorem resolve_closedAt {ts : List (Term Empty)} {n : ℕ} {e : Expr} {t : Term Empty}
    (h : ∀ t ∈ ts, t.LcAt n) (eq : resolve ts e = some t) : t.LcAt n := by
  induction e generalizing n ts t with
  | var i => exact h t (List.mem_of_getElem? eq)
  | lam b ih =>
    obtain ⟨u, he, rfl⟩ := Option.map_eq_some_iff.mp eq
    rw [Term.LcAt]
    apply ih _ he
    exact List.forall_mem_cons.mpr ⟨by simp, under h⟩
  | app f x fn arg =>
    simp only [resolve, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨_, hf, _, hx, rfl⟩ := eq
    exact Bool.and_eq_true_iff.mpr ⟨fn h hf, arg h hx⟩
  | letE d b value body =>
    simp only [resolve, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨_, hd, _, hb, rfl⟩ := eq
    have v := value h hd
    rw [Term.LcAt, Term.LcAt, Bool.and_eq_true]
    refine ⟨body ?_ hb, v⟩
    exact under (List.forall_mem_cons.mpr ⟨v, h⟩)

end Expansion

/-- Expand under an enclosing stack of `n` monomorphic assumptions. -/
@[expose] def expand (n : ℕ) (e : Expr) : Option (Term Empty) :=
  Expansion.resolve (Expansion.inputs n) e

theorem expand_iff_scoped {n : ℕ} {e : Expr} : (expand n e).isSome ↔ e.Scoped n := by
  simp only [expand, Expansion.resolve_isSome, Expansion.inputs, List.length_map, List.length_range]

theorem expand_closedAt {n : ℕ} {e : Expr} {t : Term Empty} (h : expand n e = some t) :
    t.LcAt n := by
  apply Expansion.resolve_closedAt _ h
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  simpa using List.mem_range.mp hi

end Cslib.LambdaCalculus.HindleyMilner
