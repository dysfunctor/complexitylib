/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Region
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Typing

/-!
# Compiling lets to independent regions

Number each let after its definition and before its body. The definition becomes one
closed region. Its enclosing lambda parameters are explicit arguments, with
no parameter for any enclosing let. References to earlier declarations use
their assigned numbers. An extra call at the binding site preserves constraints
on the surrounding parameters even when the declaration is unused.

## Main results

* `compile` produces a table and a root in one traversal.
* `compile_iff` states exactly when the translation succeeds.
* `compile_ordered` proves that every reference points to an earlier entry.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

/-- Lambda parameters are stored by level. A declaration stores its number
and the number of lambda parameters in its defining scope. -/
inductive Binding
  /-- Monomorphic lambda parameter. -/
  | param (level : ℕ)
  /-- The declaration index and number of enclosing lambda parameters. -/
  | decl (name arity : ℕ)

/-- Read a binding under `depth` lambda parameters. -/
@[expose] def Binding.read (depth : ℕ) : Binding → Region
  | .param level => .bvar (depth - (level + 1))
  | .decl name arity => .call name arity (depth - arity)

/-- A table of definitions, followed by a root using the table. -/
structure Plan where
  /-- One closed region per let. -/
  defs : List Region
  /-- The root retains its enclosing stack. -/
  root : Region

/-- Compile with `next` the number of the first available declaration. -/
@[expose] def compile (env : List Binding) (depth next : ℕ) : Expr → Option Plan
  | .var i => env[i]?.map fun x => ⟨[], x.read depth⟩
  | .lam b => (compile (.param depth :: env) (depth + 1) next b).map fun p =>
      ⟨p.defs, .abs p.root⟩
  | .app f x => do
    let p ← compile env depth next f
    let q ← compile env depth (next + p.defs.length) x
    return ⟨p.defs ++ q.defs, .app p.root q.root⟩
  | .letE d b => do
    let p ← compile env depth next d
    let name := next + p.defs.length
    let q ← compile (.decl name depth :: env) depth (name + 1) b
    return ⟨p.defs ++ (.abstract depth p.root :: q.defs),
      .check (.call name depth 0) q.root⟩

/-- Compile with a stack of `n` monomorphic assumptions. -/
@[expose] def plan (n : ℕ) (e : Expr) :=
  compile ((List.range n).reverse.map Binding.param) n 0 e

/-- The declaration numbers used by a region, including repetitions. -/
@[expose] def Region.reads : Region → List ℕ
  | .bvar _ => []
  | .fvar i => [i]
  | .abs b => Region.reads b
  | .app f x => Region.reads f ++ Region.reads x

/-- Well-scoped region making use only of earlier declarations. -/
@[expose] def Region.Scoped (depth next : ℕ) : Region → Prop
  | .bvar i => i < depth
  | .fvar i => i < next
  | .abs b => Region.Scoped (depth + 1) next b
  | .app f x => Region.Scoped depth next f ∧ Region.Scoped depth next x

/-- A table predicate with access to the number of each entry. -/
@[expose] def Plan.Each (P : ℕ → Region → Prop) (start : ℕ) (rs : List Region) :=
  ∀ i r, rs[i]? = some r → P (start + i) r

variable {env : List Binding} {next depth : ℕ} {p : Plan} {e : Expr}

theorem Plan.each_cons {P : ℕ → Region → Prop} {k : ℕ} {r : Region} {rs : List Region} :
    Each P k (r :: rs) ↔ P k r ∧ Each P (k + 1) rs := by
  constructor
  · exact fun h => ⟨h 0 r rfl, fun i s hs => by
      rw [Nat.add_assoc, Nat.add_comm 1 i]
      exact h (i+1) s hs⟩
  · rintro ⟨first, rest⟩ (_ | i) s hs
    · obtain rfl := Option.some.inj hs
      exact first
    · rw [show k + (i+1) = k + 1 + i by omega]
      exact rest i _ hs

theorem Plan.each_append {P : ℕ → Region → Prop} {k : ℕ} {rs ss : List Region} :
    Each P k (rs ++ ss) ↔ Each P k rs ∧ Each P (k + rs.length) ss := by
  constructor
  · intro h
    constructor
    · intro i r hi
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
      exact h i _ ((List.getElem?_append_left lt).trans hi)
    · intro i r hi
      rw [Nat.add_assoc]
      exact h _ _ (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, hi])
  · rintro ⟨a, b⟩ i r hi
    by_cases lt : i < rs.length
    · rw [List.getElem?_append_left lt] at hi
      exact a i r hi
    · rw [List.getElem?_append_right (by omega)] at hi
      rw [show k + i = k + rs.length + (i - rs.length) by omega]
      exact b _ r hi

/-- Every declaration is closed and accesses only earlier entries. -/
@[expose] def Plan.Ordered (p : Plan) (depth start : ℕ) :=
  Each (Region.Scoped 0) start p.defs ∧ p.root.Scoped depth (start + p.defs.length)

/-- The binding is available at this depth and declaration number. -/
@[expose] def Binding.Valid (depth next : ℕ) : Binding → Prop
  | .param level => level < depth
  | .decl name arity => name < next ∧ arity ≤ depth

private theorem Region.scope_mono {k : ℕ} {r : Region} (h : r.Scoped depth next)
    (le : next ≤ k) : r.Scoped depth k := by
  induction r generalizing depth with
  | fvar => exact Nat.lt_of_lt_of_le h le
  | bvar => exact h
  | abs _ ih => exact ih h
  | app _ _ f x => exact ⟨f h.1, x h.2⟩

/-- Closing over all parameters produces a region with no loose variables. -/
theorem Region.scope_abstract {r : Region} (h : r.Scoped depth next) :
    (abstract depth r).Scoped 0 next := by
  induction depth generalizing r with
  | zero => exact h
  | succ n ih => exact ih (r := .abs r) h

private theorem Region.scope_call {name n i : ℕ} (lt : name < next) (le : i + n ≤ depth) :
    (call name n i).Scoped depth next := by
  induction n generalizing i with
  | zero => exact lt
  | succ n ih =>
    rw [call, Scoped, Scoped]
    exact ⟨ih (by omega), by omega⟩

private theorem valid_mono {d k : ℕ} (ok : ∀ b ∈ env, Binding.Valid depth next b)
    (hd : depth ≤ d) (hk : next ≤ k) : ∀ b ∈ env, Binding.Valid d k b := by
  intro b hb
  specialize ok b hb
  cases b <;> simp only [Binding.Valid] at * <;> omega

theorem compile_ordered (ok : ∀ b ∈ env, Binding.Valid depth next b)
    (eq : compile env depth next e = some p) : p.Ordered depth next := by
  induction e generalizing env depth next p with
  | var i =>
    obtain ⟨b, get, rfl⟩ := Option.map_eq_some_iff.mp eq
    have h := ok b (List.mem_of_getElem? get)
    refine ⟨by simp [Plan.Each], ?_⟩
    cases b with
    | param k =>
      simp only [Binding.Valid] at h
      simp only [Binding.read, Region.Scoped]
      omega
    | decl n k =>
      exact Region.scope_call h.1 (by have := h.2; omega)
  | lam b ih =>
    obtain ⟨q, h, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ih (p := q) (depth := depth + 1) (env := .param depth :: env)
      (List.forall_mem_cons.mpr ⟨Nat.lt_succ_self _,
        valid_mono ok (by omega) le_rfl⟩) h
  | app f x fn arg =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨p, hp, q, hq, rfl⟩ := eq
    obtain ⟨d, r⟩ := fn ok hp
    obtain ⟨d', r'⟩ := arg (valid_mono ok le_rfl (Nat.le_add_right ..)) hq
    simp only [Plan.Ordered, Plan.each_append, List.length_append, Region.Scoped, ← Nat.add_assoc]
    exact ⟨⟨d, d'⟩, Region.scope_mono r (Nat.le_add_right ..), r'⟩
  | letE d b value body =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨p, hp, q, hq, rfl⟩ := eq
    obtain ⟨d, r⟩ := value ok hp
    obtain ⟨d', r'⟩ := body (depth := depth) (next := next + p.defs.length + 1)
      (env := .decl (next + p.defs.length) depth :: env) (List.forall_mem_cons.mpr
        ⟨⟨Nat.lt_succ_self _, le_rfl⟩, valid_mono ok le_rfl (by omega)⟩) hq
    simp only [Plan.Ordered, Plan.each_append, Plan.each_cons, List.length_append,
      List.length_cons, Region.check, Region.Scoped]
    rw [show next + (p.defs.length + (q.defs.length + 1)) =
      next + p.defs.length + 1 + q.defs.length by omega]
    exact ⟨⟨d, Region.scope_abstract r, d'⟩, ⟨by omega, r'⟩,
      Region.scope_call (by omega) (by omega)⟩

theorem compile_iff :
    (compile env depth next e).isSome ↔ e.Scoped env.length := by
  induction e generalizing env depth next with
  | var i => simp [compile, Expr.Scoped]
  | lam b ih => simp [compile, Expr.Scoped, ih]
  | app f x fn arg =>
    simp only [compile, Expr.Scoped, ← fn (env := env) (depth := depth) (next := next)]
    cases compile env depth next f with
    | none => simp
    | some p => simp [Option.isSome_bind, arg]
  | letE d b value body =>
    simp only [compile, Expr.Scoped, ← value (env := env) (depth := depth) (next := next)]
    cases compile env depth next d with
    | none => simp
    | some p => simp [Option.isSome_bind, body]

theorem plan_iff {n : ℕ} : (plan n e).isSome ↔ e.Scoped n := by
  simp [plan, compile_iff]

theorem plan_ordered {n : ℕ} (eq : plan n e = some p) : p.Ordered n 0 := by
  apply compile_ordered _ eq
  simp [Binding.Valid]

end Cslib.LambdaCalculus.HindleyMilner
