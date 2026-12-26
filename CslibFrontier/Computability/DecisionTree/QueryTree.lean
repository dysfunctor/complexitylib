/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import Cslib.Init
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Card
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum

/-!
# Bounded-depth adaptive query trees

A query tree `Cslib.QueryTree ι α β q` queries at most `q` coordinates of an oracle `x : ι → α`
adaptively and returns an output in `β`. Early termination (`QueryTree.ret`) is allowed at any
remaining query budget, and repeated queries along a branch are allowed.

Indexing by the query budget `q : ℕ` lets upper bounds on query complexity sit directly in the type
and ensures `Finite (QueryTree ι α β q)` whenever `ι`, `α`, and `β` are finite.

## Main definitions

* `Cslib.QueryTree`: deterministic adaptive query trees making at most `q` queries to `ι → α`.
* `Cslib.QueryTree.eval`, `Cslib.QueryTree.path`, `Cslib.QueryTree.queryList`,
  `Cslib.QueryTree.queries`, `Cslib.QueryTree.pathQueries`, `Cslib.QueryTree.weaken`.

## Main results

* `Cslib.QueryTree.length_queryList_le`, `Cslib.QueryTree.toFinset_queryList`: a depth-`q` query
  tree makes at most `q` queries in order, whose underlying set is `queries`.
* `Cslib.QueryTree.card_queries_le`: a depth-`q` query tree queries at most `q` distinct positions.
* `Cslib.QueryTree.eval_weaken`, `Cslib.QueryTree.queryList_weaken`: weakening the query budget
  preserves evaluation and the query list.
* `Cslib.QueryTree.pathQueries_path`: `pathQueries` along `path x` recovers `queries x`.
* `Cslib.QueryTree.eval_eq_of_forall_mem_queries`,
  `Cslib.QueryTree.path_eq_of_forall_mem_queries`: agreement on queried coordinates determines the
  output and answer path.
-/

@[expose] public section

universe u v w

namespace Cslib

/-- A deterministic adaptive query tree making at most `q` queries to an oracle `ι → α` and
returning a value in `β`. Leaves may stop early and queries may repeat along a branch. -/
inductive QueryTree (ι : Type u) (α : Type v) (β : Type w) : ℕ → Type (max u v w) where
  /-- Return `out` without making further queries. -/
  | ret {q : ℕ} (out : β) : QueryTree ι α β q
  /-- Query coordinate `i` and continue along the subtree indexed by the answer in `α`. -/
  | query {q : ℕ} (i : ι) (next : α → QueryTree ι α β q) : QueryTree ι α β (q + 1)

namespace QueryTree

variable {ι : Type u} {α : Type v} {β : Type w}

/-- Evaluate a query tree against an oracle `x : ι → α`. -/
def eval : {q : ℕ} → QueryTree ι α β q → (ι → α) → β
  | _, .ret out, _ => out
  | _, .query i next, x => (next (x i)).eval x

/-- Evaluating a leaf returns its output. -/
@[simp, scoped grind =] theorem eval_ret {q : ℕ} (out : β) (x : ι → α) :
    (ret out : QueryTree ι α β q).eval x = out := rfl

/-- Evaluating a query node queries `i` and evaluates the selected subtree. -/
@[simp, scoped grind =] theorem eval_query {q : ℕ} (i : ι) (next : α → QueryTree ι α β q)
    (x : ι → α) :
    (query i next).eval x = (next (x i)).eval x := rfl

/-- List of oracle answers observed along the root-to-leaf path on input `x`. -/
def path : {q : ℕ} → QueryTree ι α β q → (ι → α) → List α
  | _, .ret _, _ => []
  | _, .query i next, x => x i :: (next (x i)).path x

/-- A leaf observes the empty answer path. -/
@[simp, scoped grind =] theorem path_ret {q : ℕ} (out : β) (x : ι → α) :
    (ret out : QueryTree ι α β q).path x = [] := rfl

/-- A query node records `x i` followed by the path in the selected subtree. -/
@[simp, scoped grind =] theorem path_query {q : ℕ} (i : ι) (next : α → QueryTree ι α β q)
    (x : ι → α) :
    (query i next).path x = x i :: (next (x i)).path x := rfl

/-- Ordered list of coordinates queried along the root-to-leaf path on input `x`, preserving
multiplicity when a coordinate is queried more than once. -/
def queryList : {q : ℕ} → QueryTree ι α β q → (ι → α) → List ι
  | _, .ret _, _ => []
  | _, .query i next, x => i :: (next (x i)).queryList x

/-- A leaf makes no queries in order. -/
@[simp, scoped grind =] theorem queryList_ret {q : ℕ} (out : β) (x : ι → α) :
    (ret out : QueryTree ι α β q).queryList x = [] := rfl

/-- A query node records `i` followed by the ordered queries of the selected subtree. -/
@[simp, scoped grind =] theorem queryList_query {q : ℕ} (i : ι) (next : α → QueryTree ι α β q)
    (x : ι → α) :
    (query i next).queryList x = i :: (next (x i)).queryList x := rfl

/-- A depth-`q` query tree makes at most `q` queries in order on every oracle. -/
theorem length_queryList_le {q : ℕ} (t : QueryTree ι α β q) (x : ι → α) :
    (t.queryList x).length ≤ q := by
  induction t with
  | ret _ => simp
  | query i next ih =>
    simp only [queryList_query, List.length_cons]
    exact Nat.add_le_add_right (ih (x i)) 1

scoped grind_pattern length_queryList_le => (t.queryList x).length

/-- Finite set of coordinates queried along the root-to-leaf path on input `x`. -/
def queries [DecidableEq ι] : {q : ℕ} → QueryTree ι α β q → (ι → α) → Finset ι
  | _, .ret _, _ => ∅
  | _, .query i next, x => insert i ((next (x i)).queries x)

/-- A leaf makes no queries. -/
@[simp, scoped grind =] theorem queries_ret [DecidableEq ι] {q : ℕ} (out : β) (x : ι → α) :
    (ret out : QueryTree ι α β q).queries x = ∅ := rfl

/-- A query node queries `i` together with the queries of the selected subtree. -/
@[simp, scoped grind =] theorem queries_query [DecidableEq ι] {q : ℕ} (i : ι)
    (next : α → QueryTree ι α β q) (x : ι → α) :
    (query i next).queries x = insert i ((next (x i)).queries x) := rfl

/-- Deduplicating `queryList x` recovers the queried coordinate set `queries x`. -/
@[simp, scoped grind =] theorem toFinset_queryList [DecidableEq ι] {q : ℕ}
    (t : QueryTree ι α β q) (x : ι → α) :
    (t.queryList x).toFinset = t.queries x := by
  induction t with
  | ret _ => simp
  | query i next ih => simp [ih (x i)]

/-- Finite set of coordinates queried along the path determined by answer list `as`. -/
def pathQueries [DecidableEq ι] : {q : ℕ} → QueryTree ι α β q → List α → Finset ι
  | _, .ret _, _ => ∅
  | _, .query _ _, [] => ∅
  | _, .query i next, a :: as => insert i ((next a).pathQueries as)

/-- A leaf queries no coordinates along any answer list. -/
@[simp, scoped grind =] theorem pathQueries_ret [DecidableEq ι] {q : ℕ} (out : β) (as : List α) :
    (ret out : QueryTree ι α β q).pathQueries as = ∅ := rfl

/-- A query node given an empty answer list queries no coordinates. -/
@[simp, scoped grind =] theorem pathQueries_query_nil [DecidableEq ι] {q : ℕ} (i : ι)
    (next : α → QueryTree ι α β q) :
    (query i next).pathQueries [] = ∅ := rfl

/-- A query node given `a :: as` queries `i` and follows branch `a` along `as`. -/
@[simp, scoped grind =] theorem pathQueries_query_cons [DecidableEq ι] {q : ℕ} (i : ι)
    (next : α → QueryTree ι α β q) (a : α) (as : List α) :
    (query i next).pathQueries (a :: as) = insert i ((next a).pathQueries as) := rfl

/-- Replaying `pathQueries` along the answers `path x` recovers `queries x`. -/
@[simp, scoped grind =] theorem pathQueries_path [DecidableEq ι] {q : ℕ} (t : QueryTree ι α β q)
    (x : ι → α) : t.pathQueries (t.path x) = t.queries x := by
  induction t with
  | ret _ => rfl
  | query i next ih => simp [ih]

/-- A depth-`q` query tree makes at most `q` distinct queries on every oracle. -/
theorem card_queries_le [DecidableEq ι] {q : ℕ} (t : QueryTree ι α β q) (x : ι → α) :
    (t.queries x).card ≤ q := by
  induction t with
  | ret _ => simp
  | query i next ih =>
    simp only [queries_query]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih (x i)) 1)

scoped grind_pattern card_queries_le => (t.queries x).card

/-- Embed a query tree of budget `q₁` into any larger query budget `q₂ ≥ q₁`. -/
def weaken : {q₁ q₂ : ℕ} → QueryTree ι α β q₁ → q₁ ≤ q₂ → QueryTree ι α β q₂
  | _, _, .ret out, _ => .ret out
  | _ + 1, _ + 1, .query i next, h =>
    .query i fun a => (next a).weaken (Nat.le_of_succ_le_succ h)

/-- Weakening the query budget of a query tree does not change its evaluation. -/
@[simp, scoped grind =] theorem eval_weaken {q₁ q₂ : ℕ} (t : QueryTree ι α β q₁) (h : q₁ ≤ q₂)
    (x : ι → α) : (t.weaken h).eval x = t.eval x := by
  induction t generalizing q₂ with
  | ret _ => simp only [weaken, eval]
  | query i next ih =>
    cases q₂ with
    | zero => omega
    | succ q₂ => exact ih (x i) (Nat.le_of_succ_le_succ h)

/-- Weakening the query budget of a query tree does not change its ordered query list. -/
@[simp, scoped grind =] theorem queryList_weaken {q₁ q₂ : ℕ} (t : QueryTree ι α β q₁)
    (h : q₁ ≤ q₂) (x : ι → α) : (t.weaken h).queryList x = t.queryList x := by
  induction t generalizing q₂ with
  | ret _ => simp only [weaken, queryList]
  | query i next ih =>
    cases q₂ with
    | zero => omega
    | succ q₂ => exact congrArg (i :: ·) (ih (x i) (Nat.le_of_succ_le_succ h))

private theorem agree_of_forall_mem_queries [DecidableEq ι] {q : ℕ}
    (t : QueryTree ι α β q) {w x : ι → α} (h : ∀ u ∈ t.queries x, w u = x u) :
    t.eval w = t.eval x ∧ t.queries w = t.queries x ∧ t.path w = t.path x := by
  induction t with
  | ret _ => exact ⟨rfl, rfl, rfl⟩
  | query i next ih =>
    simp only [queries_query, Finset.mem_insert, forall_eq_or_imp] at h
    obtain ⟨hi, hrest⟩ := h
    obtain ⟨he, hq, hp⟩ := ih (x i) hrest
    simp only [eval_query, queries_query, path_query, hi, he, hq, hp, and_self]

/-- Oracles that agree on the coordinates queried for `x` produce the same output. -/
theorem eval_eq_of_forall_mem_queries [DecidableEq ι] {q : ℕ}
    (t : QueryTree ι α β q) {w x : ι → α} (h : ∀ u ∈ t.queries x, w u = x u) :
    t.eval w = t.eval x :=
  (agree_of_forall_mem_queries t h).1

/-- Oracles that agree on the coordinates queried for `x` observe the same answer path. -/
theorem path_eq_of_forall_mem_queries [DecidableEq ι] {q : ℕ}
    (t : QueryTree ι α β q) {w x : ι → α} (h : ∀ u ∈ t.queries x, w u = x u) :
    t.path w = t.path x :=
  (agree_of_forall_mem_queries t h).2.2

instance instFinite [Finite ι] [Finite α] [Finite β] :
    ∀ {q : ℕ}, Finite (QueryTree ι α β q)
  | 0 => by
    refine Finite.of_injective (fun t : QueryTree ι α β 0 =>
      match t with | .ret out => out) fun a b h => ?_
    cases a; cases b
    exact congrArg ret h
  | q + 1 => by
    have : Finite (QueryTree ι α β q) := instFinite
    let enc : QueryTree ι α β (q + 1) → β ⊕ (ι × (α → QueryTree ι α β q)) := fun t =>
      match t with
      | .ret out => Sum.inl out
      | .query i next => Sum.inr (i, next)
    refine Finite.of_injective enc fun a b h => ?_
    cases a <;> cases b <;> simp only [enc] at h
    · exact congrArg ret (Sum.inl.inj h)
    · cases h
    · cases h
    · obtain ⟨hi, hn⟩ := Prod.mk.inj (Sum.inr.inj h)
      exact congrArg₂ query hi hn

end QueryTree

end Cslib
