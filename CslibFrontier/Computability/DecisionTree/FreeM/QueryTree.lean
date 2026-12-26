/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.QueryTree
public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.QueryCount

/-!
# Bounded-depth adaptive query trees as bounded oracle programs

Every bounded-depth adaptive query tree `Cslib.QueryTree P B α q` corresponds structurally to a
`q`-query-bounded oracle program `OracleComp (fun _ : P => B) α`
(`Cslib.QueryTree.equivOracleComp`). This mirrors the Boolean-tree correspondence in
`DecisionTree.FreeM` and `DecisionTree.FreeM.OracleComp` for arbitrary query alphabets `B` and
type-indexed depth budgets `q`.

## Main definitions

* `Cslib.QueryTree.toOracleComp`, `Cslib.QueryTree.ofOracleComp`: computable structural translations
  between `Cslib.QueryTree P B α q` and `q`-query-bounded `OracleComp (fun _ : P => B) α`.
* `Cslib.QueryTree.equivOracleComp`: structural equivalence
  `QueryTree P B α q ≃ {p : OracleComp (fun _ : P => B) α // p.IsQueryBounded q}`.

## Main results

* `Cslib.QueryTree.toOracleComp_weaken`: weakening the query budget preserves the underlying
  oracle program.
* `Cslib.QueryTree.eval_toOracleComp`: folding `toOracleComp` against an oracle `x` agrees with
  `QueryTree.eval`.
* `Cslib.QueryTree.isQueryBounded_toOracleComp`: translating a depth-`q` tree yields a
  `q`-query-bounded oracle program.
* `Cslib.QueryTree.ofOracleComp_toOracleComp`, `Cslib.QueryTree.toOracleComp_ofOracleComp`:
  mutual inverse laws between `toOracleComp` and `ofOracleComp`.
-/

@[expose] public section

universe u v w

namespace Cslib.QueryTree

open PFunctor OracleComp

/-- Translate a `q`-bounded query tree into an oracle program over `fun _ : P => B`. -/
def toOracleComp {P : Type u} {B : Type v} {α : Type w} :
    {q : ℕ} → QueryTree P B α q → OracleComp (fun _ : P => B) α
  | _, .ret a => PFunctor.FreeM.pure a
  | _, .query i next => PFunctor.FreeM.liftBind i fun b => (next b).toOracleComp

@[simp] theorem toOracleComp_ret {P : Type u} {B : Type v} {α : Type w} {q : ℕ} (a : α) :
    (ret a : QueryTree P B α q).toOracleComp = pure a := rfl

@[simp] theorem toOracleComp_query {P : Type u} {B : Type v} {α : Type w} {q : ℕ} (i : P)
    (next : B → QueryTree P B α q) :
    (query i next).toOracleComp =
      PFunctor.FreeM.bind (OracleComp.query i) fun b => (next b).toOracleComp := rfl

/-- Weakening the query budget of a query tree does not change its underlying oracle program. -/
@[simp] theorem toOracleComp_weaken {P : Type u} {B : Type v} {α : Type w} {q₁ q₂ : ℕ}
    (t : QueryTree P B α q₁) (h : q₁ ≤ q₂) :
    (t.weaken h).toOracleComp = t.toOracleComp := by
  induction t generalizing q₂ with
  | ret _ => simp only [weaken, toOracleComp]
  | query i next ih =>
    cases q₂ with
    | zero => exact absurd h (Nat.not_succ_le_zero _)
    | succ q₂ => exact congrArg (PFunctor.FreeM.liftBind i) (funext fun b => ih b _)

/-- Reconstruct a `q`-bounded query tree from a `q`-query-bounded oracle program. -/
def ofOracleComp {P : Type u} {B α : Type v} :
    {q : ℕ} → (p : OracleComp (fun _ : P => B) α) → p.IsQueryBounded q → QueryTree P B α q
  | _, .pure a, _ => .ret a
  | 0, .liftBind _ _, h =>
    False.elim (Nat.not_succ_le_zero 0 (OracleComp.IsCostBounded.liftBind_iff.mp h).1)
  | _ + 1, .liftBind i cont, h =>
    .query i fun b => ofOracleComp (cont b) ((OracleComp.IsCostBounded.liftBind_iff.mp h).2 b)

@[simp] theorem ofOracleComp_pure {P : Type u} {B α : Type v} {q : ℕ} (a : α)
    (hq : OracleComp.IsQueryBounded (pure a : OracleComp (fun _ : P => B) α) q) :
    ofOracleComp (pure a) hq = .ret a := by
  cases q <;> rfl

@[simp] theorem ofOracleComp_lift_bind {P : Type u} {B α : Type v} {q : ℕ} (i : P)
    (cont : B → OracleComp (fun _ : P => B) α)
    (hq : OracleComp.IsQueryBounded
      (Bind.bind (α := B) (PFunctor.FreeM.lift (P := ⟨P, fun _ => B⟩) i) cont) (q + 1)) :
    ofOracleComp (Bind.bind (α := B) (PFunctor.FreeM.lift (P := ⟨P, fun _ => B⟩) i) cont) hq =
      .query i fun b =>
        ofOracleComp (cont b) ((OracleComp.IsCostBounded.liftBind_iff.mp hq).2 b) :=
  rfl

@[simp] theorem ofOracleComp_query_bind {P : Type u} {B α : Type v} {q : ℕ} (i : P)
    (cont : B → OracleComp (fun _ : P => B) α)
    (hq : OracleComp.IsQueryBounded
      (OracleComp.query (spec := fun _ : P => B) i >>= cont) (q + 1)) :
    ofOracleComp (OracleComp.query (spec := fun _ : P => B) i >>= cont) hq =
      .query i fun b =>
        ofOracleComp (cont b) ((OracleComp.IsCostBounded.liftBind_iff.mp hq).2 b) :=
  rfl

/-- Folding the translated oracle program by answering each query `i` with `x i` agrees with
`QueryTree.eval`. -/
theorem eval_toOracleComp {P : Type u} {B : Type v} {α : Type w} {q : ℕ}
    (t : QueryTree P B α q) (x : P → B) :
    t.toOracleComp.foldFreeM id (fun i k => k (x i)) = t.eval x := by
  induction t with
  | ret a => rfl
  | query i next ih => exact ih (x i)

/-- Every `q`-bounded query tree translates to a `q`-query-bounded oracle program. -/
theorem isQueryBounded_toOracleComp {P : Type u} {B α : Type v} {q : ℕ}
    (t : QueryTree P B α q) : t.toOracleComp.IsQueryBounded q := by
  induction t with
  | ret a => exact .pure a _
  | query i next ih => exact .liftBind i (fun b => (next b).toOracleComp) _ ih

/-- Reconstructing a query tree from `t.toOracleComp` recovers `t`. -/
@[simp] theorem ofOracleComp_toOracleComp {P : Type u} {B α : Type v} {q : ℕ}
    (t : QueryTree P B α q) :
    ofOracleComp t.toOracleComp (isQueryBounded_toOracleComp t) = t := by
  induction t with
  | ret a => exact ofOracleComp_pure a _
  | query i next ih => exact congrArg (query i) (funext ih)

/-- Translating a reconstructed query tree recovers the original bounded oracle program. -/
@[simp] theorem toOracleComp_ofOracleComp {P : Type u} {B α : Type v} {q : ℕ}
    (p : OracleComp (fun _ : P => B) α) (hq : p.IsQueryBounded q) :
    (ofOracleComp p hq).toOracleComp = p := by
  induction p generalizing q with
  | pure a => cases q <;> rfl
  | liftBind i cont ih =>
    cases q with
    | zero =>
      exact False.elim (Nat.not_succ_le_zero 0 (OracleComp.IsCostBounded.liftBind_iff.mp hq).1)
    | succ q => exact congrArg (PFunctor.FreeM.liftBind i) (funext fun b => ih b _)

/-- Structural equivalence between depth-`q` adaptive query trees and `q`-query-bounded oracle
programs over `fun _ : P => B`. -/
def equivOracleComp (P B α : Type) (q : ℕ) :
    QueryTree P B α q ≃ {p : OracleComp (fun _ : P => B) α // p.IsQueryBounded q} :=
  { toFun := fun t => ⟨t.toOracleComp, isQueryBounded_toOracleComp t⟩
    invFun := fun p => ofOracleComp p.val p.property
    left_inv := ofOracleComp_toOracleComp
    right_inv := fun p => Subtype.ext (toOracleComp_ofOracleComp p.val p.property) }

@[simp] theorem equivOracleComp_apply {P B α : Type} {q : ℕ} (t : QueryTree P B α q) :
    equivOracleComp P B α q t = ⟨t.toOracleComp, isQueryBounded_toOracleComp t⟩ := rfl

@[simp] theorem equivOracleComp_symm_apply {P B α : Type} {q : ℕ}
    (p : {p : OracleComp (fun _ : P => B) α // p.IsQueryBounded q}) :
    (equivOracleComp P B α q).symm p = ofOracleComp p.val p.property := rfl

end Cslib.QueryTree

end

/-! ### Boundary witnesses -/

section Witnesses

open Cslib Cslib.QueryTree

-- Boundary 1: `q = 0` leaf has empty query list and round-trips through `equivOracleComp`.
private example :
    let t : QueryTree Unit Bool ℕ 0 := .ret 7
    t.queryList (fun _ => true) = [] ∧
      (equivOracleComp Unit Bool ℕ 0).symm (equivOracleComp Unit Bool ℕ 0 t) = t :=
  ⟨rfl, rfl⟩

-- Boundary 2: repeated query to the same coordinate preserves multiplicity in `queryList`
-- (length 2) while `queries` deduplicates (card 1).
private example :
    let t : QueryTree Unit Bool Bool 2 :=
      .query () fun b => .query () fun c => .ret (b && c)
    t.queryList (fun _ => true) = [(), ()] ∧ (t.queries (fun _ => true)).card = 1 :=
  ⟨rfl, rfl⟩

-- Boundary 3: empty response alphabet `B = Empty` still admits a depth-1 query node.
private example :
    let t : QueryTree Unit Empty ℕ 1 := .query () Empty.elim
    t.toOracleComp = PFunctor.FreeM.liftBind () Empty.elim := by
  dsimp only [toOracleComp]
  congr 1
  funext b
  exact b.elim

end Witnesses
