/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Compile
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Untyped.NodeCount

/-!
# Size before type inference

A let contributes a closed definition and a check at the declaration. A use
of the definition contributes a reference and two syntax nodes per parameter.
No later region contains a copy of its code. The bound counts the STLC syntax
given to all region solvers. It excludes the separate type tables.

## Main results

* `plan_size` bounds all source rows, including the abstraction of the root,
  in terms of syntax size and lambda nesting, and counts declarations exactly.
* `plan_nodes_le` bounds the source by the syntax rows of the plan.
* `plan_references` counts at most one read per source node.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open LocallyNameless.Untyped

/-- Number of nonrecursive lets in the expression. -/
@[expose] def Expr.lets : Expr → ℕ
  | .var _ => 0
  | .lam b => b.lets
  | .app f x => f.lets + x.lets
  | .letE d b => d.lets + b.lets + 1

/-- Maximum number of lambda parameters in simultaneous scope. -/
@[expose] def Expr.lambdaDepth : Expr → ℕ
  | .var _ => 0
  | .lam b => b.lambdaDepth + 1
  | .app f x => max f.lambdaDepth x.lambdaDepth
  | .letE d b => max d.lambdaDepth b.lambdaDepth

theorem Region.nodeCount_abstract (r : Region) (n : ℕ) :
    (abstract n r).nodeCount = r.nodeCount + n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [abstract, ih, Term.nodeCount]; omega

theorem Region.nodeCount_call (i n k : ℕ) :
    (call i n k).nodeCount = 2 * n + 1 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [call, Term.nodeCount, ih, Term.nodeCount]; omega

namespace Region

theorem reads_abstract (n : ℕ) (r : Region) : (abstract n r).reads = r.reads := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [abstract, ih, reads]

theorem reads_call (i n k : ℕ) : (call i n k).reads = [i] := by
  induction n generalizing k <;> simp [call, reads, *]

end Region

/-- Total source rows for all declarations and the root before abstracting
any outer parameters of the root. -/
@[expose] def Plan.nodes (p : Plan) : ℕ :=
  (p.defs.map Term.nodeCount).sum + p.root.nodeCount

/-- Number of instance slots, one per explicit use or mandatory check. -/
@[expose] def Plan.references (p : Plan) :=
  (p.defs.map fun r => r.reads.length).sum + p.root.reads.length

variable {p : Plan} {e : Expr} {n : ℕ}

private def Fits (limit : ℕ) (env : List Binding) :=
  ∀ i arity, Binding.decl i arity ∈ env → arity ≤ limit

private theorem compile_size {env : List Binding} {depth next : ℕ}
    (fit : Fits n env) (bound : depth + e.lambdaDepth ≤ n)
    (eq : compile env depth next e = some p) :
    p.defs.length = e.lets ∧ e.nodes ≤ p.nodes ∧
      p.nodes + depth ≤ (3 * n + 6) * e.nodes ∧
      p.references ≤ e.nodes := by
  induction e generalizing p depth next env with
  | var i =>
    obtain ⟨b, get, rfl⟩ := Option.map_eq_some_iff.mp eq
    refine ⟨rfl, ?_⟩
    have mem := List.mem_of_getElem? get
    cases b with
    | param =>
      simp only [Plan.nodes, Plan.references, List.map_nil, List.sum_nil, Binding.read,
        Term.nodeCount, Expr.nodes, Nat.mul_one, Region.reads, List.length_nil]
      omega
    | decl j k =>
      have := fit j k mem
      simp only [Plan.nodes, Plan.references, List.map_nil, List.sum_nil, Binding.read,
        Region.nodeCount_call, Expr.nodes, Nat.mul_one, Region.reads_call, List.length_singleton]
      omega
  | lam b ih =>
    obtain ⟨q, h, rfl⟩ := Option.map_eq_some_iff.mp eq
    have ok : Fits n (.param depth :: env) := by simpa [Fits] using fit
    rw [Expr.lambdaDepth] at bound
    obtain ⟨count, small⟩ := ih ok (by omega) h
    refine ⟨count, ?_⟩
    simp only [Plan.nodes, Plan.references, Region.reads, Term.nodeCount, Expr.nodes,
      Nat.mul_add, Nat.mul_one] at *
    omega
  | app f x fn arg =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨p, hp, q, hq, rfl⟩ := eq
    rw [Expr.lambdaDepth] at bound
    obtain ⟨left, l⟩ := fn fit (depth := depth) (by omega) hp
    obtain ⟨right, r⟩ := arg fit (depth := depth) (by omega) hq
    simp only [Plan.nodes, Plan.references, Region.reads, List.map_append, List.sum_append,
      List.length_append, left, right, Expr.lets, Term.nodeCount, Expr.nodes, Nat.mul_add,
      Nat.mul_one] at *
    exact ⟨trivial, by omega⟩
  | letE d b value body =>
    simp only [compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at eq
    obtain ⟨p, hp, q, hq, rfl⟩ := eq
    rw [Expr.lambdaDepth] at bound
    have ok : Fits n (.decl (next + p.defs.length) depth :: env) := by
      intro i arity mem
      rcases List.mem_cons.mp mem with eq | rest
      · cases eq
        omega
      · exact fit i arity rest
    obtain ⟨first, l⟩ := value fit (depth := depth) (by omega) hp
    obtain ⟨last, r⟩ := body ok (depth := depth) (by omega) hq
    simp only [Plan.nodes, Plan.references, Region.reads, Region.reads_call, Region.reads_abstract,
      List.length_nil, List.map_append, List.sum_append, List.length_append, List.map_cons,
      List.sum_cons, List.length_cons, first, last, Expr.lets, Region.check, Term.nodeCount,
      Region.nodeCount_call, Region.nodeCount_abstract, Expr.nodes, Nat.mul_add, Nat.mul_one] at *
    omega

/-- Jobs in the order used by the scheduler, with the root last. -/
@[expose] def Plan.jobs (p : Plan) (n : ℕ) : List Region :=
  p.defs ++ [Region.abstract n p.root]

theorem Plan.job_nodes (p : Plan) (n : ℕ) :
    ((p.jobs n).map Term.nodeCount).sum = p.nodes + n := by
  simp [jobs, nodes, Region.nodeCount_abstract, Nat.add_assoc]

theorem Plan.job_references (p : Plan) (n : ℕ) :
    ((p.jobs n).map fun r => r.reads.length).sum = p.references := by
  simp [jobs, references, Region.reads_abstract]

theorem plan_size (eq : plan n e = some p) :
    p.defs.length = e.lets ∧
      ((p.jobs n).map Term.nodeCount).sum ≤ (3 * (n + e.lambdaDepth) + 6) * e.nodes := by
  obtain ⟨count, _, size, _⟩ := compile_size (by simp [Fits]) le_rfl eq
  rw [Plan.job_nodes]
  exact ⟨count, size⟩

theorem plan_nodes_le (eq : plan n e = some p) : e.nodes ≤ p.nodes :=
  (compile_size (by simp [Fits]) le_rfl eq).2.1

theorem plan_references (eq : plan n e = some p) :
    ((p.jobs n).map fun r => r.reads.length).sum ≤ e.nodes := by
  rw [Plan.job_references]
  exact (compile_size (by simp [Fits]) le_rfl eq).2.2.2

end Cslib.LambdaCalculus.HindleyMilner
