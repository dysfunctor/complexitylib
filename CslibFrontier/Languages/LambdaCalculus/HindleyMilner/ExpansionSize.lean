/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Untyped.NodeCount
public import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Expansion

/-!
# Size of the STLC term after let expansion

Size counts occurrences in the expanded term, including the independent check at
each declaration. It can be computed before materializing any copy. Shifting bound
indices has no effect on this calculation.

## Main results

* `expandedSize_eq` predicts the exact number of syntax nodes after expansion.
* `expandedSize_le` bounds it in terms of the size of the original term.
* `IdentityTower.sizes` gives the exact source and expanded sizes.
-/

public section

namespace Cslib.LambdaCalculus.HindleyMilner

open LocallyNameless.Stlc

open LocallyNameless.Untyped

namespace Expansion

/-- Predicted size using only the sizes of the enclosing templates. -/
@[expose] def count (ns : List ℕ) : Expr → Option ℕ
  | .var i => ns[i]?
  | .lam b => (count (1 :: ns) b).map (· + 1)
  | .app f x => return (← count ns f) + (← count ns x) + 1
  | .letE d b => do
    let n ← count ns d
    return (← count (n :: ns) b) + 1 + n + 1

private theorem shift_nodes (t : Term Empty) (k : ℕ) :
    (shift k t).nodeCount = t.nodeCount := by
  induction t generalizing k with
  | fvar x => nomatch x
  | bvar => rfl
  | abs _ ih => simp only [shift, Term.nodeCount, ih]
  | app _ _ h g => simp only [shift, Term.nodeCount, h, g]

theorem count_eq (ts : List (Term Empty)) (e : Expr) :
    count (ts.map Term.nodeCount) e = (resolve ts e).map Term.nodeCount := by
  have sizes (ts : List (Term Empty)) :
      (ts.map (shift 0)).map Term.nodeCount = ts.map Term.nodeCount := by
    simp only [List.map_map, Function.comp_def, shift_nodes]
  induction e generalizing ts with
  | var i => simp [count, resolve]
  | lam b ih =>
    have h := ih (.bvar 0 :: ts.map (shift 0))
    simp only [List.map_cons, Term.nodeCount, sizes] at h
    simp only [count, resolve, h, Option.map_map, Function.comp_def, Term.nodeCount]
  | app f x fn arg =>
    simp only [count, resolve, fn, arg]
    cases resolve ts f <;> cases resolve ts x <;> rfl
  | letE d b value body =>
    simp only [count, resolve, value]
    cases resolve ts d with
    | none => rfl
    | some t =>
      have h := body ((t :: ts).map (shift 0))
      rw [sizes, List.map_cons] at h
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, h]
      cases resolve ((t :: ts).map (shift 0)) b <;> rfl

private theorem count_bound {n k : ℕ} {ns : List ℕ} {e : Expr} (hk : 1 ≤ k)
    (lim : ∀ m ∈ ns, m ≤ k) (out : count ns e = some n) : n + 1 ≤ k * 2 ^ e.nodes := by
  induction e generalizing n k ns with
  | var i =>
    have := lim n (List.mem_of_getElem? out)
    simp only [Expr.nodes, pow_one]
    omega
  | lam b ih =>
    obtain ⟨m, eq, rfl⟩ := Option.map_eq_some_iff.mp out
    have h := ih hk (List.forall_mem_cons.mpr ⟨hk, lim⟩) eq
    rw [Expr.nodes, pow_succ, ← Nat.mul_assoc]
    omega
  | app f x fn arg =>
    simp only [count, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at out
    obtain ⟨_, hf, _, hx, rfl⟩ := out
    have h := (fn hk lim hf).trans (Nat.mul_le_mul_left k
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right f.nodes x.nodes)))
    have g := (arg hk lim hx).trans (Nat.mul_le_mul_left k
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left x.nodes f.nodes)))
    rw [Expr.nodes, pow_succ, ← Nat.mul_assoc]
    omega
  | letE d b value body =>
    simp only [count, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at out
    obtain ⟨m, hd, l, hb, rfl⟩ := out
    have h := value hk lim hd
    have big : k ≤ k * 2 ^ d.nodes := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have g := body (hk.trans big) (List.forall_mem_cons.mpr
      ⟨(Nat.le_succ _).trans h, fun x hx => (lim x hx).trans big⟩) hb
    have two : 2 ≤ 2 ^ b.nodes := by
      have pos : 1 ≤ b.nodes := by cases b <;> simp [Expr.nodes]
      exact Nat.pow_le_pow_right (n := 2) (by decide) pos
    have large := Nat.mul_le_mul_left (k * 2 ^ d.nodes) two
    rw [Expr.nodes, pow_succ, pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
    omega

end Expansion

/-- Compute the size without producing the expanded term. -/
@[expose] def expandedSize (n : ℕ) (e : Expr) :=
  Expansion.count (List.replicate n 1) e

theorem expandedSize_eq (n : ℕ) (e : Expr) :
    expandedSize n e = (expand n e).map Term.nodeCount := by
  rw [expandedSize, expand, ← Expansion.count_eq]
  simp [Expansion.inputs, Function.comp_def, Term.nodeCount]

theorem expandedSize_le {n m : ℕ} {e : Expr} (h : expandedSize n e = some m) :
    m < 2 ^ e.nodes := by
  have h' := Expansion.count_bound (ns := List.replicate n 1) (k := 1) (by decide)
    (by simp) h
  simpa only [Nat.one_mul, Nat.lt_iff_add_one_le] using h'

namespace IdentityTower

/-- Repeatedly bind the previous identity and apply it to itself. -/
@[expose] def tower : ℕ → Expr
  | 0 => .lam (.var 0)
  | n + 1 => .letE (tower n) (.app (.var 0) (.var 0))

theorem typing (n : ℕ) {Base X : Type*} (a : Mono Base X) :
    Typing [] (tower n) (.arrow a a) := by
  induction n generalizing X with
  | zero => exact .lam (.var rfl (by simp))
  | succ n ih =>
    let p : Mono Base (X ⊕ ℕ) := unknown (.inr 0)
    exact .letE (s := ⟨.arrow p p⟩) (ih p)
      (.app (.var rfl ⟨fun _ => .arrow a a, rfl⟩) (.var rfl ⟨fun _ => a, rfl⟩))

theorem typing_iff (n : ℕ) {Base X : Type*} {a : Mono Base X} :
    Typing [] (tower n) a ↔ ∃ b, a = .arrow b b := by
  refine ⟨?_, by rintro ⟨b, rfl⟩; exact typing n b⟩
  intro typed
  induction n generalizing X a with
  | zero =>
    rw [tower] at typed
    cases typed with
    | lam body =>
      rename_i a b
      have eq := Scheme.mono_isInstance_iff.mp ((Typing.var_iff_of_get (s := .mono a) rfl).mp body)
      exact ⟨a, by rw [eq]⟩
  | succ n ih =>
    rw [tower] at typed
    cases typed with
    | letE defn body =>
      rename_i s
      obtain ⟨x, hx⟩ := ih defn
      have inst {t} (used : Typing [s] (.var 0) t) : ∃ y, t = .arrow y y := by
        obtain ⟨θ, eq⟩ := (Typing.var_iff_of_get (s := s) rfl).mp used
        rw [hx] at eq
        exact ⟨_, eq.symm⟩
      cases body with
      | app fn arg =>
        obtain ⟨_, eq⟩ := inst fn
        obtain ⟨rfl, rfl⟩ := Ty.arrow.inj eq
        exact inst arg

/-- Source syntax and the size including all mandatory checks after expansion. -/
theorem sizes (n : ℕ) : (tower n).nodes = 4 * n + 2 ∧
    ∃ m, expandedSize 0 (tower n) = some m ∧ 2 * m + 3 = 7 * 3 ^ n := by
  induction n with
  | zero => exact ⟨rfl, 2, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨size, m, hm, eq⟩ := ih
    constructor
    · simp only [tower, Expr.nodes, size]
      omega
    · refine ⟨m + m + 1 + 1 + m + 1, ?_, ?_⟩
      · unfold expandedSize at *
        rw [tower, Expansion.count, hm]
        rfl
      · rw [pow_succ, ← Nat.mul_assoc, ← eq]
        omega

end IdentityTower

end Cslib.LambdaCalculus.HindleyMilner
