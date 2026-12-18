/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Formula
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.NoncommRing

/-!
# Effective Higman's Trick

Higman's trick [Higman1940] turns a matrix whose entries are polynomials computed by formulas into
a matrix with affine-linear entries by adding one row and one column per multiplication gate,
without changing the matrix up to invertible row and column operations. This module formalizes the
algebraic and quantitative content of the effective Higman's trick of Garg, Gurvits, Oliveira, and
Wigderson ([GargGurvitsOliveiraWigderson2020], Appendix A.1, Proposition A.2 in
arXiv:1511.03730v4).

Let `Φ` be an `r × c` matrix of division-free arithmetic formulas over `ℤ` in `m` variables, with
`k = mulCount Φ` multiplication gates in total, every entry of size `leafSize + size ≤ s`, and
integer constants of absolute value at most `M`. There are integer coefficient matrices `A₀, A_i`
whose entries have absolute value at most `s * max M 1` such that for any ring `R` and any point
`x : Fin m → R` (for example the free algebra `FreeAlgebra ℤ (Fin m)` and its generators, or a
noncommutative matrix ring), there are invertible matrices `P` and `Q` over `R` such that
`P (Φ(x) ⊕ I_k) Q` has affine-linear entries `A₀ + ∑ i, A_i x_i`.

The bound `s * max M 1` corrects the published statement, which claims that the coefficients keep
the bit complexity of the input constants: once a formula has no multiplications left it is a sum
of leaves, so for instance `x₀ + x₀` and `1 + 1` produce coefficients `2`. This module proves the
uniform algebraic linearization and coefficient bound; it does not formalize the polynomial-time
algorithmic construction or the co-nc-rank corollary of Proposition A.2.

## Main definitions

* `Cslib.Circuits.Arithmetic.Noncommutative.Higman.maxAbsConst`: the largest absolute value of an
  integer constant in a formula.
* `Cslib.Circuits.Arithmetic.Noncommutative.Higman.evalZ`: evaluation of a formula over `ℤ` in any
  ring `R`, mapping constants via `algebraMap ℤ R`.
* `Cslib.Circuits.Arithmetic.Noncommutative.Higman.mulCount`: the total number of multiplication
  gates in a matrix of formulas.
* `Cslib.Circuits.Arithmetic.Noncommutative.Higman.higmanPad`: the block matrix `A ⊕ I_k`, indexed
  by `Fin (r + k) × Fin (c + k)`.

## Main results

* `Cslib.Circuits.Arithmetic.Noncommutative.Higman.Formula.exists_linear_of_cost_eq_zero`: a
  formula without multiplications evaluates to an affine-linear form whose constant term is
  bounded by `size * maxAbsConst` and whose variable coefficients are bounded by `leafSize`.
* `Cslib.Circuits.Arithmetic.Noncommutative.Higman.Formula.exists_eval_eq_add_mul`: a formula with
  a multiplication gate is `a + b * c` for formulas `a`, `b`, `c` with one multiplication less in
  total and no larger size or constants.
* `Cslib.Circuits.Arithmetic.Noncommutative.Higman.exists_higman_linearization`: the effective
  Higman's trick (algebraic linearization with corrected coefficient bound `s * max M 1`).

## Implementation notes

The proof follows the paper's induction on the number of multiplication gates, with two changes.
First, the extra rows and columns are allocated up front: the induction runs inside the fixed
`(r + k) × (c + k)` matrix `Φ ⊕ I_k`, and each step consumes one unused identity row and column.
Second, since the arithmetic basis has no negation, each entry carries a sign bit, so the entry
`-c` created by a step costs no multiplication gate.

## References

* [A. Garg, L. Gurvits, R. Oliveira, and A. Wigderson, *Operator scaling: theory and
  applications*][GargGurvitsOliveiraWigderson2020], Foundations of Computational Mathematics 20(2),
  2020, pp. 223–290 (preliminary version FOCS 2016; arXiv:1511.03730v4, Appendix A.1,
  Proposition A.2).
* [G. Higman, *The units of group-rings*][Higman1940], Proceedings of the London Mathematical
  Society s2-46(1), 1940, pp. 231–248.
-/

public section

namespace Cslib.Circuits.Arithmetic.Noncommutative.Higman

open Cslib.Circuits Finset Matrix

variable {m : ℕ}

/-! ### Formulas over the integer arithmetic basis -/

/-- The largest absolute value of an integer constant occurring in a formula. -/
@[expose] def maxAbsConst : Formula (arithSignature ℤ) m → ℕ
  | .input _ => 0
  | .gate op args =>
    max (match op with
      | .const c => c.natAbs
      | .add => 0
      | .mul => 0) (Finset.univ.sup fun j => maxAbsConst (args j))

/-- Evaluation of a formula over `ℤ` in a ring `R`, with constants mapped by `algebraMap`. -/
@[expose] def evalZ {R : Type*} [Ring R] (x : Fin m → R) (F : Formula (arithSignature ℤ) m) : R :=
  F.eval (arithInterpretationWith ℤ (algebraMap ℤ R)) x

/-- The total number of multiplication gates in a matrix of formulas. -/
@[expose] def mulCount {r c : ℕ} (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) : ℕ :=
  ∑ i, ∑ j, (Φ i j).cost ArithOp.mulCost

/-- The block matrix `A ⊕ I_k`, indexed by `Fin (r + k)` and `Fin (c + k)`. -/
@[expose] def higmanPad {R : Type*} [Zero R] [One R] {r c : ℕ} (A : Matrix (Fin r) (Fin c) R)
    (k : ℕ) : Matrix (Fin (r + k)) (Fin (c + k)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 1)

universe u

namespace Formula

private theorem one_le_leafSize_add_size (F : Formula (arithSignature ℤ) m) :
    1 ≤ F.leafSize + F.size := by
  cases F with
  | input _ => simp only [Formula.leafSize_input, Formula.size_input, add_zero, le_rfl]
  | gate _ _ =>
    simp only [Formula.size_gate]
    omega

private theorem maxAbsConst_args_le {op : ArithOp ℤ}
    {args : Fin ((arithSignature ℤ).Arity op) → Formula (arithSignature ℤ) m}
    (j : Fin ((arithSignature ℤ).Arity op)) :
    maxAbsConst (args j) ≤ maxAbsConst (.gate op args) :=
  le_max_of_le_right (Finset.le_sup (f := fun j => maxAbsConst (args j)) (mem_univ j))

private theorem maxAbsConst_add_le (F G : Formula (arithSignature ℤ) m) :
    maxAbsConst (.gate (σ := arithSignature ℤ) .add ![F, G]) ≤
      max (maxAbsConst F) (maxAbsConst G) := by
  refine max_le (Nat.zero_le _) (Finset.sup_le fun j _ => ?_)
  fin_cases j
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem evalZ_add {R : Type*} [Ring R] (x : Fin m → R)
    (F G : Formula (arithSignature ℤ) m) :
    evalZ x (.gate (σ := arithSignature ℤ) .add ![F, G]) = evalZ x F + evalZ x G := rfl

private theorem cost_const (c : ℤ)
    (args : Fin ((arithSignature ℤ).Arity (.const c)) → Formula (arithSignature ℤ) m) :
    (Formula.gate (σ := arithSignature ℤ) (.const c) args).cost ArithOp.mulCost = 0 := by
  rw [Formula.cost_gate, Finset.univ_eq_empty, Finset.sum_empty]
  rfl

private theorem cost_add (args : Fin 2 → Formula (arithSignature ℤ) m) :
    (Formula.gate (σ := arithSignature ℤ) .add args).cost ArithOp.mulCost =
      (args 0).cost ArithOp.mulCost + (args 1).cost ArithOp.mulCost := by
  rw [Formula.cost_gate, Fin.sum_univ_two]
  rfl

private theorem cost_mul (args : Fin 2 → Formula (arithSignature ℤ) m) :
    (Formula.gate (σ := arithSignature ℤ) .mul args).cost ArithOp.mulCost =
      (args 0).cost ArithOp.mulCost + (args 1).cost ArithOp.mulCost + 1 := by
  rw [Formula.cost_gate, Fin.sum_univ_two]
  rfl

private theorem size_add (args : Fin 2 → Formula (arithSignature ℤ) m) :
    (Formula.gate (σ := arithSignature ℤ) .add args).size = (args 0).size + (args 1).size + 1 := by
  simp [Fin.sum_univ_two]

private theorem size_mul (args : Fin 2 → Formula (arithSignature ℤ) m) :
    (Formula.gate (σ := arithSignature ℤ) .mul args).size = (args 0).size + (args 1).size + 1 := by
  simp [Fin.sum_univ_two]

private theorem leafSize_add (args : Fin 2 → Formula (arithSignature ℤ) m) :
    (Formula.gate (σ := arithSignature ℤ) .add args).leafSize =
      (args 0).leafSize + (args 1).leafSize := by
  simp [Fin.sum_univ_two]

private theorem leafSize_mul (args : Fin 2 → Formula (arithSignature ℤ) m) :
    (Formula.gate (σ := arithSignature ℤ) .mul args).leafSize =
      (args 0).leafSize + (args 1).leafSize := by
  simp [Fin.sum_univ_two]

private theorem exists_linear_add_step
    (args : Fin ((arithSignature ℤ).Arity .add) → Formula (arithSignature ℤ) m)
    {c₁ c₂ : ℤ} {v₁ v₂ : Fin m → ℤ}
    (h₁ : ∀ {R : Type u} [Ring R] (x : Fin m → R),
      evalZ x (args 0) = algebraMap ℤ R c₁ + ∑ i, algebraMap ℤ R (v₁ i) * x i)
    (h₂ : ∀ {R : Type u} [Ring R] (x : Fin m → R),
      evalZ x (args 1) = algebraMap ℤ R c₂ + ∑ i, algebraMap ℤ R (v₂ i) * x i)
    (hc₁ : |c₁| ≤ ((args 0).size * maxAbsConst (args 0) : ℕ))
    (hc₂ : |c₂| ≤ ((args 1).size * maxAbsConst (args 1) : ℕ))
    (hv₁ : ∀ i, |v₁ i| ≤ ((args 0).leafSize : ℕ))
    (hv₂ : ∀ i, |v₂ i| ≤ ((args 1).leafSize : ℕ)) :
    ∃ c₀ : ℤ, ∃ v : Fin m → ℤ,
      (∀ {R : Type u} [Ring R] (x : Fin m → R),
        evalZ x (.gate (σ := arithSignature ℤ) .add args) =
          algebraMap ℤ R c₀ + ∑ i, algebraMap ℤ R (v i) * x i) ∧
      |c₀| ≤ ((Formula.gate (σ := arithSignature ℤ) .add args).size *
        maxAbsConst (.gate (σ := arithSignature ℤ) .add args) : ℕ) ∧
      ∀ i, |v i| ≤ ((Formula.gate (σ := arithSignature ℤ) .add args).leafSize : ℕ) := by
  refine ⟨c₁ + c₂, v₁ + v₂, ?_, ?_, fun j => ?_⟩
  · intro R _ x
    have he : evalZ x (.gate (σ := arithSignature ℤ) .add args) =
        evalZ x (args 0) + evalZ x (args 1) := rfl
    rw [he, h₁ x, h₂ x]
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    abel
  · set K := maxAbsConst (.gate (σ := arithSignature ℤ) .add args)
    have hM₁ : maxAbsConst (args 0) ≤ K := maxAbsConst_args_le (args := args) 0
    have hM₂ : maxAbsConst (args 1) ≤ K := maxAbsConst_args_le (args := args) 1
    rw [size_add args]
    have hnat : (args 0).size * maxAbsConst (args 0) + (args 1).size * maxAbsConst (args 1) ≤
        ((args 0).size + (args 1).size + 1) * K := by
      calc (args 0).size * maxAbsConst (args 0) + (args 1).size * maxAbsConst (args 1)
          ≤ (args 0).size * K + (args 1).size * K :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hM₁) (Nat.mul_le_mul_left _ hM₂)
        _ ≤ ((args 0).size + (args 1).size + 1) * K := by
            rw [← Nat.add_mul]
            exact Nat.mul_le_mul_right K (Nat.le_succ _)
    have hnatZ : (((args 0).size * maxAbsConst (args 0) : ℕ) : ℤ) +
        (((args 1).size * maxAbsConst (args 1) : ℕ) : ℤ) ≤
        ((((args 0).size + (args 1).size + 1) * K : ℕ) : ℤ) := by
      exact_mod_cast hnat
    exact (abs_add_le c₁ c₂).trans ((add_le_add hc₁ hc₂).trans hnatZ)
  · rw [leafSize_add args, Pi.add_apply, Nat.cast_add]
    exact (abs_add_le (v₁ j) (v₂ j)).trans (add_le_add (hv₁ j) (hv₂ j))

/-- A formula without multiplication gates evaluates uniformly across all rings and points to an
affine-linear form `algebraMap c₀ + ∑ i, algebraMap (v i) * x i` with `|c₀| ≤ size * maxAbsConst`
and `|v i| ≤ leafSize`. -/
theorem exists_linear_of_cost_eq_zero :
    ∀ F : Formula (arithSignature ℤ) m, F.cost ArithOp.mulCost = 0 →
      ∃ c₀ : ℤ, ∃ v : Fin m → ℤ,
        (∀ {R : Type u} [Ring R] (x : Fin m → R),
          evalZ x F = algebraMap ℤ R c₀ + ∑ i, algebraMap ℤ R (v i) * x i) ∧
        |c₀| ≤ (F.size * maxAbsConst F : ℕ) ∧ ∀ i, |v i| ≤ (F.leafSize : ℕ) := by
  intro F
  induction F with
  | input i =>
    intro _
    refine ⟨0, fun j => if j = i then 1 else 0, ?_, by simp, fun j => ?_⟩
    · intro R _ x
      simp only [evalZ, Formula.eval_input, map_zero, zero_add]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    · by_cases hj : j = i
      · simp only [hj, ↓reduceIte, abs_one, Formula.leafSize_input, Nat.cast_one]
        exact le_rfl
      · simp [hj]
  | gate op args ih =>
    intro hcost
    match op, args, ih, hcost with
    | .const c, args, _, _ =>
      refine ⟨c, 0, ?_, ?_, fun j => by simp⟩
      · intro R _ x
        simp [evalZ, Formula.eval_gate]
      · have hle : c.natAbs ≤ maxAbsConst (.gate (σ := arithSignature ℤ) (.const c) args) :=
          le_max_left _ _
        have hsize : (Formula.gate (σ := arithSignature ℤ) (.const c) args).size = 1 := by
          simp
        rw [hsize, one_mul, Int.abs_eq_natAbs]
        exact_mod_cast hle
    | .add, args, ih, hcost =>
      rw [cost_add args] at hcost
      obtain ⟨c₁, v₁, h₁, hc₁, hv₁⟩ := ih 0 (by omega)
      obtain ⟨c₂, v₂, h₂, hc₂, hv₂⟩ := ih 1 (by omega)
      exact exists_linear_add_step.{u} args h₁ h₂ hc₁ hc₂ hv₁ hv₂
    | .mul, args, _, hcost =>
      rw [cost_mul args] at hcost
      omega

private theorem exists_eval_eq_add_mul_add_other
    (args : Fin ((arithSignature ℤ).Arity .add) → Formula (arithSignature ℤ) m)
    {F G a b c : Formula (arithSignature ℤ) m}
    (hcostFG : (Formula.gate (σ := arithSignature ℤ) .add args).cost ArithOp.mulCost =
      F.cost ArithOp.mulCost + G.cost ArithOp.mulCost)
    (hsizeFG : (Formula.gate (σ := arithSignature ℤ) .add args).size = F.size + G.size + 1)
    (hleafFG : (Formula.gate (σ := arithSignature ℤ) .add args).leafSize =
      F.leafSize + G.leafSize)
    (hevalFG : ∀ {R : Type u} [Ring R] (x : Fin m → R),
      evalZ x (.gate (σ := arithSignature ℤ) .add args) = evalZ x F + evalZ x G)
    (hMF : maxAbsConst F ≤ maxAbsConst (.gate (σ := arithSignature ℤ) .add args))
    (hMG : maxAbsConst G ≤ maxAbsConst (.gate (σ := arithSignature ℤ) .add args))
    (hc : a.cost ArithOp.mulCost + b.cost ArithOp.mulCost + c.cost ArithOp.mulCost + 1 =
      F.cost ArithOp.mulCost)
    (hev : ∀ {R : Type u} [Ring R] (x : Fin m → R),
      evalZ x F = evalZ x a + evalZ x b * evalZ x c)
    (ha : a.leafSize + a.size ≤ F.leafSize + F.size)
    (hb : b.leafSize + b.size ≤ F.leafSize + F.size)
    (hcl : c.leafSize + c.size ≤ F.leafSize + F.size)
    (hMa : maxAbsConst a ≤ maxAbsConst F)
    (hMb : maxAbsConst b ≤ maxAbsConst F)
    (hMc : maxAbsConst c ≤ maxAbsConst F) :
    ∃ a' b' c' : Formula (arithSignature ℤ) m,
      a'.cost ArithOp.mulCost + b'.cost ArithOp.mulCost + c'.cost ArithOp.mulCost + 1 =
        (Formula.gate (σ := arithSignature ℤ) .add args).cost ArithOp.mulCost ∧
      (∀ {R : Type u} [Ring R] (x : Fin m → R),
        evalZ x (.gate (σ := arithSignature ℤ) .add args) =
          evalZ x a' + evalZ x b' * evalZ x c') ∧
      a'.leafSize + a'.size ≤
        (Formula.gate (σ := arithSignature ℤ) .add args).leafSize +
          (Formula.gate (σ := arithSignature ℤ) .add args).size ∧
      b'.leafSize + b'.size ≤
        (Formula.gate (σ := arithSignature ℤ) .add args).leafSize +
          (Formula.gate (σ := arithSignature ℤ) .add args).size ∧
      c'.leafSize + c'.size ≤
        (Formula.gate (σ := arithSignature ℤ) .add args).leafSize +
          (Formula.gate (σ := arithSignature ℤ) .add args).size ∧
      maxAbsConst a' ≤ maxAbsConst (.gate (σ := arithSignature ℤ) .add args) ∧
      maxAbsConst b' ≤ maxAbsConst (.gate (σ := arithSignature ℤ) .add args) ∧
      maxAbsConst c' ≤ maxAbsConst (.gate (σ := arithSignature ℤ) .add args) := by
  refine ⟨.gate (σ := arithSignature ℤ) .add ![a, G], b, c, ?_, ?_, ?_, ?_, ?_, ?_,
    hMb.trans hMF, hMc.trans hMF⟩
  · rw [cost_add, hcostFG]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · intro R _ x
    rw [hevalFG x, hev x, evalZ_add]
    abel
  · rw [leafSize_add, size_add, hleafFG, hsizeFG]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  · rw [hleafFG, hsizeFG]
    omega
  · rw [hleafFG, hsizeFG]
    omega
  · exact (maxAbsConst_add_le _ _).trans (max_le (hMa.trans hMF) hMG)

/-- A formula with at least one multiplication gate decomposes uniformly as `a + b * c` for formulas
`a`, `b`, `c` built from its subformulas, with one multiplication gate less in total and no larger
sizes or constants. -/
theorem exists_eval_eq_add_mul :
    ∀ F : Formula (arithSignature ℤ) m, 1 ≤ F.cost ArithOp.mulCost →
      ∃ a b c : Formula (arithSignature ℤ) m,
        a.cost ArithOp.mulCost + b.cost ArithOp.mulCost + c.cost ArithOp.mulCost + 1 =
          F.cost ArithOp.mulCost ∧
        (∀ {R : Type u} [Ring R] (x : Fin m → R),
          evalZ x F = evalZ x a + evalZ x b * evalZ x c) ∧
        a.leafSize + a.size ≤ F.leafSize + F.size ∧ b.leafSize + b.size ≤ F.leafSize + F.size ∧
        c.leafSize + c.size ≤ F.leafSize + F.size ∧
        maxAbsConst a ≤ maxAbsConst F ∧ maxAbsConst b ≤ maxAbsConst F ∧
        maxAbsConst c ≤ maxAbsConst F := by
  intro F
  induction F with
  | input i =>
    intro h
    simp at h
  | gate op args ih =>
    intro hcost
    match op, args, ih, hcost with
    | .const c, args, _, hcost =>
      rw [cost_const c args] at hcost
      omega
    | .mul, args, _, _ =>
      refine ⟨.gate (σ := arithSignature ℤ) (.const 0) Fin.elim0, args 0, args 1, ?_, ?_, ?_, ?_,
        ?_, ?_, maxAbsConst_args_le 0, maxAbsConst_args_le 1⟩
      · rw [cost_mul args, cost_const 0 Fin.elim0, zero_add]
      · intro R _ x
        simp [evalZ, Formula.eval_gate]
      · rw [leafSize_mul args, size_mul args]
        simp only [Formula.leafSize_gate, Formula.size_gate, univ_eq_empty, sum_empty]
        omega
      · rw [leafSize_mul args, size_mul args]
        omega
      · rw [leafSize_mul args, size_mul args]
        omega
      · simp [maxAbsConst]
    | .add, args, ih, hcost =>
      have hM₀ := maxAbsConst_args_le (args := args) 0
      have hM₁ := maxAbsConst_args_le (args := args) 1
      by_cases h0 : 1 ≤ (args 0).cost ArithOp.mulCost
      · obtain ⟨a, b, c, hc, hev, ha, hb, hcl, hMa, hMb, hMc⟩ := ih 0 h0
        exact exists_eval_eq_add_mul_add_other.{u} args (cost_add args) (size_add args)
          (leafSize_add args) (fun _ => rfl) hM₀ hM₁ hc hev ha hb hcl hMa hMb hMc
      · have h1 : 1 ≤ (args 1).cost ArithOp.mulCost := by
          rw [cost_add args] at hcost
          omega
        obtain ⟨a, b, c, hc, hev, ha, hb, hcl, hMa, hMb, hMc⟩ := ih 1 h1
        exact exists_eval_eq_add_mul_add_other.{u} args
          (by rw [cost_add args, Nat.add_comm])
          (by rw [size_add args, Nat.add_comm (args 0).size])
          (by rw [leafSize_add args, Nat.add_comm])
          (fun x => add_comm (evalZ x (args 0)) (evalZ x (args 1)))
          hM₁ hM₀ hc hev ha hb hcl hMa hMb hMc

end Formula

/-! ### Signed formula matrices -/

/-- A signed formula: a sign bit and a formula, with value `±` the value of the formula. -/
private abbrev SForm (m : ℕ) := Bool × Formula (arithSignature ℤ) m

section Signed

variable {R : Type*} [Ring R]

/-- Value of a signed formula. -/
private def sval (x : Fin m → R) (e : SForm m) : R :=
  if e.1 then -evalZ x e.2 else evalZ x e.2

/-- The constant formula `c`. -/
private def constF (c : ℤ) : Formula (arithSignature ℤ) m :=
  .gate (σ := arithSignature ℤ) (.const c) Fin.elim0

private def zeroS : SForm m := (false, constF 0)

private def oneS : SForm m := (false, constF 1)

private theorem sval_constF (x : Fin m → R) (c : ℤ) :
    sval x ((false, constF c) : SForm m) = algebraMap ℤ R c := rfl

private theorem sval_zeroS (x : Fin m → R) : sval x (zeroS : SForm m) = 0 := by
  rw [zeroS, sval_constF, map_zero]

private theorem sval_oneS (x : Fin m → R) : sval x (oneS : SForm m) = 1 := by
  rw [oneS, sval_constF, map_one]

private theorem cost_constF (c : ℤ) : (constF c : Formula (arithSignature ℤ) m).cost
    ArithOp.mulCost = 0 :=
  Formula.cost_const c Fin.elim0

private theorem leafSize_add_size_constF (c : ℤ) :
    (constF c : Formula (arithSignature ℤ) m).leafSize +
      (constF c : Formula (arithSignature ℤ) m).size = 1 := by
  simp only [constF, Formula.size_gate, Formula.leafSize_gate, Finset.univ_eq_empty,
    Finset.sum_empty, zero_add]

private theorem maxAbsConst_constF (c : ℤ) :
    maxAbsConst (constF c : Formula (arithSignature ℤ) m) = c.natAbs := by
  simp [constF, maxAbsConst]

variable {ι κ τ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Total number of multiplication gates in a matrix of signed formulas. -/
private def totalMul [Fintype ι] [Fintype κ] (N : Matrix ι κ (SForm m)) : ℕ :=
  ∑ e, ∑ f, (N e f).2.cost ArithOp.mulCost

/-- Replace one entry of a matrix. -/
private def setEntry (N : Matrix ι κ (SForm m)) (e : ι) (f : κ) (y : SForm m) :
    Matrix ι κ (SForm m) :=
  Matrix.of fun e' f' => if e' = e ∧ f' = f then y else N e' f'

private theorem setEntry_apply (N : Matrix ι κ (SForm m)) (e : ι) (f : κ) (y : SForm m)
    (e' : ι) (f' : κ) :
    setEntry N e f y e' f' = if e' = e ∧ f' = f then y else N e' f' := rfl

/-- One Higman matrix update: replace `(i₀, j₀)` with `(σ, a)`, `(i₀, ww)` with `(σ, b)`, and
`(uu, j₀)` with `(true, c)`. -/
private def higmanStep (N : Matrix ι κ (SForm m)) (i₀ uu : ι) (j₀ ww : κ) (σ : Bool)
    (a b c : Formula (arithSignature ℤ) m) : Matrix ι κ (SForm m) :=
  setEntry (setEntry (setEntry N i₀ j₀ (σ, a)) i₀ ww (σ, b)) uu j₀ (true, c)

private theorem totalMul_setEntry [Fintype ι] [Fintype κ] (N : Matrix ι κ (SForm m)) (e : ι)
    (f : κ) (y : SForm m) :
    totalMul (setEntry N e f y) + (N e f).2.cost ArithOp.mulCost =
      totalMul N + y.2.cost ArithOp.mulCost := by
  unfold totalMul
  rw [← Finset.add_sum_erase _ _ (mem_univ e), ← Finset.add_sum_erase _ _ (mem_univ e)]
  have hrows : ∑ e' ∈ univ.erase e, ∑ f', (setEntry N e f y e' f').2.cost ArithOp.mulCost =
      ∑ e' ∈ univ.erase e, ∑ f', (N e' f').2.cost ArithOp.mulCost :=
    sum_congr rfl fun e' he' => sum_congr rfl fun f' _ => by
      rw [setEntry_apply, ite_eq_right (fun h => (mem_erase.mp he').1 h.1)]
  rw [hrows, ← Finset.add_sum_erase _ _ (mem_univ f), ← Finset.add_sum_erase _ _ (mem_univ f)]
  have hcols : ∑ f' ∈ univ.erase f, (setEntry N e f y e f').2.cost ArithOp.mulCost =
      ∑ f' ∈ univ.erase f, (N e f').2.cost ArithOp.mulCost :=
    sum_congr rfl fun f' hf' => by
      rw [setEntry_apply, ite_eq_right (fun h => (mem_erase.mp hf').1 h.2)]
  rw [hcols, setEntry_apply, ite_eq_left ⟨rfl, rfl⟩]
  omega

/-- Spare row `u t` and spare column `w t` are an identity pair: `1` at `(u t, w t)`, `0`
elsewhere in that row and column. -/
private def Clean (N : Matrix ι κ (SForm m)) (u : τ → ι) (w : τ → κ) (U : Finset τ) : Prop :=
  ∀ t ∈ U, (∀ f, N (u t) f = if f = w t then oneS else zeroS) ∧
    (∀ e, N e (w t) = if e = u t then oneS else zeroS)

/-- Every entry has size at most `s` and constants of absolute value at most `M`. -/
private def Bounded (s M : ℕ) (N : Matrix ι κ (SForm m)) : Prop :=
  ∀ e f, (N e f).2.leafSize + (N e f).2.size ≤ s ∧ maxAbsConst (N e f).2 ≤ M

private theorem cost_clean_row {N : Matrix ι κ (SForm m)} {u : τ → ι} {w : τ → κ} {U : Finset τ}
    (hN : Clean N u w U) {t : τ} (ht : t ∈ U) (f : κ) :
    (N (u t) f).2.cost ArithOp.mulCost = 0 := by
  rw [(hN t ht).1 f]
  split_ifs <;> exact cost_constF _

private theorem cost_clean_col {N : Matrix ι κ (SForm m)} {u : τ → ι} {w : τ → κ} {U : Finset τ}
    (hN : Clean N u w U) {t : τ} (ht : t ∈ U) (e : ι) :
    (N e (w t)).2.cost ArithOp.mulCost = 0 := by
  rw [(hN t ht).2 e]
  split_ifs <;> exact cost_constF _

private theorem totalMul_higmanStep [Fintype ι] [Fintype κ] {N : Matrix ι κ (SForm m)}
    {u : τ → ι} {w : τ → κ} {U : Finset τ} (hC : Clean N u w U) {t : τ} (ht : t ∈ U)
    {i₀ : ι} {j₀ : κ} (hi : i₀ ≠ u t) (hj : j₀ ≠ w t)
    {σ : Bool} {F a b c : Formula (arithSignature ℤ) m} {T : ℕ}
    (hN0 : N i₀ j₀ = (σ, F)) (hT : totalMul N = T + 1)
    (hc : a.cost ArithOp.mulCost + b.cost ArithOp.mulCost + c.cost ArithOp.mulCost + 1 =
      F.cost ArithOp.mulCost) :
    totalMul (higmanStep N i₀ (u t) j₀ (w t) σ a b c) = T := by
  have hz1 : N i₀ (w t) = zeroS := by rw [(hC t ht).2 i₀, ite_eq_right hi]
  have hz2 : N (u t) j₀ = zeroS := by rw [(hC t ht).1 j₀, ite_eq_right hj]
  have e1 := totalMul_setEntry N i₀ j₀ (σ, a)
  have e2 := totalMul_setEntry (setEntry N i₀ j₀ (σ, a)) i₀ (w t) (σ, b)
  have e3 := totalMul_setEntry (setEntry (setEntry N i₀ j₀ (σ, a)) i₀ (w t) (σ, b)) (u t) j₀
    (true, c)
  rw [setEntry_apply, ite_eq_right (fun h => hj h.2.symm), hz1] at e2
  rw [setEntry_apply, ite_eq_right (fun h => hi h.1.symm), setEntry_apply,
    ite_eq_right (fun h => hi h.1.symm), hz2] at e3
  rw [hN0, hT] at e1
  simp only [zeroS, cost_constF] at e2 e3
  dsimp only at e1 e2 e3
  unfold higmanStep
  omega

private theorem clean_higmanStep {N : Matrix ι κ (SForm m)} {u : τ → ι} {w : τ → κ}
    (hu : Function.Injective u) (hw : Function.Injective w)
    {U : Finset τ} [DecidableEq τ] (hC : Clean N u w U) {t : τ}
    {i₀ : ι} {j₀ : κ} (hpos : 1 ≤ (N i₀ j₀).2.cost ArithOp.mulCost)
    (σ : Bool) (a b c : Formula (arithSignature ℤ) m) :
    Clean (higmanStep N i₀ (u t) j₀ (w t) σ a b c) u w (U.erase t) := by
  intro t' ht'
  have ht'U : t' ∈ U := (mem_erase.mp ht').2
  have htt : t' ≠ t := (mem_erase.mp ht').1
  have hut : u t' ≠ u t := fun h => htt (hu h)
  have hwt : w t' ≠ w t := fun h => htt (hw h)
  have hui : u t' ≠ i₀ := fun h => by
    have := cost_clean_row hC ht'U j₀
    rw [h] at this
    omega
  have hwj : w t' ≠ j₀ := fun h => by
    have := cost_clean_col hC ht'U i₀
    rw [h] at this
    omega
  refine ⟨fun f => ?_, fun e => ?_⟩
  · rw [higmanStep, setEntry_apply, ite_eq_right (fun h => hut h.1), setEntry_apply,
      ite_eq_right (fun h => hui h.1), setEntry_apply, ite_eq_right (fun h => hui h.1)]
    exact (hC t' ht'U).1 f
  · rw [higmanStep, setEntry_apply, ite_eq_right (fun h => hwj h.2), setEntry_apply,
      ite_eq_right (fun h => hwt h.2), setEntry_apply, ite_eq_right (fun h => hwj h.2)]
    exact (hC t' ht'U).2 e

private theorem bounded_higmanStep {N : Matrix ι κ (SForm m)} {s M : ℕ}
    (hB : Bounded s M N) {i₀ uu : ι} {j₀ ww : κ}
    {σ : Bool} {F a b c : Formula (arithSignature ℤ) m} (hN0 : N i₀ j₀ = (σ, F))
    (ha : a.leafSize + a.size ≤ F.leafSize + F.size)
    (hb : b.leafSize + b.size ≤ F.leafSize + F.size)
    (hcl : c.leafSize + c.size ≤ F.leafSize + F.size)
    (hMa : maxAbsConst a ≤ maxAbsConst F) (hMb : maxAbsConst b ≤ maxAbsConst F)
    (hMc : maxAbsConst c ≤ maxAbsConst F) :
    Bounded s M (higmanStep N i₀ uu j₀ ww σ a b c) := by
  have hBF := hB i₀ j₀
  rw [hN0] at hBF
  intro e f
  rw [higmanStep, setEntry_apply, setEntry_apply, setEntry_apply]
  split_ifs
  · exact ⟨hcl.trans hBF.1, hMc.trans hBF.2⟩
  · exact ⟨hb.trans hBF.1, hMb.trans hBF.2⟩
  · exact ⟨ha.trans hBF.1, hMa.trans hBF.2⟩
  · exact hB e f

/-- One elementary shear `1 + Matrix.single i j a` with `i ≠ j` is invertible. -/
private theorem isUnit_one_add_single {η : Type*} [Fintype η] [DecidableEq η] {i j : η}
    (hij : i ≠ j) (a : R) : IsUnit (1 + Matrix.single i j a) := by
  have hsq : Matrix.single i j a * Matrix.single i j a = 0 :=
    Matrix.single_mul_single_of_ne (h := Ne.symm hij) ..
  refine ⟨⟨1 + Matrix.single i j a, 1 - Matrix.single i j a, ?_, ?_⟩, rfl⟩
  · rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hsq]
    abel
  · rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hsq]
    abel

private theorem single_mul_of_row_eq [Fintype ι] {X : Matrix ι κ R} {i₀ uu : ι} {ww : κ}
    (β : R) (hXrow : ∀ f, X uu f = if f = ww then 1 else 0) :
    Matrix.single i₀ uu β * X = Matrix.single i₀ ww β := by
  ext e f
  by_cases he : e = i₀
  · subst he
    rw [Matrix.single_mul_apply_same, hXrow f, Matrix.single_apply]
    by_cases hf : f = ww
    · subst hf
      simp
    · simp [hf, Ne.symm hf]
  · rw [Matrix.single_mul_apply_of_ne (h := he), Matrix.single_apply,
      ite_eq_right (fun h => he h.1.symm)]

private theorem mul_single_of_col_eq [Fintype κ] {X : Matrix ι κ R} {uu : ι} {j₀ ww : κ}
    (γ : R) (hXcol : ∀ e, X e ww = if e = uu then 1 else 0) :
    X * Matrix.single ww j₀ γ = Matrix.single uu j₀ γ := by
  ext e f
  by_cases hf : f = j₀
  · subst hf
    rw [Matrix.mul_single_apply_same, hXcol e, Matrix.single_apply]
    by_cases he : e = uu
    · subst he
      simp
    · simp [he, Ne.symm he]
  · rw [Matrix.mul_single_apply_of_ne (hbj := hf), Matrix.single_apply,
      ite_eq_right (fun h => hf h.2.symm)]

/-- The single Higman step: with an identity pair at `(uu, ww)` and `N i₀ j₀ = ±(a + b c)`,
the shears `1 + single i₀ uu β` and `1 + single ww j₀ γ` move `b` and `-c` into the spare
row and column and leave `±a` at `(i₀, j₀)`. -/
private theorem step_identity [Fintype ι] [Fintype κ] (x : Fin m → R) (N : Matrix ι κ (SForm m))
    {i₀ uu : ι} {j₀ ww : κ} (hi : i₀ ≠ uu) (hj : j₀ ≠ ww)
    (hrow : ∀ f, N uu f = if f = ww then oneS else zeroS)
    (hcol : ∀ e, N e ww = if e = uu then oneS else zeroS)
    (σ : Bool) (a b c : Formula (arithSignature ℤ) m)
    (hval : sval x (N i₀ j₀) = sval x (σ, a) + sval x (σ, b) * evalZ x c) :
    (1 + Matrix.single i₀ uu (sval x (σ, b))) * N.map (sval x) *
        (1 + Matrix.single ww j₀ (-evalZ x c)) =
      (higmanStep N i₀ uu j₀ ww σ a b c).map (sval x) := by
  set X := N.map (sval x) with hX
  set β := sval x (σ, b)
  set γ := -evalZ x c
  have hXrow : ∀ f, X uu f = if f = ww then 1 else 0 := fun f => by
    rw [hX, map_apply, hrow f]
    split_ifs
    · exact sval_oneS x
    · exact sval_zeroS x
  have hXcol : ∀ e, X e ww = if e = uu then 1 else 0 := fun e => by
    rw [hX, map_apply, hcol e]
    split_ifs
    · exact sval_oneS x
    · exact sval_zeroS x
  have hexp : (1 + Matrix.single i₀ uu β) * X * (1 + Matrix.single ww j₀ γ) =
      X + Matrix.single i₀ ww β + Matrix.single uu j₀ γ + Matrix.single i₀ j₀ (β * γ) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      single_mul_of_row_eq β hXrow, mul_single_of_col_eq γ hXcol, Matrix.single_mul_single_same]
    abel
  have hNX : ∀ e f, sval x (N e f) = X e f := fun e f => by rw [hX, map_apply]
  rw [hexp]
  ext e f
  simp only [higmanStep, Matrix.add_apply, Matrix.single_apply, map_apply, setEntry_apply]
  by_cases hA : e = uu ∧ f = j₀
  · obtain ⟨rfl, rfl⟩ := hA
    have hx : X e f = 0 := by rw [hXrow, ite_eq_right hj]
    have h1 : ¬ (i₀ = e ∧ ww = f) := fun h => hi h.1
    have h3 : ¬ (i₀ = e ∧ f = f) := fun h => hi h.1
    rw [hx, ite_eq_right h1, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right h3, ite_eq_left ⟨rfl, rfl⟩]
    simp only [sval, γ, ↓reduceIte, zero_add, add_zero]
  · rw [ite_eq_right hA]
    by_cases hB : e = i₀ ∧ f = ww
    · obtain ⟨rfl, rfl⟩ := hB
      have hx : X e f = 0 := by rw [hXcol, ite_eq_right hi]
      have h2 : ¬ (uu = e ∧ j₀ = f) := fun h => hi h.1.symm
      have h3 : ¬ (e = e ∧ j₀ = f) := fun h => hj h.2
      rw [hx, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right h2, ite_eq_right h3, ite_eq_left ⟨rfl, rfl⟩,
        zero_add, add_zero, add_zero]
    · rw [ite_eq_right hB]
      by_cases hC : e = i₀ ∧ f = j₀
      · obtain ⟨rfl, rfl⟩ := hC
        have h1 : ¬ (e = e ∧ ww = f) := fun h => hj h.2.symm
        have h2 : ¬ (uu = e ∧ f = f) := fun h => hi h.1.symm
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩,
          add_zero, add_zero, ← hNX, hval]
        simp only [sval, β, γ]
        split_ifs <;> noncomm_ring
      · rw [ite_eq_right hC]
        have h1 : ¬ (i₀ = e ∧ ww = f) := fun h => hB ⟨h.1.symm, h.2.symm⟩
        have h2 : ¬ (uu = e ∧ j₀ = f) := fun h => hA ⟨h.1.symm, h.2.symm⟩
        have h3 : ¬ (i₀ = e ∧ j₀ = f) := fun h => hC ⟨h.1.symm, h.2.symm⟩
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero, add_zero, add_zero,
          hNX]

end Signed

/-- The Higman induction inside a fixed matrix with spare identity pairs `(u t, w t)`,
`t ∈ U`: constructs the multiplication-free signed matrix `N'` once for all rings and points. -/
private theorem higman_aux {ι κ τ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    (u : τ → ι) (w : τ → κ) (hu : Function.Injective u)
    (hw : Function.Injective w) (s M : ℕ) :
    ∀ (T : ℕ) (N : Matrix ι κ (SForm m)) (U : Finset τ), totalMul N = T → T ≤ U.card →
      Clean N u w U → Bounded s M N →
      ∃ N' : Matrix ι κ (SForm m),
        (∀ {R : Type u} [Ring R] (x : Fin m → R),
          ∃ (P : Matrix ι ι R) (Q : Matrix κ κ R),
            IsUnit P ∧ IsUnit Q ∧ P * N.map (sval x) * Q = N'.map (sval x)) ∧
        (∀ e f, (N' e f).2.cost ArithOp.mulCost = 0) ∧ Bounded s M N' := by
  classical
  intro T
  induction T with
  | zero =>
    intro N U hT _ _ hB
    refine ⟨N, fun x => ⟨1, 1, isUnit_one, isUnit_one, by rw [Matrix.one_mul, Matrix.mul_one]⟩,
      ?_, hB⟩
    intro e f
    have h0 := (Finset.sum_eq_zero_iff.mp hT) e (mem_univ e)
    exact (Finset.sum_eq_zero_iff.mp h0) f (mem_univ f)
  | succ T ih =>
    intro N U hT hcard hC hB
    obtain ⟨i₀, j₀, hpos⟩ : ∃ i₀ j₀, 1 ≤ (N i₀ j₀).2.cost ArithOp.mulCost := by
      by_contra hne
      push Not at hne
      have h0 : totalMul N = 0 :=
        Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun f _ => by
          have := hne e f
          omega
      omega
    obtain ⟨t, ht⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    rcases hN0 : N i₀ j₀ with ⟨σ, F⟩
    have hFpos : 1 ≤ F.cost ArithOp.mulCost := by
      rw [hN0] at hpos
      exact hpos
    obtain ⟨a, b, c, hc, hev, ha, hb, hcl, hMa, hMb, hMc⟩ :=
      Formula.exists_eval_eq_add_mul.{u} F hFpos
    have hi : i₀ ≠ u t := fun h => by
      have := cost_clean_row hC ht j₀
      rw [← h] at this
      omega
    have hj : j₀ ≠ w t := fun h => by
      have := cost_clean_col hC ht i₀
      rw [← h] at this
      omega
    have hT₁ := totalMul_higmanStep hC ht hi hj hN0 hT hc
    have hC₁ := clean_higmanStep hu hw hC (t := t) hpos σ a b c
    have hB₁ := bounded_higmanStep hB (uu := u t) (ww := w t) hN0 ha hb hcl hMa hMb hMc
    have hcard₁ : T ≤ (U.erase t).card := by
      rw [card_erase_of_mem ht]
      omega
    obtain ⟨N', hPQ₁, hfree, hB'⟩ :=
      ih (higmanStep N i₀ (u t) j₀ (w t) σ a b c) (U.erase t) hT₁ hcard₁ hC₁ hB₁
    refine ⟨N', ?_, hfree, hB'⟩
    intro R _ x
    obtain ⟨P₁, Q₁, hP₁, hQ₁, hEq⟩ := hPQ₁ x
    have hval : sval x (N i₀ j₀) = sval x (σ, a) + sval x (σ, b) * evalZ x c := by
      rw [hN0]
      simp only [sval, hev x]
      split_ifs <;> noncomm_ring
    have hstep := step_identity x N hi hj (hC t ht).1 (hC t ht).2 σ a b c hval
    refine ⟨P₁ * (1 + Matrix.single i₀ (u t) (sval x (σ, b))),
      (1 + Matrix.single (w t) j₀ (-evalZ x c)) * Q₁, hP₁.mul (isUnit_one_add_single hi _),
      (isUnit_one_add_single (Ne.symm hj) _).mul hQ₁, ?_⟩
    calc P₁ * (1 + Matrix.single i₀ (u t) (sval x (σ, b))) * N.map (sval x) *
          ((1 + Matrix.single (w t) j₀ (-evalZ x c)) * Q₁)
        = P₁ * ((1 + Matrix.single i₀ (u t) (sval x (σ, b))) * N.map (sval x) *
            (1 + Matrix.single (w t) j₀ (-evalZ x c))) * Q₁ := by simp only [Matrix.mul_assoc]
      _ = P₁ * (higmanStep N i₀ (u t) j₀ (w t) σ a b c).map (sval x) * Q₁ := by rw [hstep]
      _ = N'.map (sval x) := hEq

/-! ### Initial padded signed matrix and effective Higman's trick -/

private def initSignedMatrix {r c : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) :
    Matrix (Fin (r + mulCount Φ)) (Fin (c + mulCount Φ)) (SForm m) :=
  reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (Φ.map fun F => (false, F)) (Matrix.of fun _ _ => zeroS)
      (Matrix.of fun _ _ => zeroS)
      (Matrix.of fun t t' => if t = t' then oneS else zeroS))

private theorem totalMul_initSignedMatrix {r c : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) :
    totalMul (initSignedMatrix Φ) = mulCount Φ := by
  unfold totalMul
  rw [← finSumFinEquiv.sum_comp]
  simp only [Fintype.sum_sum_type]
  have hrow : ∀ e : Fin r ⊕ Fin (mulCount Φ),
      ∑ f, (initSignedMatrix Φ (finSumFinEquiv e) f).2.cost ArithOp.mulCost =
        match e with
        | .inl i => ∑ j, (Φ i j).cost ArithOp.mulCost
        | .inr _ => 0 := by
    intro e
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    rcases e with i | t
    · simp only [initSignedMatrix, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, map_apply, of_apply, zeroS, cost_constF,
        sum_const_zero, add_zero]
    · simp only [initSignedMatrix, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, zeroS, cost_constF, sum_const_zero,
        zero_add]
      refine sum_eq_zero fun t' _ => ?_
      split_ifs <;> exact cost_constF _
  simp only [hrow, sum_const_zero, add_zero]
  rfl

private theorem clean_initSignedMatrix {r c : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) :
    Clean (initSignedMatrix Φ) (Fin.natAdd r) (Fin.natAdd c) univ := by
  intro t _
  refine ⟨fun f => ?_, fun e => ?_⟩
  · obtain ⟨f', rfl⟩ := finSumFinEquiv.surjective f
    simp only [initSignedMatrix, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
      finSumFinEquiv_symm_apply_natAdd]
    rcases f' with j | t'
    · simp only [fromBlocks_apply₂₁, of_apply]
      rw [ite_eq_right]
      intro h
      have h' := congrArg finSumFinEquiv.symm h
      simp only [Equiv.symm_apply_apply, finSumFinEquiv_symm_apply_natAdd] at h'
      exact Sum.inl_ne_inr h'
    · simp only [fromBlocks_apply₂₂, of_apply]
      have hiff : finSumFinEquiv (Sum.inr t' : Fin c ⊕ Fin (mulCount Φ)) = Fin.natAdd c t ↔
          t = t' := by
        rw [finSumFinEquiv_apply_right, Fin.natAdd_inj, eq_comm]
      by_cases htt : t = t'
      · rw [ite_eq_left htt, ite_eq_left (hiff.mpr htt)]
      · rw [ite_eq_right htt, ite_eq_right (fun h => htt (hiff.mp h))]
  · obtain ⟨e', rfl⟩ := finSumFinEquiv.surjective e
    simp only [initSignedMatrix, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
      finSumFinEquiv_symm_apply_natAdd]
    rcases e' with i | t'
    · simp only [fromBlocks_apply₁₂, of_apply]
      rw [ite_eq_right]
      intro h
      have h' := congrArg finSumFinEquiv.symm h
      simp only [Equiv.symm_apply_apply, finSumFinEquiv_symm_apply_natAdd] at h'
      exact Sum.inl_ne_inr h'
    · simp only [fromBlocks_apply₂₂, of_apply]
      have hiff : finSumFinEquiv (Sum.inr t' : Fin r ⊕ Fin (mulCount Φ)) = Fin.natAdd r t ↔
          t' = t := by
        rw [finSumFinEquiv_apply_right, Fin.natAdd_inj]
      by_cases htt : t' = t
      · rw [ite_eq_left htt, ite_eq_left (hiff.mpr htt)]
      · rw [ite_eq_right htt, ite_eq_right (fun h => htt (hiff.mp h))]

private theorem bounded_initSignedMatrix {r c : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) {s M : ℕ}
    (hs1 : 1 ≤ s) (hs : ∀ i j, (Φ i j).leafSize + (Φ i j).size ≤ s)
    (hM : ∀ i j, maxAbsConst (Φ i j) ≤ M) :
    Bounded s (max M 1) (initSignedMatrix Φ) := by
  intro e f
  obtain ⟨e', rfl⟩ := finSumFinEquiv.surjective e
  obtain ⟨f', rfl⟩ := finSumFinEquiv.surjective f
  simp only [initSignedMatrix, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  have hz : (zeroS : SForm m).2.leafSize + (zeroS : SForm m).2.size ≤ s ∧
      maxAbsConst (zeroS : SForm m).2 ≤ max M 1 := by
    refine ⟨?_, ?_⟩
    · simp only [zeroS, leafSize_add_size_constF]
      exact hs1
    · simp only [zeroS, maxAbsConst_constF]
      simp
  have ho : (oneS : SForm m).2.leafSize + (oneS : SForm m).2.size ≤ s ∧
      maxAbsConst (oneS : SForm m).2 ≤ max M 1 := by
    refine ⟨?_, ?_⟩
    · simp only [oneS, leafSize_add_size_constF]
      exact hs1
    · simp only [oneS, maxAbsConst_constF]
      simp
  rcases e' with i | t <;> rcases f' with j | t'
  · simp only [fromBlocks_apply₁₁, map_apply]
    exact ⟨hs i j, (hM i j).trans (le_max_left _ _)⟩
  · simp only [fromBlocks_apply₁₂, of_apply]
    exact hz
  · simp only [fromBlocks_apply₂₁, of_apply]
    exact hz
  · simp only [fromBlocks_apply₂₂, of_apply]
    split_ifs
    · exact ho
    · exact hz

private theorem map_sval_initSignedMatrix {R : Type*} [Ring R] {r c : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) (x : Fin m → R) :
    (initSignedMatrix Φ).map (sval x) = higmanPad (Φ.map (evalZ x)) (mulCount Φ) := by
  ext e f
  obtain ⟨e', rfl⟩ := finSumFinEquiv.surjective e
  obtain ⟨f', rfl⟩ := finSumFinEquiv.surjective f
  simp only [initSignedMatrix, higmanPad, map_apply, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply]
  rcases e' with i | t <;> rcases f' with j | t'
  · rfl
  · simp only [fromBlocks_apply₁₂, of_apply, Matrix.zero_apply]
    exact sval_zeroS x
  · simp only [fromBlocks_apply₂₁, of_apply, Matrix.zero_apply]
    exact sval_zeroS x
  · simp only [fromBlocks_apply₂₂, of_apply, Matrix.one_apply]
    split_ifs
    · exact sval_oneS x
    · exact sval_zeroS x

private theorem exists_linear_sform_of_cost_eq_zero {s M : ℕ} (sf : SForm m)
    (hfree : sf.2.cost ArithOp.mulCost = 0)
    (hB : sf.2.leafSize + sf.2.size ≤ s ∧ maxAbsConst sf.2 ≤ max M 1) :
    ∃ c₀ : ℤ, ∃ v : Fin m → ℤ,
      (∀ {R : Type u} [Ring R] (x : Fin m → R),
        sval x sf = algebraMap ℤ R c₀ + ∑ i, algebraMap ℤ R (v i) * x i) ∧
      |c₀| ≤ (s * max M 1 : ℕ) ∧ ∀ i, |v i| ≤ (s * max M 1 : ℕ) := by
  obtain ⟨c₀, v, hev, hc₀, hv⟩ := Formula.exists_linear_of_cost_eq_zero.{u} sf.2 hfree
  have hsz : sf.2.size ≤ s := by omega
  have hlf : sf.2.leafSize ≤ s := by omega
  have hbound : sf.2.size * maxAbsConst sf.2 ≤ s * max M 1 := Nat.mul_le_mul hsz hB.2
  have hleaf : sf.2.leafSize ≤ s * max M 1 :=
    hlf.trans (Nat.le_mul_of_pos_right s (lt_of_lt_of_le zero_lt_one (le_max_right M 1)))
  by_cases hσ : sf.1
  · refine ⟨-c₀, -v, ?_, ?_, fun i => ?_⟩
    · intro R _ x
      simp only [sval, hσ, ↓reduceIte, hev x, Pi.neg_apply, map_neg, neg_mul,
        Finset.sum_neg_distrib, neg_add]
    · rw [abs_neg]
      exact hc₀.trans (by exact_mod_cast hbound)
    · rw [Pi.neg_apply, abs_neg]
      exact (hv i).trans (by exact_mod_cast hleaf)
  · refine ⟨c₀, v, ?_, hc₀.trans (by exact_mod_cast hbound),
      fun i => (hv i).trans (by exact_mod_cast hleaf)⟩
    intro R _ x
    simp only [sval, hσ, Bool.false_eq_true, ↓reduceIte, hev x]

/-- **Effective Higman's trick** ([GargGurvitsOliveiraWigderson2020], Appendix A.1, Proposition A.2
in arXiv:1511.03730v4, with the corrected coefficient bound). Let `Φ` be an `r × c` matrix of
division-free formulas over `ℤ` in `m` variables, with `k = mulCount Φ` multiplication gates in
total, entries of size `leafSize + size ≤ s`, and integer constants bounded by `M`. There exist
integer matrices `A₀`, `A_i` with entries of absolute value at most `s * max M 1` such that for
every ring `R` and point `x : Fin m → R`, there are invertible `P`, `Q` over `R` with
`P (Φ(x) ⊕ I_k) Q = A₀ + ∑ i, A_i x_i` entrywise. -/
theorem exists_higman_linearization {r c : ℕ}
    (Φ : Matrix (Fin r) (Fin c) (Formula (arithSignature ℤ) m)) {s M : ℕ}
    (hs : ∀ i j, (Φ i j).leafSize + (Φ i j).size ≤ s)
    (hM : ∀ i j, maxAbsConst (Φ i j) ≤ M) :
    ∃ (A₀ : Matrix (Fin (r + mulCount Φ)) (Fin (c + mulCount Φ)) ℤ)
      (A : Fin m → Matrix (Fin (r + mulCount Φ)) (Fin (c + mulCount Φ)) ℤ),
      (∀ e f, |A₀ e f| ≤ (s * max M 1 : ℕ)) ∧ (∀ i e f, |A i e f| ≤ (s * max M 1 : ℕ)) ∧
      ∀ {R : Type u} [Ring R] (x : Fin m → R),
        ∃ (P : Matrix (Fin (r + mulCount Φ)) (Fin (r + mulCount Φ)) R)
          (Q : Matrix (Fin (c + mulCount Φ)) (Fin (c + mulCount Φ)) R),
          IsUnit P ∧ IsUnit Q ∧
          ∀ e f, (P * higmanPad (Φ.map (evalZ x)) (mulCount Φ) * Q) e f =
            algebraMap ℤ R (A₀ e f) + ∑ i, algebraMap ℤ R (A i e f) * x i := by
  classical
  by_cases hrc : r = 0 ∨ c = 0
  · have hzero : mulCount Φ = 0 := by
      rcases hrc with rfl | rfl <;> simp [mulCount]
    have hcontra : Fin (r + mulCount Φ) → Fin (c + mulCount Φ) → False := fun e f => by
      rcases hrc with rfl | rfl
      · exact absurd e.isLt (by omega)
      · exact absurd f.isLt (by omega)
    refine ⟨0, 0, fun e f => (hcontra e f).elim, fun _ e f => (hcontra e f).elim,
      fun _ => ⟨1, 1, isUnit_one, isUnit_one, fun e f => (hcontra e f).elim⟩⟩
  · have hr : 0 < r := Nat.pos_of_ne_zero (fun h => hrc (Or.inl h))
    have hc : 0 < c := Nat.pos_of_ne_zero (fun h => hrc (Or.inr h))
    have hs1 : 1 ≤ s :=
      (Formula.one_le_leafSize_add_size (Φ ⟨0, hr⟩ ⟨0, hc⟩)).trans (hs ⟨0, hr⟩ ⟨0, hc⟩)
    obtain ⟨N', hPQ, hfree, hB'⟩ :=
      higman_aux.{u} (Fin.natAdd r) (Fin.natAdd c)
        (fun _ _ h => (Fin.natAdd_inj r).mp h) (fun _ _ h => (Fin.natAdd_inj c).mp h)
        s (max M 1) (mulCount Φ) (initSignedMatrix Φ) univ
        (totalMul_initSignedMatrix Φ) (by simp)
        (clean_initSignedMatrix Φ) (bounded_initSignedMatrix Φ hs1 hs hM)
    have hlin : ∀ e f, ∃ c₀ : ℤ, ∃ v : Fin m → ℤ,
        (∀ {R : Type u} [Ring R] (x : Fin m → R),
          sval x (N' e f) = algebraMap ℤ R c₀ + ∑ i, algebraMap ℤ R (v i) * x i) ∧
        |c₀| ≤ (s * max M 1 : ℕ) ∧ ∀ i, |v i| ≤ (s * max M 1 : ℕ) :=
      fun e f => exists_linear_sform_of_cost_eq_zero.{u} (N' e f) (hfree e f) (hB' e f)
    choose A₀ A hA hA₀b hAb using hlin
    refine ⟨Matrix.of A₀, fun i => Matrix.of fun e f => A e f i, hA₀b,
      fun i e f => hAb e f i, fun x => ?_⟩
    obtain ⟨P, Q, hP, hQ, hEq⟩ := hPQ x
    refine ⟨P, Q, hP, hQ, fun e f => ?_⟩
    rw [← map_sval_initSignedMatrix Φ x, hEq, map_apply, hA e f x]
    rfl

end Cslib.Circuits.Arithmetic.Noncommutative.Higman
