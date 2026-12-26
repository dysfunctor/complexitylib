/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Foundations.Data.Fintype.Assignment
import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import CslibFrontier.Logics.Propositional.CNF.Vars

/-!
# Symmetry and disjoint factors of CNF model counts

`CNF.modelCount` counts the satisfying assignments of the variables that occur in a formula.
Two original elementary facts are proved here.

Complementing the polarities selected by a sign vector does not change the count. The sign
vector is `CNF.flipSign`: `s w = true` complements every literal of `w`, and `s w = false`
leaves it. This is the variable-wise form of the global polarity reversal `CNF.flip`.

The model count of a conjunction of formulas on disjoint variable sets is the product of the
counts. Conjunction of CNF formulas is concatenation. The count is taken over exactly the
variables of the concatenation, which are the union of the two variable sets. Variables of the
ambient type that occur in neither formula are not part of `modelCount`. On a declared superset
`S`, `CNF.modelCountOn_eq_mul_modelCount` multiplies the product by
`2 ^ (S.card - (φ ++ ψ).numVars)`, one factor of two for each declared variable outside that union.

## Main definitions

* `Cslib.Logic.PL.CNF.flipSign`: complement the polarities selected by a sign vector.
  `Cslib.Logic.PL.CNF.eval_flipSign` and `Cslib.Logic.PL.CNF.vars_flipSign` are its evaluation
  and variable equations.

## Main results

* `Cslib.Logic.PL.CNF.modelCount_flipSign`: a sign flip preserves the model count.
* `Cslib.Logic.PL.CNF.modelCount_append_disjoint`: the model count of a variable-disjoint
  conjunction is the product of the model counts.
-/

public section

namespace Cslib.Logic.PL.CNF

variable {V : Type*}

/-- Complement the polarity of every literal whose variable `v` has `s v = true`.
`s v = false` leaves the polarity of `v` unchanged. -/
@[expose] def flipSign (s : V → Bool) (φ : CNF V) : CNF V :=
  φ.map fun c => c.map fun l => (l.1, l.2 ^^ s l.1)

/-- A sign flip does not change which variables occur. -/
@[simp] theorem vars_flipSign (s : V → Bool) (φ : CNF V) : (φ.flipSign s).vars = φ.vars := by
  simp only [flipSign, CNF.vars, ← List.map_flatten, List.map_map, Function.comp_def]

/-- Evaluating a sign-flipped formula at `σ` evaluates the original at `σ` xored with `s`. -/
@[simp] theorem eval_flipSign (s : V → Bool) (σ : V → Bool) (φ : CNF V) :
    (φ.flipSign s).eval σ = φ.eval (fun v => σ v ^^ s v) := by
  simp only [flipSign, CNF.eval, Clause.eval, List.all_map, List.any_map, Function.comp_def,
    Literal.eval]
  congr 1
  ext c
  congr 1
  ext l
  obtain ⟨v, b⟩ := l
  cases hs : s v <;> cases b <;> cases hσ : σ v <;> simp [hs, hσ]

variable [DecidableEq V]

/-- A sign flip preserves the number of satisfying assignments of the occurring variables. -/
theorem modelCount_flipSign (s : V → Bool) (φ : CNF V) :
    (φ.flipSign s).modelCount = φ.modelCount := by
  rw [modelCount, modelCount]
  let t (v : φ.vars.toFinset) : (φ.flipSign s).vars.toFinset := ⟨v.val, by simp [vars_flipSign]⟩
  have hflip (τ : (φ.flipSign s).vars.toFinset → Bool) :
      (φ.flipSign s).eval ((φ.flipSign s).extendAssignment τ) =
        φ.eval (φ.extendAssignment fun v => τ (t v) ^^ s v.val) :=
    (eval_flipSign _ _ _).trans <| eval_congr fun v hv => by
      rw [extendAssignment_of_mem _ ((vars_flipSign _ _).symm ▸ hv), extendAssignment_of_mem _ hv]
  exact Finset.card_bij (fun τ _ v => τ (t v) ^^ s v.val)
    (fun τ hτ => by simpa [Finset.mem_filter, hflip] using hτ)
    (fun τ₁ _ τ₂ _ h => funext fun v => (Bool.xor_left_inj (z := s v.val)).mp
      (congrFun h ⟨v.val, by simpa [vars_flipSign] using v.property⟩))
    (fun τ hτ => ⟨fun v => τ ⟨v.val, by simpa [vars_flipSign] using v.property⟩ ^^ s v.val,
      by simpa [Finset.mem_filter, hflip, t] using hτ, funext fun v => by simp [t]⟩)

/-- **Model count multiplies over variable-disjoint conjuncts.**
If `φ` and `ψ` mention disjoint sets of variables, a satisfying assignment of the conjunction
`φ ++ ψ` is a pair of satisfying assignments. The count runs over exactly the variables of
`φ ++ ψ`. -/
theorem modelCount_append_disjoint (φ ψ : CNF V)
    (hdisj : Disjoint φ.vars.toFinset ψ.vars.toFinset) :
    (φ ++ ψ).modelCount = φ.modelCount * ψ.modelCount := by
  simp only [← modelCountOn_vars, vars_append, List.toFinset_append]
  unfold modelCountOn
  simp only [Finset.card_filter]
  refine ForMathlib.Fintype.sum_piFinsetUnion_mul (R := ℕ) (fun _ => Bool) hdisj fun σ τ => ?_
  simp only [eval_append, Bool.and_eq_true, ite_mul, one_mul, zero_mul, ← ite_and]
  refine if_congr (and_congr (iff_of_eq (congrArg (· = true) (eval_congr fun v hv => ?_)))
    (iff_of_eq (congrArg (· = true) (eval_congr fun v hv => ?_)))) rfl rfl
  · simp [hv, Equiv.piFinsetUnion_left]
  · simp [hv, Equiv.piFinsetUnion_right]

end Cslib.Logic.PL.CNF
