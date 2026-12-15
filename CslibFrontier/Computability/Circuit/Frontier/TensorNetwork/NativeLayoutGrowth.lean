/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.LayoutGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.VariableBase
public meta import Lean.Elab.Tactic.Basic

/-!
# Register banks over a subsemiring of layout words

A layout calculation can be checked once for any subsemiring of natural-valued functions.
Using `scalars` then gives expressions for the register writer. Using `polynomial` gives
a single growth exponent for every register of the bank.
-/

@[expose] public section

namespace Cslib.WordRAM.LayoutExpression

open Turing.MultiTapeTM (PolyBounded)

variable {α ι : Type*} {A : Subsemiring (α → ℕ)}

/-- Layout words supported by the chosen arithmetic, in a form for tactic matching. -/
abbrev Word (A : Subsemiring (α → ℕ)) (f : α → ℕ) : Prop := f ∈ A

/-- Every register of the bank belongs to the same arithmetic. -/
def Columns (A : Subsemiring (α → ℕ)) (f : α → ι → ℕ) : Prop :=
  ∀ i, Word A (fun x => f x i)

namespace Word

theorem literal (v : ℕ) : Word A (fun _ => v) := by
  simpa only [Pi.natCast_def, Nat.cast_id] using natCast_mem A v

theorem add {f g : α → ℕ} (hf : Word A f) (hg : Word A g) :
    Word A (fun x => f x + g x) := A.add_mem hf hg

theorem mul {f g : α → ℕ} (hf : Word A f) (hg : Word A g) :
    Word A (fun x => f x * g x) := A.mul_mem hf hg

end Word

theorem Dimension.literal (v : ℕ) : Dimension A (fun _ => v) :=
  ⟨Word.literal _, Word.literal _⟩

namespace Columns

theorem constant (f : ι → ℕ) : Columns A (fun _ => f) := fun i => Word.literal (f i)

theorem cons {r : ℕ} {f : α → ℕ} {g : α → Fin r → ℕ} (hf : Word A f) (hg : Columns A g) :
    Columns A (fun x => Matrix.vecCons (f x) (g x)) :=
  Fin.cases hf (fun i => hg i)

theorem snoc {r : ℕ} {f : α → Fin r → ℕ} {g : α → ℕ} (hf : Columns A f) (hg : Word A g) :
    Columns A (fun x => Fin.snoc (f x) (g x)) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hg
  · simpa only [Fin.snoc_castSucc] using hf j

theorem append {a b : ℕ} {f : α → Fin a → ℕ} {g : α → Fin b → ℕ}
    (hf : Columns A f) (hg : Columns A g) : Columns A (fun x => Fin.append (f x) (g x)) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using hf j
  · simpa only [Fin.append_right] using hg j

theorem update [DecidableEq ι] {f : α → ι → ℕ} {g : α → ℕ} (i : ι)
    (hf : Columns A f) (hg : Word A g) :
    Columns A (fun x => Function.update (f x) i (g x)) := by
  intro j
  by_cases same : j = i
  · subst j
    simpa only [Function.update_self] using hg
  · simpa only [Function.update_of_ne same] using hf j

end Columns

/-- A fixed finite bank of polynomially bounded registers admits one uniform exponent. -/
theorem Columns.exists_sup_le_pow [Fintype ι] {s : α → ℕ} {f : α → ι → ℕ}
    (h : Columns (polynomial s) f) :
    ∃ k : ℕ, ∀ x, Finset.univ.sup (f x) ≤ (s x + 2) ^ k := by
  have total : PolyBounded s (fun x => ∑ i, f x i) :=
    PolyBounded.sum Finset.univ (u := fun i x => f x i) fun i _ => h i
  have bound : PolyBounded s (fun x => Finset.univ.sup (f x)) :=
    total.mono fun x => Finset.sup_le fun i hi =>
      Finset.single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) hi
  have shifted : PolyBounded (fun x => s x + 2) (fun x => Finset.univ.sup (f x)) :=
    bound.grow fun x => Nat.le_add_right _ _
  exact shifted.exists_le_pow fun _ => Nat.le_add_left _ _

/-- For a fixed register index, prove representability of the underlying bank. -/
elab "layout_column" : tactic => Lean.Elab.Tactic.withMainContext do
  let goal ← Lean.Elab.Tactic.getMainGoal
  let target ← Lean.instantiateMVars (← goal.getType)
  let env := target.getAppArgs[target.getAppNumArgs - 2]!
  let .lam name ty (.app bank idx) info := target.getAppArgs.back! |
    throwError "expected a scalar function selecting a fixed register"
  if idx.hasLooseBVars then throwError "register index depends on the input"
  let bankType ← Lean.Meta.mkAppM ``Columns #[env, .lam name ty bank info]
  let h ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar bankType
  goal.assign (.app h idx)
  Lean.Elab.Tactic.replaceMainGoal [h.mvarId!]

/-- Discharge arithmetic and finite vector assembly after exposing the concrete bank. -/
syntax "layout_arithmetic" : tactic

macro_rules
  | `(tactic| layout_arithmetic) => `(tactic|
  first
  | with_reducible assumption
  | with_reducible apply Word.literal
  | with_reducible apply Columns.constant
  | with_reducible apply Word.add <;> layout_arithmetic
  | with_reducible apply Word.mul <;> layout_arithmetic
  | with_reducible apply Dimension.literal
  | with_reducible apply Dimension.add <;> layout_arithmetic
  | with_reducible apply Dimension.span <;> layout_arithmetic
  | with_reducible apply Dimension.value <;> with_reducible assumption
  | with_reducible apply Columns.append <;> layout_arithmetic
  | with_reducible apply Columns.snoc <;> layout_arithmetic
  | with_reducible apply Columns.cons <;> layout_arithmetic)

/-- Discharge arithmetic and finite vector assembly after exposing the concrete bank. -/
syntax "layout_forms" : tactic

macro_rules
  | `(tactic| layout_forms) => `(tactic|
  first
  | with_reducible assumption
  | with_reducible apply Scalar.literal
  | with_reducible apply Bank.constant
  | with_reducible apply Scalar.add <;> layout_forms
  | with_reducible apply Scalar.mul <;> layout_forms
  | with_reducible apply Scalar.pow2 <;> layout_forms
  | with_reducible apply Bank.append <;> layout_forms
  | with_reducible apply Bank.snoc <;> layout_forms
  | with_reducible apply Bank.cons <;> layout_forms)

end Cslib.WordRAM.LayoutExpression
