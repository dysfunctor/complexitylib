/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.LayoutColumns
public meta import Lean.Elab.Tactic.Basic

/-!
# Layout tactics for register banks over a subsemiring of layout words

`Cslib.WordRAM.LayoutExpression.Columns` and its closure lemmas now live in
`CslibFrontier.Computability.WordRAM.LayoutColumns`. This file keeps the three tactics that
close layout goals with them (`layout_column`, `layout_arithmetic` and `layout_forms`) until
their callers are upstreamed.
-/

@[expose] public section

namespace Cslib.WordRAM.LayoutExpression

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
