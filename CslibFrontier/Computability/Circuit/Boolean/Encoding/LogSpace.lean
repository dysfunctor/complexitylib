/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Circuit.Encoding.LogSpace
import CslibFrontier.Tactic.Space

/-!
# Linear-space code combinators and gate-encoding helpers for De Morgan circuits

Specializations of `Cslib.Circuits.Circuit.LinearSpaceCodeOn.formula_gate` to the De Morgan
formula constructors `Formula.const`, `Formula.not`, `Formula.and`, and `Formula.or` (discharging
the fan-in bound with `Cslib.Circuits.Boolean.arity_le_two`), together with space-budget helpers
for encoding unary and binary De Morgan gates in `Cslib.Circuits.Boolean.encGate`.

## Main results

* `Cslib.Circuits.Circuit.LinearSpaceCodeOn.formula_const`: constant De Morgan formula
  `(Formula.const b).toCircuit` preserves `LinearSpaceCodeOn`.
* `Cslib.Circuits.Circuit.LinearSpaceCodeOn.formula_not`: negated De Morgan formula
  `(Formula.not f).toCircuit` preserves `LinearSpaceCodeOn`.
* `Cslib.Circuits.Circuit.LinearSpaceCodeOn.formula_and`: conjunction De Morgan formula
  `(Formula.and f g).toCircuit` preserves `LinearSpaceCodeOn`.
* `Cslib.Circuits.Circuit.LinearSpaceCodeOn.formula_or`: disjunction De Morgan formula
  `(Formula.or f g).toCircuit` preserves `LinearSpaceCodeOn`.
* `Cslib.Circuits.Boolean.unaryGate_inSpace`, `Cslib.Circuits.Boolean.binaryGate_inSpace`:
  computing unary `(op, [a x])` and binary `(op, [a x, b x])` De Morgan gates in `encGate`
  preserves a space budget.
-/

public section

namespace Cslib.Circuits.Circuit.LinearSpaceCodeOn

open Boolean Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {encOp : Op ↪ List Bool} {P : α → Prop} {n : α → ℕ}

/-- Constant De Morgan formula `(Formula.const b).toCircuit` has a linear-space code
specification. -/
theorem formula_const (b : Bool)
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length) :
    LinearSpaceCodeOn P (fun a _ => (Formula.const (n := n a) b).toCircuit) enc encOp :=
  formula_gate (σ := signature) arity_le_two (.const b) (fun _ _ => Fin.elim0) hn fun j => j.elim0

/-- Negation of a De Morgan formula `(Formula.not (f a h)).toCircuit` preserves
`LinearSpaceCodeOn`. -/
theorem formula_not {f : (a : α) → P a → Formula signature (n a)}
    (hf : LinearSpaceCodeOn P (fun a h => (f a h).toCircuit) enc encOp) :
    LinearSpaceCodeOn P (fun a h => (Formula.not (f a h)).toCircuit) enc encOp :=
  formula_gate (σ := signature) arity_le_two .not (fun a h => ![f a h]) hf.input_inSpace
    (Fin.cases hf fun j => j.elim0)

/-- Conjunction of De Morgan formulas `(Formula.and (f a h) (g a h)).toCircuit` preserves
`LinearSpaceCodeOn`. -/
theorem formula_and {f g : (a : α) → P a → Formula signature (n a)}
    (hf : LinearSpaceCodeOn P (fun a h => (f a h).toCircuit) enc encOp)
    (hg : LinearSpaceCodeOn P (fun a h => (g a h).toCircuit) enc encOp) :
    LinearSpaceCodeOn P (fun a h => (Formula.and (f a h) (g a h)).toCircuit) enc encOp :=
  formula_gate (σ := signature) arity_le_two .and (fun a h => ![f a h, g a h]) hf.input_inSpace
    (Fin.cases hf (Fin.cases hg fun j => j.elim0))

/-- Disjunction of De Morgan formulas `(Formula.or (f a h) (g a h)).toCircuit` preserves
`LinearSpaceCodeOn`. -/
theorem formula_or {f g : (a : α) → P a → Formula signature (n a)}
    (hf : LinearSpaceCodeOn P (fun a h => (f a h).toCircuit) enc encOp)
    (hg : LinearSpaceCodeOn P (fun a h => (g a h).toCircuit) enc encOp) :
    LinearSpaceCodeOn P (fun a h => (Formula.or (f a h) (g a h)).toCircuit) enc encOp :=
  formula_gate (σ := signature) arity_le_two .or (fun a h => ![f a h, g a h]) hf.input_inSpace
    (Fin.cases hf (Fin.cases hg fun j => j.elim0))

end Cslib.Circuits.Circuit.LinearSpaceCodeOn

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

/-- Computing a one-argument gate `(op, [a])` in `encGate` preserves a space budget. -/
theorem unaryGate_inSpace (op : Op) {a : α → ℕ}
    (ha : ComputableInSpaceWithOutput a encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => (op, [a x])) encIn encGate Bs := by
  space

/-- Computing a two-argument gate `(op, [a, b])` in `encGate` preserves a space budget. -/
theorem binaryGate_inSpace (op : Op) {a b : α → ℕ}
    (ha : ComputableInSpaceWithOutput a encIn encNat Bs)
    (hb : ComputableInSpaceWithOutput b encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => (op, [a x, b x])) encIn encGate Bs := by
  space

end Cslib.Circuits.Boolean
