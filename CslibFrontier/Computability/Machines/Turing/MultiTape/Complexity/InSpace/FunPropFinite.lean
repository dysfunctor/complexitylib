/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Finite values and conditions within a fixed workspace budget

These `fun_prop` rules extend those of `InSpace.FunProp` to values of finite types. A function of
a value of a finite type (`budget_finite`) costs no workspace beyond the value. Conditions may be
decidable propositions (`budget_iteProp`), their negations (`budget_decideNot`), equalities of
values with a common encoding (`budget_decideEq`) or Boolean connectives.

The rules reach `fun_prop` only where this module is imported, directly or through
`CslibFrontier.Tactic.Space`. A direct `fun_prop` client that needs them imports this module.

The intermediate encoding of `budget_finite` and `budget_decideEq` is not determined by the goal.
When no premise determines it, as for a finite function of a component of a finite value,
`budget_finite_encFinite` and `budget_decideEq_encFinite` pass through the canonical encoding
`encFinite`. Such a value used as a component of the argument of another finite function, as in
`g ((r x).opp, b x)`, still needs its encoding stated, for example
`have := budget_finite (encC := encFinEnum Guard) Ref.guardOf hr`.

`budget_decideEq_encFinite`, conjunctions and disjunctions (`budget_decideAnd`, `budget_decideOr`)
and comparisons `≤` of numbers (`budget_natLe`) are not registered: each would be tried, and fail,
on every decidable condition, which doubles the search on small certificates. The `space` tactic
adds them when a first search without them fails; a direct `fun_prop` client can use
`attribute [local fun_prop]`.

## Main results

* `budget_iteProp`, `budget_decideNot`, `budget_decideEq`: decidable conditions within the budget.
* `budget_finite_encFinite`: a function of a finite value, through its canonical encoding.
* `budget_decideEq_encFinite`, `budget_decideAnd`, `budget_decideOr`, `budget_natLe`: further
  conditions, which `space` tries after the registered rules.
* `budget_boolNot`, `budget_boolAnd`, `budget_boolOr`, `budget_optionIsNone`: Boolean connectives
  and option emptiness within the budget.
* `budget_natMax`: the maximum of two binary naturals within the budget.
* `budget_bitsAppend`, `budget_listAppend`: concatenating bit words and framed lists within the
  budget.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpaceWithOutput

attribute [fun_prop] budget_finite budget_finMod

variable {α β γ : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
  {Bs : α → ℕ}

/-- A conditional on a decidable proposition, within the budget. -/
@[fun_prop]
theorem budget_iteProp {p : α → Prop} [DecidablePred p] {f g : α → β}
    (hc : ComputableInSpaceWithOutput (fun x => decide (p x)) encIn encBool Bs)
    (hf : ComputableInSpaceWithOutput f encIn encB Bs)
      (hg : ComputableInSpaceWithOutput g encIn encB Bs) :
    ComputableInSpaceWithOutput (fun x => if p x then f x else g x) encIn encB Bs :=
  (budget_ite hc hf hg).of_enc_eq fun x => by simp only [decide_eq_true_eq]

/-- The negation of a decidable proposition, within the budget. This covers `≠` conditions. -/
@[fun_prop]
theorem budget_decideNot {p : α → Prop} [DecidablePred p]
    (hp : ComputableInSpaceWithOutput (fun x => decide (p x)) encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun x => decide ¬p x) encIn encBool Bs :=
  (budget_finite (encC := encBool) (fun b : Bool => !b) hp).of_enc_eq fun x => by
    simp only [decide_not]

/-- Equality of two values with a common encoding, within the budget: the encoded words are
compared, in space linear in them. The type need not be finite. -/
@[fun_prop]
theorem budget_decideEq [DecidableEq β] {f g : α → β}
    (hf : ComputableInSpaceWithOutput f encIn encB Bs)
      (hg : ComputableInSpaceWithOutput g encIn encB Bs) :
    ComputableInSpaceWithOutput (fun x => decide (f x = g x)) encIn encBool Bs :=
  budget_comp_linear (of_inO (ComputableInOWithOutput.eq encB)) (budget_prod hf hg)

/-- The negation of a Boolean, within the budget. -/
@[fun_prop]
theorem budget_boolNot {a : α → Bool} (ha : ComputableInSpaceWithOutput a encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun x => !a x) encIn encBool Bs :=
  budget_finite (fun b : Bool => !b) ha

/-- The conjunction of two Booleans, within the budget. -/
@[fun_prop]
theorem budget_boolAnd {a b : α → Bool} (ha : ComputableInSpaceWithOutput a encIn encBool Bs)
    (hb : ComputableInSpaceWithOutput b encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun x => a x && b x) encIn encBool Bs :=
  budget_finite (fun p : Bool × Bool => p.1 && p.2) (budget_prod ha hb)

/-- The disjunction of two Booleans, within the budget. -/
@[fun_prop]
theorem budget_boolOr {a b : α → Bool} (ha : ComputableInSpaceWithOutput a encIn encBool Bs)
    (hb : ComputableInSpaceWithOutput b encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun x => a x || b x) encIn encBool Bs :=
  budget_finite (fun p : Bool × Bool => p.1 || p.2) (budget_prod ha hb)

/-- Whether an option is `none`, within the budget. -/
@[fun_prop]
theorem budget_optionIsNone {o : α → Option β}
    (ho : ComputableInSpaceWithOutput o encIn (encSilentOption encB) Bs) :
    ComputableInSpaceWithOutput (fun x => (o x).isNone) encIn encBool Bs :=
  (budget_boolNot (budget_optionIsSome ho)).of_enc_eq fun x => by cases o x <;> rfl

/-- The maximum of two binary naturals, within the budget. -/
@[fun_prop]
theorem budget_natMax {a b : α → ℕ} (ha : ComputableInSpaceWithOutput a encIn encNat Bs)
    (hb : ComputableInSpaceWithOutput b encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => max (a x) (b x)) encIn encNat Bs :=
  (budget_ite (budget_natLt ha hb) hb ha).of_enc_eq fun x => congrArg encNat <| by
    simp only [decide_eq_true_eq]
    split_ifs <;> omega

/-- Concatenating two bit words within the budget. -/
@[fun_prop high]
theorem budget_bitsAppend {f g : α → List Bool}
    (hf : ComputableInSpaceWithOutput f encIn encBits Bs)
      (hg : ComputableInSpaceWithOutput g encIn encBits Bs) :
    ComputableInSpaceWithOutput (fun x => f x ++ g x) encIn encBits Bs :=
  (hf.append hg (encD := encBits) fun _ => rfl).weaken (.add (.refl _) (.refl _))

/-- Concatenating two framed lists within the budget. -/
@[fun_prop]
theorem budget_listAppend {f g : α → List β}
    (hf : ComputableInSpaceWithOutput f encIn (encList encB) Bs)
    (hg : ComputableInSpaceWithOutput g encIn (encList encB) Bs) :
    ComputableInSpaceWithOutput (fun x => f x ++ g x) encIn (encList encB) Bs :=
  (hf.append hg (encD := encList encB) fun _ => encList_append ..).weaken (.add (.refl _) (.refl _))

/-- A function of a value of a finite type, through the canonical encoding of the value. -/
@[fun_prop]
theorem budget_finite_encFinite {f : α → β} [Finite β] (g : β → γ)
    (hf : ComputableInSpaceWithOutput f encIn (encFinite β) Bs) :
    ComputableInSpaceWithOutput (fun x => g (f x)) encIn encC Bs :=
  budget_finite g hf

/-- Equality of two values of a finite type, through the canonical encoding of the type. Not
registered with `fun_prop`; `space` tries it after the registered rules. -/
theorem budget_decideEq_encFinite [Finite β] [DecidableEq β] {f g : α → β}
    (hf : ComputableInSpaceWithOutput f encIn (encFinite β) Bs)
    (hg : ComputableInSpaceWithOutput g encIn (encFinite β) Bs) :
    ComputableInSpaceWithOutput (fun x => decide (f x = g x)) encIn encBool Bs :=
  budget_decideEq hf hg

/-- The conjunction of two decidable propositions, within the budget. Not registered with
`fun_prop`; `space` tries it after the registered rules. -/
theorem budget_decideAnd {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : ComputableInSpaceWithOutput (fun x => decide (p x)) encIn encBool Bs)
    (hq : ComputableInSpaceWithOutput (fun x => decide (q x)) encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun x => decide (p x ∧ q x)) encIn encBool Bs :=
  (budget_boolAnd hp hq).of_enc_eq fun x => by simp only [Bool.decide_and]

/-- The disjunction of two decidable propositions, within the budget. Not registered with
`fun_prop`; `space` tries it after the registered rules. -/
theorem budget_decideOr {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : ComputableInSpaceWithOutput (fun x => decide (p x)) encIn encBool Bs)
    (hq : ComputableInSpaceWithOutput (fun x => decide (q x)) encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun x => decide (p x ∨ q x)) encIn encBool Bs :=
  (budget_boolOr hp hq).of_enc_eq fun x => by simp only [Bool.decide_or]

/-- The comparison `≤` of numbers, within the budget. Not registered with `fun_prop`; `space`
tries it after the registered rules. -/
theorem budget_natLe {a b : α → ℕ} (ha : ComputableInSpaceWithOutput a encIn encNat Bs)
    (hb : ComputableInSpaceWithOutput b encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => decide (a x ≤ b x)) encIn encBool Bs :=
  (budget_boolNot (budget_natLt hb ha)).of_enc_eq fun x => by
    simp only [← Nat.not_lt, decide_not]

end Turing.MultiTapeTM.ComputableInSpaceWithOutput
