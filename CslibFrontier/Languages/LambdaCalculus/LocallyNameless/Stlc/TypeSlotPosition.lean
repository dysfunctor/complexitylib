/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.Constraints
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Untyped.NodeCount

/-!
# Port numbers for consecutive syntax rows

A source slot carries a relative word offset in the two-port array. One row
is assigned to each term constructor in preorder. The two slots of a lambda
are adjacent. A descriptor prefix shifts all these indices by twice its length.

## Main results

* `position_lt` bounds a slot by the size of the syntax.
* `position_injective` permits specifying any assignment by its numerical values.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc.TypeSlot

open Untyped

variable {V : Type*} {t : Term V}

/-- Port number with `start` rows preceding the subterm. -/
@[expose] def position : {t : Term V} → ℕ → TypeSlot t → ℕ
  | _, k, .result => 2 * k
  | _, k, .binder => 2 * k + 1
  | _, k, .body s => position (k + 1) s
  | _, k, .function s => position (k + 1) s
  | .app f _, k, .argument s => position (k + 1 + f.nodeCount) s

theorem add_position (m k : ℕ) (s : TypeSlot t) :
    position (m + k) s = 2 * m + position k s := by
  induction s generalizing k with
  | result | binder => simp only [position]; omega
  | body _ ih | function _ ih => rw [position, position, Nat.add_assoc, ih]
  | argument _ ih =>
    rw [position, position, Nat.add_assoc, Nat.add_assoc, ih, Nat.add_assoc]

theorem position_lt (k : ℕ) (s : TypeSlot t) :
    position k s < 2 * (k + t.nodeCount) := by
  induction s generalizing k with
  | result => rename_i t; cases t <;> simp [position, Term.nodeCount]
  | binder => simp [position, Term.nodeCount]; omega
  | body s ih | function s ih =>
    have := ih (k + 1)
    rw [position, Term.nodeCount]
    omega
  | @argument f x s ih =>
    have := ih (k + 1 + f.nodeCount)
    rw [position, Term.nodeCount]
    omega

theorem position_ge (k : ℕ) (s : TypeSlot t) :
    2 * k ≤ position k s := by
  rw [← Nat.add_zero k, add_position]
  omega

theorem position_injective (k : ℕ) :
    Function.Injective (position (t := t) k) := by
  intro a b h
  induction t generalizing k with
  | bvar | fvar =>
    cases a
    cases b
    rfl
  | abs body ih =>
    have body_after (s : TypeSlot body) : 2 * k + 1 < position (k + 1) s :=
      lt_of_lt_of_le (by omega) (position_ge _ _)
    cases a <;> cases b <;> simp only [position] at h <;> try rfl
    all_goals first
      | exact congrArg TypeSlot.body (ih _ h)
      | grind only
  | app f x fn arg =>
    have left (s : TypeSlot f) :
        2 * k < position (k + 1) s ∧ position (k + 1) s < 2 * (k + 1 + f.nodeCount) :=
      ⟨lt_of_lt_of_le (by omega) (position_ge _ _), position_lt _ _⟩
    have right (s : TypeSlot x) :
        2 * (k + 1 + f.nodeCount) ≤ position (k + 1 + f.nodeCount) s := position_ge _ _
    cases a <;> cases b <;> simp only [position] at h <;> try rfl
    all_goals first
      | exact congrArg TypeSlot.function (fn _ h)
      | exact congrArg TypeSlot.argument (arg _ h)
      | grind only

end Cslib.LambdaCalculus.LocallyNameless.Stlc.TypeSlot
