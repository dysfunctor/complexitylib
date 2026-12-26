/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.ExpansionSize
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Execution
import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.PlanSize
meta import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.ExpansionSize
meta import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Execution
meta import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.PlanSize

/-!
# Classic let polymorphism

Distinguish generalization at every let from generalization restricted to functions.
Check the interaction between fresh instances, free variables, and the constraints
the definition places on a surrounding lambda binder.
-/

-- Test fixtures stay private.
set_option linter.privateModule false
-- Executable checks use the compiled unifier.
set_option linter.hashCommand false

namespace CslibFrontierTests.HindleyMilner

open Cslib.LambdaCalculus.HindleyMilner Cslib.LambdaCalculus.LocallyNameless.Stlc

private def ident : Expr := .lam (.var 0)
private def self : Expr := .app (.var 0) (.var 0)

private def accepted (e : Expr) := (inferClosed Empty e).isSome

private def returnsIdentityScheme (e : Expr) : Bool :=
  match inferClosed Empty e with
  | some ⟨.arrow (.base (.inr (.inr i))) (.base (.inr (.inr j)))⟩ => i == j
  | _ => false

-- The same two uses of the identity work for an application and a nested let as well.
#guard returnsIdentityScheme (.letE ident self)
#guard returnsIdentityScheme (.letE (.app ident ident) self)
#guard returnsIdentityScheme (.letE (.letE ident self) self)
#guard !accepted (.lam self)
#guard !accepted (.lam (.letE (.var 0) self))

-- Ignored definitions must typecheck. A binder is absent from its own definition.
#guard !accepted (.letE (.lam self) ident)
#guard !accepted (.letE (.var 0) ident)

private def atom (b : Bool) : Mono Bool ℕ := .base (.inl b)

-- Ignore the atom and the quantified 1. Keep each free occurrence in order.
private def mixed : Scheme Bool ℕ :=
  ⟨.arrow (.arrow (free 3) (unknown (.inr 1)))
    (.arrow (free 1) (.arrow (.base (.inl true)) (free 3)))⟩

#guard mixed.freeVars == [3, 1, 3]

-- λy. let k = λx. y in …, with two atoms given in the outer environment.
-- Two uses of k may vary the argument type, while the result stays shared.
private def inputs := [Scheme.mono (atom false), Scheme.mono (atom true)]

private def capture (body : Expr) := infer inputs (.lam (.letE (.lam (.var 1)) body))

private def first : Expr := .app (.var 0) (.var 2)
private def second : Expr := .app (.var 0) (.var 3)

-- (λ_. k A) (k B)
#guard (capture (.app (.lam (.app (.var 1) (.var 3))) second)).isSome
-- (k A) (k B) would require y to have an infinite type.
#guard (capture (.app first second)).isNone

-- λf. let x = f A in x x. Solving f A puts the type of x in the solved environment.
#guard (infer inputs (.lam (.letE (.app (.var 0) (.var 1)) self))).isNone

-- Each child can typecheck by itself, but a shared argument cannot be both atoms.
private def shared := [Scheme.mono (.arrow (atom false) (.arrow (atom true) (atom false))),
  Scheme.mono (.arrow (atom true) (atom true)), Scheme.mono (unknown 0)]

private def f : Expr := .app (.var 0) (.var 2)
private def g : Expr := .app (.var 1) (.var 2)

#guard (infer shared f).isSome
#guard (infer shared g).isSome
#guard (infer shared (.app f g)).isNone

-- Applying a function of type α → α to A solves the repeated unknown in the
-- environment and the result together. The other assumption also shares α.
private def repeated : List (Scheme Bool ℕ) :=
  [Scheme.mono (.arrow (unknown 7) (unknown 7)), Scheme.mono (atom true), Scheme.mono (unknown 7)]

#guard match infer repeated (.app (.var 0) (.var 1)) with
  | some r => match r.refineEnv 7, r.type with
    | .base (.inl true), .base (.inl true) => true
    | _, _ => false
  | none => false

-- A copied definition keeps the reference to the outermost lambda, passing the
-- check binder and an intervening lambda at the use site.
#guard expand 0 (.lam (.letE (.lam (.var 1)) (.lam (.var 1)))) ==
    some (.abs (.app (.abs (.abs (.abs (.bvar 3)))) (.abs (.bvar 1))))

#guard (expand 0 (.letE (.var 0) ident)).isNone

open IdentityTower

#guard returnsIdentityScheme (tower 4)
#guard expandedSize 0 (tower 4) == some 282

private def signature (e : Expr) (n : ℕ := 0) : Bool :=
  match run Empty n e with
  | some (.arrow (.base (.inr i)) (.base (.inr j))) => i == j
  | _ => false

-- The open signature relates the type of the parameter and the result.
#guard signature (.var 0) 1
#guard signature (.letE (.app ident ident) self)
#guard signature (tower 12)
#guard (run Empty 0 (.lam self)).isNone
#guard (run Empty 0 (.lam (.letE (.var 0) self))).isNone
#guard (run Empty 0 (.letE (.lam self) ident)).isNone
#guard (run Empty 0 (.letE (.var 0) ident)).isNone

-- λx. let unused = x (λy. y) in x (λy z. y)
-- Each region separately admits a typing. Sharing x would force α = γ → α.
private def incompatible := Expr.lam
  (.letE (.app (.var 0) ident) (.app (.var 1) (.lam (.lam (.var 1)))))
#guard (run Empty 0 incompatible).isNone
#guard !accepted incompatible
-- λx. let k = λy. x in k (λz. z)
#guard signature (.lam (.letE (.lam (.var 1)) (.app (.var 0) ident)))
-- λx. let k = λy. x in (k k) (k k)
#guard (run Empty 0 (.lam (.letE (.lam (.var 1)) (.app self self)))).isNone

private def schedule (e : Expr) : Option (List ℕ) :=
  (plan 0 e).map fun p => Schedule.times p.defs

#guard schedule (.letE ident (.letE ident self)) == some [1, 1]
#guard schedule (.letE ident (.letE self self)) == some [1, 2]
#guard schedule (.app (tower 3) (tower 2)) == some [1, 2, 3, 1, 2]

-- The declaration solver only sees the code for the current level.
#guard ((plan 0 (tower 12)).map Plan.nodes) == some 110
#guard expandedSize 0 (tower 12) == some 1860042

end CslibFrontierTests.HindleyMilner
