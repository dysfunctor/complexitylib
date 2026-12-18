/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Flow
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Tests

/-!
# Local readings of two flows

A column of an exact-cover instance is interpreted using the incident
stars of its owner. `Encoding` only requires a row to be correct at states
satisfying the demands of all its owners.
-/

namespace Cslib.Logic.PL.CoupledFlow
open Finset
/-- What each owner observes and the local consistency condition at that owner. -/
public structure View (V Ω : Type) where
  /-- Project a state onto the data available at the given vertex. -/
  see : V → Ω → Ω
  /-- Local validity of a state at the vertex. -/
  good : V → Ω → Prop

variable {L : Board} {k q r : ℕ}

open scoped Classical in
/-- One shared switch setting and the two matrices of edge labels. -/
public structure State (L : Board) (k q : ℕ) where
  /-- Switches common to both layers. -/
  s : Setting k
  /-- Binary layer. -/
  x : Flow L (ZMod 2)
  /-- Layer with modulus q. -/
  y : Flow L (ZMod q)

open scoped Classical in
public noncomputable instance [NeZero q] : Fintype (State L k q) :=
  Fintype.ofInjective (fun w : State L k q => (w.s, w.x, w.y))
    (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩; simp)

/-- Keep both the incoming and the outgoing star at a vertex. -/
@[expose] public noncomputable def mask (v : V L) (x : Flow L (ZMod r)) : Flow L (ZMod r) :=
  fun i j => if i = v ∨ j = v then x i j else 0

variable (p : Switch k → V L) (sink : V L)

open scoped Classical in
/-- Observe switches placed at a vertex and both incident stars there. -/
@[expose] public noncomputable def view (q : ℕ) : View (V L) (State L k q) where
  see v w := ⟨w.s.filter (fun i => p i = v), mask v w.x, mask v w.y⟩
  good v w := Valid w.x ∧ Valid w.y ∧ div w.x v = charge p sink 2 (k + 1) w.s v ∧
    div w.y v = charge p sink q k w.s v

variable {I J : Type} [Fintype I]
/-- A one-owner interpretation of every column, valid on locally consistent rows. -/
public structure Encoding (M : View (V L) (State L k q)) (H : I → Finset J) where
  /-- The unique vertex whose observations determine the column. -/
  owner : I → V L
  /-- Column values under an arbitrary pair of flow labelings. -/
  bits : State L k q → I → Bool
  local_eq : ∀ i w w', M.see (owner i) w = M.see (owner i) w' → bits w i = bits w' i
  correct : ∀ l, (incidentAt H l).Nonempty → ∀ w,
    (∀ i ∈ incidentAt H l, M.good (owner i) w) → tally (incidentAt H l) (bits w) = 1

end Cslib.Logic.PL.CoupledFlow
