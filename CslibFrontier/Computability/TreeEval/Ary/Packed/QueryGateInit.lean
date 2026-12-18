/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Ary.Packed.QueryGateSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Tactic.Space

/-!
# Charged initialization of the same-input interpolation loop

The alphabet size and coordinate count determine the assignment limit. This initialization
computes that power in native space, charging its possible binary output length in addition to
the supplied context, interpolation point and parameters. The limit is not a free input oracle.

## Main definitions

* `Cslib.TreeEval.Ary.Packed.QueryGate.Input`,
  `Cslib.TreeEval.Ary.Packed.QueryGate.encInput`: uninitialized interpolation inputs and their
  binary encoding.
* `Cslib.TreeEval.Ary.Packed.QueryGate.prepare`,
  `Cslib.TreeEval.Ary.Packed.QueryGate.initializationSpace`: grid-limit preparation and its native
  space budget.

## Main results

* `Cslib.TreeEval.Ary.Packed.QueryGate.prepare_inSpace`,
  `Cslib.TreeEval.Ary.Packed.QueryGate.initial_prepare_inSpace`: native space certificates for
  computing the grid limit and initializing fresh loop counters.
-/

public section

namespace Cslib.TreeEval.Ary.Packed.QueryGate

open Turing MultiTapeTM ComputableInSpaceWithOutput Reader

/-- Supplier context, grid dimensions, and interpolation point, before computing the loop limit. -/
@[ext]
structure Input (γ : Type) where
  /-- Supplier context carried across table calls. -/
  context : γ
  /-- Field modulus, alphabet size, and coordinate count. -/
  grid : GridParams
  /-- Interpolation point coordinates. -/
  point : List ℕ

variable {γ : Type}

/-- The original parameters without a precomputed assignment limit: framed supplier context,
framed grid parameters, and unframed interpolation point. -/
enc_structure encInput (encG : γ ↪ List Bool) : Input γ where
  context : encG, grid : encGridParams, point : (encList encNat)

/-- Compute the full grid limit, retaining the supplied parameters. -/
@[expose] def prepare (q : Input γ) : Params γ :=
  { context := q.context
    grid := q.grid
    point := q.point
    limit := q.grid.alphabet ^ q.grid.coords }

/-- Input storage and the possible binary size of the assignment limit. -/
@[expose] def initializationSpace (encG : γ ↪ List Bool) (q : Input γ) : ℕ :=
  (encInput encG q).length + (q.grid.coords + 1) * (encNat q.grid.alphabet).length +
    (encNat q.grid.coords).length + 1

/-- The actual grid limit can be computed without a unary space charge for the alphabet size. -/
theorem prepare_inSpace (encG : γ ↪ List Bool) :
    ComputableInSpaceWithOutput prepare (encInput encG) (encParams encG)
      (initializationSpace encG) := by
  have hin : (fun q : Input γ => (encInput encG q).length) ≼ initializationSpace encG :=
    .of_le fun q => by simp only [initializationSpace]; omega
  have := budget_natPow_variable (encIn := encInput encG) (a := fun q : Input γ => q.grid.alphabet)
    (n := fun q : Input γ => q.grid.coords) (by space) (by space)
    (.of_le fun q => Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left _ _) _) 1)
  space [prepare]

/-- Fresh counters are initialized after the charged power computation. -/
theorem initial_prepare_inSpace (encG : γ ↪ List Bool) :
    ComputableInSpaceWithOutput (fun q : Input γ => initial (prepare q)) (encInput encG)
      (encState encG) (initializationSpace encG) :=
  encState_mk_budget encG (prepare_inSpace encG) (budget_const 0) (budget_const 0)

/-- Preparing parameters sets the assignment limit to `s ^ n`. -/
@[simp] theorem prepare_limit (q : Input γ) :
    (prepare q).limit = (prepare q).grid.alphabet ^ (prepare q).grid.coords := rfl

end Cslib.TreeEval.Ary.Packed.QueryGate
