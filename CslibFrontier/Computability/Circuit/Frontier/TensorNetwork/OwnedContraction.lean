/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.VariableWidthNetwork

/-!
# Evaluate a packed contraction using precisely its owned original positions

The callback's argument is a vertex in a fiber of the actual old-to-new map.
Composing two evaluations composes their placement maps and evaluates the
intermediate tensors through callbacks to their own original factors.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open Finset

/-- A pointwise evaluator of an exact output network that may read original
tensors only at positions owned by the vertex being evaluated. -/
structure OwnedEvaluation {V E W F K : Type} {src dst : E → V} {src' dst' : F → W}
    (N : WidthNetwork src dst K) (M : WidthNetwork src' dst' K) (place : V → W) where
  /-- Read a terminal coefficient with any assignment to its original factor callbacks. -/
  read : (v : W) → ({u : V // place u = v} → ((e : E) → BitString (N.width e)) → K) →
    ((e : F) → BitString (M.width e)) → K
  /-- The actual old tensors recover the exact coefficient of the selected child. -/
  correct : ∀ v bits, read v (fun u => N.tensor u.val) bits = M.tensor v bits

namespace OwnedEvaluation

variable {V E W F U H K : Type} {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {T : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}

end OwnedEvaluation

end Cslib.Circuits.Frontier.ShrinkPacking
