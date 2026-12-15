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

/-- Zero steps read the original vertex on the unchanged dart assignment. -/
def identity (N : WidthNetwork src dst K) : OwnedEvaluation N N id where
  read v old bits := old ⟨v, rfl⟩ bits
  correct _ _ := rfl

/-- Substitute the earlier evaluator into each intermediate factor read by the
later evaluator, using the actual composite placement to address the original factor. -/
def append (a : OwnedEvaluation N M first) (b : OwnedEvaluation M T last) :
    OwnedEvaluation N T (last ∘ first) where
  read v old bits := b.read v (fun mid => a.read mid.val (fun u =>
    old ⟨u.val, (congrArg last u.property).trans mid.property⟩)) bits
  correct v bits := by
    calc
      _ = b.read v (fun mid => M.tensor mid.val) bits := by
        apply congrArg (fun inputs => b.read v inputs bits)
        funext mid assignment
        exact a.correct mid.val assignment
      _ = _ := b.correct v bits

/-- Contracting the selected output is the sum over its actual wires of the
products of the recursively evaluated coefficients. -/
theorem value_eq_reads [Fintype W] [Fintype F] [DecidableEq F] [CommSemiring K]
    (a : OwnedEvaluation N M first) :
    M.value = ∑ bits : (e : F) → BitString (M.width e),
      ∏ v, a.read v (fun u => N.tensor u.val) bits := by
  rw [WidthNetwork.value_eq_evaluate, WidthNetwork.evaluate]
  exact sum_congr rfl fun bits _ => prod_congr rfl fun v _ => (a.correct v bits).symm

end OwnedEvaluation

end Cslib.Circuits.Frontier.ShrinkPacking
