/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ImplicitPathLookup
import CslibFrontier.Tactic.Space

/-!
# Native classification of implicit block-tree nodes

Node replies use the existing evaluator's tags: zero for an invalid address, one for a leaf,
and two for a gate. Classification checks the actual raw path before comparing its depth to
the supplied horizon. Source padding remains a gate at internal depths.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.ImplicitNode

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput Cslib.TreeEval.Ary
open scoped ImplicitPath

/-- Binary schedule/horizon metadata and an actual stored path. -/
abbrev Args := ImplicitPath.WalkArgs

/-- The evaluator's existing node-reply tag, forgetting the payload. -/
@[expose] def kind {d ℓ : ℕ} : Tree.Node d ℓ → ℕ
  | .none => 0
  | .leaf _ => 1
  | .gate _ => 2

/-- Classify a checked address without constructing its node or the unfolded tree. -/
@[expose] def classify (k : ℕ) (a : Args) : ℕ :=
  if ImplicitPath.valid k a then
    if a.path.length = a.horizon then 1 else 2
  else 0

/-- Native classification charges the actual stored path and binary metadata. -/
theorem classify_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput (classify k) ImplicitPath.encWalkArgs encNat
      (fun a => (ImplicitPath.encWalkArgs a).length) := by
  have := ImplicitPath.valid_inSpace k
  space [classify]

end Turing.MultiTapePTM.BlockComputation.ImplicitNode
