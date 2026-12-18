/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Tactic.Space

/-!
# Native block-value width initialization

The encoded value width is computed from the actual binary block width. Machine tape and finite
control counts are fixed parameters. No block-sized intermediate word is allocated.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.Encoding

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

/-- Compute the complete block-value width in space linear in the actual binary block width. -/
theorem width_inSpace (k s : ℕ) : ComputableInSpaceWithOutput (width k s) encNat encNat
    (fun b => (encNat b).length) := by
  have := natSize
  space [width, payloadBits, windowBits]

end Turing.MultiTapePTM.BlockComputation.Encoding
