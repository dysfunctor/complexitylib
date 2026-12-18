/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplaySpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space

/-!
# Native verification of local block motion

Work-head positions use the three explicitly stored blocks. Input-head positions use the native
padded coordinates, including physical position zero for the blank left boundary. The original
input-block origin is supplied as positive and negative binary parts. The verifier compares the
expected schedule directions using binary division and addition; it rejects zero block width.
Schedule directions form a fixed finite family; origins and head coordinates remain binary.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.QueryReplay.Motion

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

variable {k : ℕ} {Q : Type}

/-- The three neighboring block indices, relative to the leftmost stored block. -/
@[expose] def code : SignType → ℕ
  | .neg => 0
  | .zero => 1
  | .pos => 2

/-- Compare the input head against its expected displacement from a signed origin.
Physical position zero has native head coordinate `-1`, whose positive-width block is `-1`. -/
@[expose] def inputMatches (b positive negative position : ℕ) (label : SignType) : Bool :=
  if position = 0 then decide (positive + code label = negative)
  else decide ((position - 1) / b + negative + 1 = positive + code label)

/-- A work head lies in the expected one of the three stored blocks. -/
@[expose] def workMatches (b relative : ℕ) (label : SignType) : Bool :=
  decide (relative / b = code label)

/-- Signed input origin, fixed tape-direction family and the returned explicit replay state. -/
structure Args (k : ℕ) (Q : Type) where
  /-- Positive part of the signed input-block origin. -/
  positive : ℕ
  /-- Negative part of the signed input-block origin. -/
  negative : ℕ
  /-- Expected schedule direction for the input head and each work head. -/
  expected : Option (Fin k) → SignType
  /-- Returned explicit replay configuration. -/
  config : Config k Q

/-- Check the input direction and every work-tape direction at a positive runtime width. -/
@[expose] def valid : Args k Q → Bool :=
  fun { positive, negative, expected, config := q } =>
    (decide (0 < q.width) && inputMatches q.width positive negative q.inputPos (expected none)) &&
      decide (∀ h : Fin k, workMatches q.width (q.heads h) (expected (some h)) = true)

noncomputable section

variable [Finite Q]

/-- Binary positive and negative origin parts, fixed finite direction family and replay
configuration, in that order; the first three fields are framed. -/
enc_structure encArgs : Args k Q where
  positive : encNat, negative : encNat,
  expected : (encPi (Index := Option (Fin k)) (encFinite SignType)),
  config : (encConfig (k := k) (Q := Q))

end

variable [Finite Q]

/-- Uniform native motion verification. Constants depend only on the fixed tape/control types;
widths, origins, positions and windows are runtime data charged by their actual encodings. -/
theorem valid_inSpace : ComputableInSpaceWithOutput (valid (k := k) (Q := Q)) encArgs encBool
    (fun a => (encArgs a).length) := by
  classical
  have hwork : ComputableInSpaceWithOutput
      (fun a : Args k Q => fun h : Fin k =>
        workMatches a.config.width (a.config.heads h) (a.expected (some h)))
      encArgs (encPi (Index := Fin k) encBool) fun a => (encArgs a).length :=
    pi_linear (Index := Fin k) fun _ => by space [workMatches]
  have := budget_finite (encC := encBool)
    (fun f : Fin k → Bool => decide (∀ h, f h = true)) hwork
  space [valid, inputMatches]

end Turing.MultiTapePTM.BlockComputation.QueryReplay.Motion
