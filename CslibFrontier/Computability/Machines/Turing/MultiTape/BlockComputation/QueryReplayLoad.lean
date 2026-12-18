/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayAccess
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space

/-!
# Native loading of a decoded local block

The loader receives runtime binary input length, block width and the positive and negative parts
of the input block origin. The supplied explicit windows are retained exactly. Work heads are
centered in the middle block, and the input head uses the native blank boundary convention.
No runtime-width list or table is allocated from the binary width.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.QueryReplay.Load

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

variable {k : ℕ} {Q : Type}

/-- Positive and negative binary parts of a signed input-block origin. -/
structure Origin where
  /-- Positive part of the signed input-block origin. -/
  positive : ℕ
  /-- Negative part of the signed input-block origin. -/
  negative : ℕ
  deriving @[expose] DecidableEq

/-- Input length, local width, signed input-block origin and decoded explicit local data. -/
structure Args (k : ℕ) (Q : Type) where
  /-- Length of the original input word in binary. -/
  inputLength : ℕ
  /-- Runtime block width in binary. -/
  width : ℕ
  /-- Signed input-block origin. -/
  origin : Origin
  /-- Decoded explicit local replay data. -/
  raw : RawResult k Q

/-- Binary encoding of `(positive, negative)`: framed positive origin part followed by negative
origin part (`encNat`). -/
enc_structure encOrigin : Origin where
  positive : encNat, negative : encNat

/-- Native input-head coordinate. An out-of-range signed coordinate is the blank left boundary.
Zero width is supported by the arithmetic, although semantic block replay uses positive widths. -/
@[expose] def inputPos (N b positive negative residue : ℕ) : ℕ :=
  let lo := b * negative
  let hi := b * positive + residue % b + 1
  if lo ≤ hi ∧ hi - lo < N + 2 then hi - lo else 0

/-- Load exactly the supplied windows, with binary positions and a runtime duration counter. -/
@[expose] def load (a : Args k Q) : Config k Q :=
  let (control, residues, track, cells) := a.raw
  { inputLength := a.inputLength
    width := a.width
    remaining := a.width
    inputPos := inputPos a.inputLength a.width a.origin.positive a.origin.negative (residues none)
    control := control
    heads := fun h => a.width + residues (some h) % a.width
    cells := cells
    track := track }

variable [Finite Q]

noncomputable section

/-- Binary encoding of `(inputLength, (width, (origin, raw)))`: framed binary input length,
framed binary block width, framed signed origin (`encOrigin`), and explicit decoded local data
(`encRawResult`). -/
enc_structure encArgs : Args k Q where
  inputLength : encNat, width : encNat, origin : encOrigin,
  raw : (encRawResult (k := k) (Q := Q))

/-- All initialization is charged to actual encoded arguments. The certificate is uniform in
input length, block width and both binary parts of the signed origin. -/
theorem load_inSpace : ComputableInSpaceWithOutput (load (k := k) (Q := Q)) encArgs encConfig
    (fun a => (encArgs a).length) := by
  classical
  have hheads : ComputableInSpaceWithOutput
      (fun a : Args k Q => fun h : Fin k =>
        let (_, residues, _, _) := a.raw
        a.width + residues (some h) % a.width)
      encArgs (encPi encNat) (fun a => (encArgs a).length) :=
    pi_linear fun _ => by space
  space [load, inputPos]

end

end Turing.MultiTapePTM.BlockComputation.QueryReplay.Load
