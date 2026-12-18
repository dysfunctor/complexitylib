/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayLoad
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding.NativeChecked
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space

/-!
# Native loading from a checked block label

The loader validates an actual serialized label before constructing a replay state. FAIL and
noncanonical labels return `none`; accepted labels supply the explicit windows used by the
existing loader. Input length, block width and both parts of the signed input origin are binary
runtime arguments. The original input word is absent from these arguments. Computing its length
and obtaining an input-dependent label and origin remain separately charged caller operations.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.QueryReplay.Load.Label

open MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

variable {k s : ℕ} {Q : Type}

/-- Original input length, block width, signed origin parts and an actual serialized label. -/
structure Args where
  /-- Original input length. -/
  inputLength : ℕ
  /-- Block width. -/
  blockWidth : ℕ
  /-- Signed input-origin parts `(positive, negative)`. -/
  origins : ℕ × ℕ
  /-- Raw serialized block label word. -/
  word : List Bool
  deriving DecidableEq

/-- Encoding of `Args` as `(inputLength, (blockWidth, (origins, word)))`: framed binary
`inputLength`, framed binary `blockWidth`, framed binary origin pair `(positive, negative)`, and
the raw label word (`encBits`), without a copy of the original input. -/
enc_structure encArgs : Args where
  inputLength : encNat, blockWidth : encNat, origins : (encProd encNat encNat), word : encBits

/-- Validate the serialized block label and initialize a replay only from accepted data. -/
@[expose] noncomputable def load (e : Q ≃ Fin s) (a : Args) : Option (Config k Q) :=
  (Encoding.NativeChecked.parse e (a.blockWidth, a.word)).map fun raw =>
    QueryReplay.Load.load ⟨a.inputLength, a.blockWidth, ⟨a.origins.1, a.origins.2⟩, raw⟩

variable [Finite Q]

open scoped QueryReplay.Load in
/-- Parsing, validation and replay initialization all use native space linear in the actual
encoded arguments. The certificate is uniform in all numeric metadata and label contents. -/
theorem load_inSpace (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (load (k := k) e) encArgs
      (encSilentOption (encConfig (k := k) (Q := Q)))
      (fun a => (encArgs a).length) := by
  classical
  let empty : RawResult k Q := (none, fun _ => 0, .empty, fun _ => [])
  have := Encoding.NativeChecked.parse_inSpace (k := k) e
  have := QueryReplay.Load.load_inSpace (k := k) (Q := Q)
  refine (by space : ComputableInSpaceWithOutput (fun a : Args =>
      let p := Encoding.NativeChecked.parse e (a.blockWidth, a.word)
      if p.isSome then some (QueryReplay.Load.load ⟨a.inputLength, a.blockWidth,
        ⟨a.origins.1, a.origins.2⟩, p.getD empty⟩) else none)
      encArgs (encSilentOption (encConfig (k := k) (Q := Q)))
      fun a => (encArgs a).length).of_enc_eq ?_
  rintro ⟨N, b, origins, word⟩
  cases h : Encoding.NativeChecked.parse (k := k) e (b, word) <;>
    simp [load, h, empty]

end Turing.MultiTapePTM.BlockComputation.QueryReplay.Load.Label
