/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding.NativeDecode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.Encoding.WidthSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.EncodedTree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space

/-!
# Header-only decisions for encoded block-tree roots

A malformed word, FAIL or a live control state gives no decision. A halted state gives the exact
accept/reject bit of the existing output summary. Only the control rank and output-summary bits
are inspected; no head residues or work-window cells are parsed or stored. Unused control ranks
retain the semantic decoder's convention of representing halted control.
-/

public section

namespace Turing.MultiTapePTM.BlockComputation.RootDecision

open Cslib Cslib.BitString MultiTapeTM MultiTapeTM.ComputableInSpaceWithOutput

variable {k s b : ℕ} {Q : Type}

/-- Actual block width and stored Boolean root word. -/
structure Args where
  /-- Runtime block width in cells. -/
  blockWidth : ℕ
  /-- Stored Boolean root word. -/
  word : List Bool
  deriving @[expose] DecidableEq

/-- Binary encoding of `(blockWidth, word)`: framed binary block width (`encNat`) followed by the
raw Boolean root word (`encBits`), matching `Encoding.NativeDecode.encArgs` bit-for-bit. -/
enc_structure encArgs : Args where
  blockWidth : encNat, word : encBits

/-- The semantic outcome of a decoded root: only halted views return a decision. -/
@[expose] def decision : Option (View k Q b) → Option Bool
  | none => none
  | some v =>
    if v.control.state.isNone then some (decide (v.control.track = OutputSummary.accept)) else none

/-- Classify the stored root using its control header and two output-summary bits only. -/
@[expose] def classify (k : ℕ) (e : Q ≃ Fin s) (a : Args) : Option Bool :=
  if a.blockWidth = 0 ∨ a.word.length ≠ Encoding.width k s a.blockWidth then none
  else if a.word.headD false then
    if (Encoding.NativeDecode.state e
        (Encoding.NativeDecode.readNat a.word 1 (s + 1).size)).isNone then
      let offset := Encoding.NativeDecode.trackOffset k s a.blockWidth
      some (a.word.getD offset false && !a.word.getD (offset + 1) false)
    else none
  else none

/-- Header-only classification agrees with the existing parser's semantic view. -/
theorem classify_eq_decision_parse (e : Q ≃ Fin s) (b : ℕ) (word : List Bool) :
    classify k e ⟨b, word⟩ = decision (k := k)
      ((Encoding.NativeDecode.parse (k := k) e (b, word)).map
        (QueryReplay.RawResult.toView b)) := by
  classical
  by_cases hbad : b = 0 ∨ word.length ≠ Encoding.width k s b
  · simp [classify, Encoding.NativeDecode.parse, hbad, decision]
  · cases htag : word.headD false
    · simp only [classify, Encoding.NativeDecode.parse, hbad, htag, Bool.false_eq_true, ↓reduceIte,
        Option.map_none, decision]
    · simp only [classify, Encoding.NativeDecode.parse, hbad, htag, ↓reduceIte,
        Option.map_some, Encoding.NativeDecode.payload, QueryReplay.RawResult.toView, decision]
      split
      · cases word.getD (Encoding.NativeDecode.trackOffset k s b) false <;>
          cases word.getD (Encoding.NativeDecode.trackOffset k s b + 1) false <;> rfl
      · rfl

/-- Stored width-correct roots have exactly the existing decoder's semantic decision. -/
theorem classify_ofFn_eq_decision_decode (e : Q ≃ Fin s) (b : ℕ) [NeZero b]
    (bits : BitString (Encoding.width k s b)) :
    classify k e ⟨b, List.ofFn bits⟩ = decision (Encoding.decode e bits) := by
  rw [classify_eq_decision_parse, Encoding.NativeDecode.parse_ofFn]

variable [Finite Q]

/-- Root classification is native in space linear in the actual stored word and binary width. -/
theorem classify_inSpace (e : Q ≃ Fin s) :
    ComputableInSpaceWithOutput (classify k e) encArgs (encSilentOption encBool)
      (fun a => (encArgs a).length) := by
  classical
  have := Encoding.width_inSpace k s
  have := Encoding.NativeDecode.readNat_inSpace
  have := Encoding.NativeDecode.state_inSpace e
  have := budget_comp_linear (Encoding.NativeDecode.trackOffset_inSpace (k := k) (s := s))
    (f := fun a : Args => (a.blockWidth, a.word)) (by space)
  refine (by space : ComputableInSpaceWithOutput (fun a : Args =>
      if a.blockWidth = 0 ∨ a.word.length ≠ Encoding.width k s a.blockWidth then none
      else if a.word.getD 0 false then
        if (Encoding.NativeDecode.state e
            (Encoding.NativeDecode.readNat a.word 1 (s + 1).size)).isNone then
          let offset := Encoding.NativeDecode.trackOffset k s a.blockWidth
          some (a.word.getD offset false && !a.word.getD (offset + 1) false)
        else none
      else none) encArgs (encSilentOption encBool) fun a => (encArgs a).length).of_enc_eq ?_
  rintro ⟨b, word⟩
  cases word <;> simp [classify]

end Turing.MultiTapePTM.BlockComputation.RootDecision
