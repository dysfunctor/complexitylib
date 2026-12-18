/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Foundations.Data.BitString.List.FinWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Tactic.Space

/-!
# Space bounds for fixed-width finite-index decoding

The decoder checks the binary width and the decoded value. A caller that supplies a fixed
default in range can compute the defaulted value from the same optional decoding certificate.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpaceWithOutput

open Cslib.BitString

/-- Decode a fixed-width finite index within the budget for its bits and count.
Malformed widths and out-of-range values yield an absent result. -/
theorem decodeFinWord_inSpace {α : Type} {enc : α ↪ List Bool} {budget count : α → ℕ}
    {bits : α → List Bool} (hcount : ComputableInSpaceWithOutput count enc encNat budget)
    (hbits : ComputableInSpaceWithOutput bits enc encBits budget) :
    ComputableInSpaceWithOutput (fun x => (decodeFinWord (N := count x) (bits x)).map Fin.val)
      enc (encSilentOption encNat) budget := by
  refine (by space : ComputableInSpaceWithOutput (fun x =>
      if (bits x).length = (count x).size then
        if ofBits (bits x).reverse < count x then some (ofBits (bits x).reverse) else none
      else none) enc (encSilentOption encNat) budget).of_enc_eq fun x =>
      congrArg (encSilentOption encNat) ?_
  have hval : ofBits (bits x).reverse = Cslib.BitString.binaryValue (bits x) := by
    rw [ofBits_eq_lsbValue, lsbValue_eq_binaryValue_reverse, List.reverse_reverse]
  rw [hval]
  by_cases hw : (bits x).length = (count x).size
  · by_cases hv : Cslib.BitString.binaryValue (bits x) < count x <;>
      simp [decodeFinWord, hw, hv]
  · simp [decodeFinWord, hw]

/-- Use a fixed in-range default with an existing finite-word decoder certificate. -/
theorem decodeFinWord_getD_inSpace {α : Type} {enc : α ↪ List Bool} {budget count : α → ℕ}
    {bits : α → List Bool} {fallback : ℕ} (hFallback : ∀ x, fallback < count x)
    (hDecode :
      ComputableInSpaceWithOutput (fun x => (decodeFinWord (N := count x) (bits x)).map Fin.val)
      enc (encSilentOption encNat) budget) :
    ComputableInSpaceWithOutput (fun x =>
      ((decodeFinWord (N := count x) (bits x)).getD ⟨fallback, hFallback x⟩).val)
      enc encNat budget :=
  (budget_optionGetD fallback hDecode).of_enc_eq fun x => congrArg encNat
    (Option.getD_map Fin.val ⟨fallback, hFallback x⟩ (decodeFinWord (bits x))).symm

end Turing.MultiTapeTM.ComputableInSpaceWithOutput
