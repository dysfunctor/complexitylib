/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer.Ports
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Certified Binary Word Ports for `OTMessages (List Bool)` and `OTInput (List Bool)`

Defines the shared binary encodings, total polynomial-time decoders, and single-session per-party
word port `fotBitsIn` for fixed-length bit-string oblivious transfer (`OTInput (List Bool) →
OTOutput (List Bool)`), shared across `Functionality.StringOT.WordState`,
`Constructions.StringOT.WordState`, and `AuthGMWFromHComAnd.MulOTWord` (#1212).

## Model boundary

All codecs and ports operate in this library's static-corruption, two-party, pull-based word-port
UC model (`CslibFrontier/Crypto/Protocols/UC/WordInterface.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). No equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encOTBitsMsgs`, `otBitsMsgsDecoder`: framed pair encoding and total
  polynomial-time decoder for `OTMessages (List Bool)` over raw `encBits` words.
* `Cslib.Crypto.Protocols.UC.encOTBitsInput`, `otBitsInputDecoder`,
  `Cslib.Crypto.Protocols.UC.encOTBitsOutput`, `otBitsOutputDecoder`: binary encodings and total
  decoders for `OTInput (List Bool)` and `OTOutput (List Bool)` via `otInputEquiv` and
  `otOutputEquiv`.
* `Cslib.Crypto.Protocols.UC.fotBitsIn`: single-session per-party word port for
  `OTInput (List Bool) → OTOutput (List Bool)`.

## Main results

* `Cslib.Crypto.Protocols.UC.length_encOTBitsMsgs`: exact encoded bit length of `encOTBitsMsgs`.
* `Cslib.Crypto.Protocols.UC.computable_fitOTMessages`, `computable_otMsgs_select`,
  `computable_otInput_send`: composed `@[fun_prop]` polynomial-time certificates for
  `fitOTMessages`, `OTMessages.select`, and `OTInput.send` over `encOTBitsMsgs`/`encOTBitsInput`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  (p. 1056): ideal 1-out-of-2 oblivious transfer interface.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Codecs and single-session word port for `OTInput (List Bool)` / `OTOutput (List Bool)` -/

/-- Framed pair encoding `(m₀, m₁)` and total decoder for `OTMessages (List Bool)` over raw
`encBits` words. -/
dec_structure encOTBitsMsgs otBitsMsgsDecoder : OTMessages (List Bool) where
  m₀ : Decoder.bits, m₁ : Decoder.bits

/-- Binary encoding of `OTInput (List Bool)` via `otInputEquiv (List Bool)`:
`send msgs ↦ false :: encOTBitsMsgs msgs`, `choose b ↦ [true, true, b]`, `query ↦ [true]`. -/
abbrev encOTBitsInput : OTInput (List Bool) ↪ List Bool :=
  (otInputEquiv (List Bool)).toEmbedding.trans (encSum encOTBitsMsgs (encSilentOption encBool))

/-- Total polynomial-time decoder for `encOTBitsInput`. -/
@[expose] def otBitsInputDecoder : Decoder encOTBitsInput :=
  (Decoder.sum otBitsMsgsDecoder (Decoder.option Decoder.bool)).mapEquiv (otInputEquiv (List Bool))

/-- Binary encoding of `OTOutput (List Bool)` via `otOutputEquiv (List Bool)`:
`aborted ↦ []`, `delivered bs ↦ true :: bs`. -/
abbrev encOTBitsOutput : OTOutput (List Bool) ↪ List Bool :=
  (otOutputEquiv (List Bool)).toEmbedding.trans (encSilentOption encBits)

/-- Total polynomial-time decoder for `encOTBitsOutput`. -/
@[expose] def otBitsOutputDecoder : Decoder encOTBitsOutput :=
  (Decoder.option Decoder.bits).mapEquiv (otOutputEquiv (List Bool))

/-- Single-session per-party word port for `OTInput (List Bool) → OTOutput (List Bool)`. -/
@[expose] def fotBitsIn : WordPort (OTInput (List Bool)) (OTOutput (List Bool)) :=
  .ofDecoder otBitsInputDecoder otBitsOutputDecoder

/-- Exact encoded bit length of `encOTBitsMsgs msgs`. -/
theorem length_encOTBitsMsgs (msgs : OTMessages (List Bool)) :
    (encOTBitsMsgs msgs).length = 2 * msgs.m₀.length + 1 + msgs.m₁.length := by
  enc_len [encOTBitsMsgs_apply]

/-! ### Shared polynomial-time certificates -/

/-- Width normalization `fitOTMessages` is computable in polynomial time in unary width `l` and the
input message pair. -/
@[fun_prop] theorem computable_fitOTMessages {α : Type} {ea : α ↪ List Bool}
    {l : α → ℕ} {msgs : α → OTMessages (List Bool)}
    (hl : ComputableInPolyTime l ea encUnary) (hm : ComputableInPolyTime msgs ea encOTBitsMsgs) :
    ComputableInPolyTime (fun a => fitOTMessages (l a) (msgs a)) ea encOTBitsMsgs :=
  (show ComputableInPolyTime (fun a => (⟨Cslib.BitString.listRow (l a) 0 (msgs a).m₀,
      Cslib.BitString.listRow (l a) 0 (msgs a).m₁⟩ : OTMessages (List Bool)))
      ea encOTBitsMsgs by realize_ppt).of_enc_eq fun _ => by
    simp only [fitOTMessages, Cslib.BitString.listRow_zero]

/-- `OTMessages.select` is computable in polynomial time. -/
@[fun_prop] theorem computable_otMsgs_select {γ : Type} {eg : γ ↪ List Bool}
    {m : γ → OTMessages (List Bool)} {b : γ → Bool}
    (hm : ComputableInPolyTime m eg encOTBitsMsgs) (hb : ComputableInPolyTime b eg encBool) :
    ComputableInPolyTime (fun x => (m x).select (b x)) eg encBits := by
  realize_ppt [OTMessages.select]

/-- `OTInput.send` is computable in polynomial time into `encOTBitsInput`. -/
@[fun_prop] theorem computable_otInput_send :
    ComputableInPolyTime (OTInput.send (M := List Bool)) encOTBitsMsgs encOTBitsInput := by
  have h : ComputableInPolyTime (fun m : OTMessages (List Bool) =>
      (Sum.inl m : OTMessages (List Bool) ⊕ Option Bool))
      encOTBitsMsgs (encSum encOTBitsMsgs (encSilentOption encBool)) := by realize_ppt
  exact h.of_enc_eq fun _ => rfl

/-! ### Checked wire-layout and round-trip pins -/

private example :
    let msgs : OTMessages (List Bool) := ⟨[true, false], []⟩
    fotBitsIn.queryDecoder.decode (fotBitsIn.query (.send msgs)) = .send msgs ∧
      fotBitsIn.queryDecoder.decode (fotBitsIn.query (.choose true)) = .choose true ∧
      fotBitsIn.queryDecoder.decode (fotBitsIn.query .query) = .query ∧
      fotBitsIn.query .query = [true] ∧
      fotBitsIn.query (.choose true) = [true, true, true] ∧
      fotBitsIn.reply .aborted = [] ∧
      fotBitsIn.reply (.delivered [true, false]) = [true, true, false] ∧
      fotBitsIn.replyDecoder.decode (fotBitsIn.reply (.delivered [true, false])) =
        .delivered [true, false] ∧
      (encOTBitsMsgs ⟨[true, false], [false]⟩).length = 6 :=
  ⟨fotBitsIn.queryDecoder.decode_enc _, fotBitsIn.queryDecoder.decode_enc _,
    fotBitsIn.queryDecoder.decode_enc _, by decide, by decide, by decide, by decide,
    fotBitsIn.replyDecoder.decode_enc _, by rw [length_encOTBitsMsgs]; rfl⟩

end Cslib.Crypto.Protocols.UC

end
