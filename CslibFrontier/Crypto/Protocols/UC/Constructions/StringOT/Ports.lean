/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT.Ports
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionWrap
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Binary Word Ports for the Bit-OT-to-String-OT Hybrid Protocol

This module equips `stringOTHybrid` and `stringOTProtocol`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/StringOT/Protocol.lean`) with certified binary
`WordPort` presentations in this library's static-corruption, two-party, pull-based word-port UC
model (`UC.WordInterface`, `UC.PPT.DynamicMultiSessionWrap`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.encStringOTCipher`, `Cslib.Crypto.Protocols.UC.stringOTCipherDecoder`:
  framed binary encoding and total polynomial-time decoder for `StringOTCipher`.
* `Cslib.Crypto.Protocols.UC.stringOTNetQEquiv`, `Cslib.Crypto.Protocols.UC.stringOTNetREquiv`:
  payload equivalences for `StringOTNetQ` and `StringOTNetR`.
* `Cslib.Crypto.Protocols.UC.stringOTNetPort`: certified binary word port for `StringOTNetQ` /
  `StringOTNetR`.
* `Cslib.Crypto.Protocols.UC.stringOTRealNetPort`: composed dynamic-SID network word port
  `WordPort.dynNet Decoder.nat stringOTNetPort fotBoolIdealNetPort` matching `stringOTProtocol`.
* `Cslib.Crypto.Protocols.UC.stringOTRoutedNetPort`: statically routed real-world network word port
  `WordPort.sum (WordPort.party fotBitsIn) stringOTRealNetPort` matching `dummyAdversary` and
  `stringOTSimWord`.

## Main results

* `Cslib.Crypto.Protocols.UC.length_encStringOTCipher`: exact encoded bit length of a
  `StringOTCipher`.
* `Cslib.Crypto.Protocols.UC.length_stringOTNetPort_reply`: exact encoded bit length of a
  `StringOTNetR` reply.
* `Cslib.Crypto.Protocols.UC.length_encStringOTCipher_le_corruptCipher`: query-length lower bound
  for `StringOTNetQ.corruptCipher`.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987].
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid-model composition.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Codecs and equivalences for `StringOT` network traffic -/

/-- Framed tuple encoding `(seed0, seed1, ct0, ct1)` and total polynomial-time decoder for
`StringOTCipher`. -/
dec_structure encStringOTCipher stringOTCipherDecoder : StringOTCipher where
  seed0 : Decoder.bits, seed1 : Decoder.bits, ct0 : Decoder.bits, ct1 : Decoder.bits

/-- Equivalence between `StringOTNetQ` and `StringOTCipher ⊕ Option Bool`
(`corruptCipher c ↦ .inl c`, `readCipher ↦ .inr none`, `deliverCipher ↦ .inr (some false)`,
`abort ↦ .inr (some true)`). -/
@[expose] port_equiv stringOTNetQEquiv : StringOTNetQ ≃ StringOTCipher ⊕ Option Bool where
  | .corruptCipher c <=> .inl c
  | .readCipher <=> .inr none
  | .deliverCipher <=> .inr (some false)
  | .abort <=> .inr (some true)

/-- Equivalence between `StringOTNetR` and `Option (Option StringOTCipher)`
(`ack ↦ none`, `cipher c ↦ some c`). -/
@[expose] port_equiv stringOTNetREquiv : StringOTNetR ≃ Option (Option StringOTCipher) where
  | .ack <=> none
  | .cipher c <=> some c

/-- Certified binary word port for the outer inline authenticated-channel network messages of
`stringOTHybrid`. -/
@[expose] def stringOTNetPort : WordPort StringOTNetQ StringOTNetR :=
  WordPort.ofEquiv stringOTNetQEquiv
    (Decoder.sum stringOTCipherDecoder (Decoder.option Decoder.bool))
    stringOTNetREquiv (Decoder.option (Decoder.option stringOTCipherDecoder))

/-- Certified binary word port for the full composed network interface of `stringOTProtocol`,
combining `stringOTNetPort` with dynamically indexed `fotBoolIdealNetPort` sessions. -/
@[expose] noncomputable def stringOTRealNetPort :
    WordPort (DynNetQ ℕ StringOTNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor))
      (StringOTNetR ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) :=
  WordPort.dynNet Decoder.nat stringOTNetPort fotBoolIdealNetPort

/-- Certified statically routed real-world network word port for `stringOTProtocol`, combining
corrupted-party `fotBitsIn` traffic with `stringOTRealNetPort` (definitionally equal to
`WordPort.sum fotFixedLenPartyPort stringOTRealNetPort`). -/
@[expose] noncomputable def stringOTRoutedNetPort :
    WordPort (RoutedNetQ 2 (OTInput (List Bool))
        (DynNetQ ℕ StringOTNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor)))
      (RoutedNetR (OTOutput (List Bool))
        (StringOTNetR ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply)) :=
  WordPort.sum (WordPort.party fotBitsIn) stringOTRealNetPort

/-! ### Exact encoding lengths -/

/-- Exact encoded bit length of `encStringOTCipher c`. -/
theorem length_encStringOTCipher (c : StringOTCipher) :
    (encStringOTCipher c).length =
      2 * c.seed0.length + 2 * c.seed1.length + 2 * c.ct0.length + c.ct1.length + 3 := by
  enc_len [encStringOTCipher_apply]

/-- Exact encoded bit length of `stringOTNetPort.reply r`. -/
theorem length_stringOTNetPort_reply (r : StringOTNetR) :
    (stringOTNetPort.reply r).length =
      match r with
      | .ack => 0
      | .cipher none => 1
      | .cipher (some c) => (encStringOTCipher c).length + 2 := by
  rcases r with (_ | c) | _ <;>
    dsimp only [stringOTNetPort, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv,
      Decoder.map, stringOTNetREquiv] <;>
    simp

/-- The encoded ciphertext fits inside `stringOTNetPort.query (.corruptCipher c)`. -/
theorem length_encStringOTCipher_le_corruptCipher (c : StringOTCipher) :
    (encStringOTCipher c).length ≤ (stringOTNetPort.query (.corruptCipher c)).length := by
  change _ ≤ (encSum encStringOTCipher (encSilentOption encBool) (.inl c)).length
  enc_len

/-! ### Checked wire-layout and round-trip pins -/

private example (c : StringOTCipher) (sid : ℕ) :
    let dN := stringOTNetPort.queryDecoder.decode
    encStringOTCipher c =
        encProd encBits (encProd encBits (encProd encBits encBits))
          (c.seed0, c.seed1, c.ct0, c.ct1) ∧
      encStringOTCipher
          { seed0 := [true, false], seed1 := [false, true], ct0 := [true], ct1 := [false] } =
        [true, true, true, false, false, true, false, true, true, false, true, true, false,
          false] ∧
      dN (stringOTNetPort.query (.corruptCipher c)) = .corruptCipher c ∧
      dN (stringOTNetPort.query .readCipher) = .readCipher ∧
      dN (stringOTNetPort.query .deliverCipher) = .deliverCipher ∧
      dN (stringOTNetPort.query .abort) = .abort ∧
      stringOTNetPort.reply .ack = [] ∧ stringOTNetPort.reply (.cipher none) = [true] ∧
      stringOTNetPort.replyDecoder.decode (stringOTNetPort.reply (.cipher (some c))) =
        .cipher (some c) ∧
      stringOTRealNetPort.queryDecoder.decode
        (stringOTRealNetPort.query (.outer (.corruptCipher c))) = .outer (.corruptCipher c) ∧
      stringOTRealNetPort.queryDecoder.decode
        (stringOTRealNetPort.query (.sub sid (.inr .query))) = .sub sid (.inr .query) ∧
      stringOTRealNetPort.replyDecoder.decode
        (stringOTRealNetPort.reply (.inl (.cipher (some c)))) = .inl (.cipher (some c)) ∧
      stringOTRealNetPort.replyDecoder.decode
        (stringOTRealNetPort.reply (.inr (.inr .ack))) = .inr (.inr .ack) ∧
      (encStringOTCipher ⟨[true], [false], [true, true], []⟩).length = 11 :=
  ⟨rfl, by decide, stringOTNetPort.queryDecoder.decode_enc _,
    stringOTNetPort.queryDecoder.decode_enc _, stringOTNetPort.queryDecoder.decode_enc _,
    stringOTNetPort.queryDecoder.decode_enc _, by decide, by decide,
    stringOTNetPort.replyDecoder.decode_enc _, stringOTRealNetPort.queryDecoder.decode_enc _,
    stringOTRealNetPort.queryDecoder.decode_enc _, stringOTRealNetPort.replyDecoder.decode_enc _,
    stringOTRealNetPort.replyDecoder.decode_enc _, by rw [length_encStringOTCipher]; rfl⟩

end Cslib.Crypto.Protocols.UC

end
