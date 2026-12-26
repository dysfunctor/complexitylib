/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.SortedFinset
public import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSig
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Tactic.EncLen

/-!
# Certified Binary Word Ports for `fsyncSig`

Defines total binary `WordPort` presentations for the `n`-party synchronous PKI hybrid
functionality `fsyncSig` (`CslibFrontier/Crypto/Protocols/UC/Functionality/SyncSig.lean`)
instantiated over arbitrary-length `List Bool` message payloads (no
`ComputableInPolyTime.of_finite` or `Decoder.finite` on message payloads; `#1212`), reusing the
canonical sorted-list finite-set encoding `Turing.MultiTapeTM.encSortedFinset` and decoder
`Turing.MultiTapeTM.sortedFinsetDecoder` from
`CslibFrontier/Computability/Machines/Turing/MultiTape/Encodings/SortedFinset.lean`.

## Model boundary and encoding layout

* **Canonical `Finset` encoding (`Turing.MultiTapeTM.encSortedFinset`):** `Finset α` is encoded via
  `encList enc` on the lexicographically sorted, duplicate-free listing
  `Turing.MultiTapeTM.sortedFinsetList` pulled back along `enc : α ↪ List Bool`, yielding an
  injective, order-independent wire representation without fixing a finite message domain.
* **Binary round indices (`encNat`):** all round indices in `SyncSigIn`, `SyncSigOut`, and
  `SyncSigBackR` use binary `encNat`, while party indices `Fin n` use `WordPort.finDecoder n`
  (`encFinEnum (Fin n)`).
* **Model boundary:** party count `n` is a fixed constant with `[NeZero n]` (intrinsic to any total
  party word port `WordPort (Fin n × In) (Option Out)`). All ports live in this library's
  static-corruption, pull-based word-port UC model; no equivalence with interactive Turing machine
  UC [Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.syncSigChainEquiv`,
  `Cslib.Crypto.Protocols.UC.encSyncSigChain`,
  `Cslib.Crypto.Protocols.UC.syncSigChainDecoder`,
  `Cslib.Crypto.Protocols.UC.encChainSet`: framed pair encoding, total decoder, and canonical
  chain-set encoding for `SyncSigChain n (List Bool)`.
* `Cslib.Crypto.Protocols.UC.syncSigInEquiv`,
  `Cslib.Crypto.Protocols.UC.syncSigOutEquiv`,
  `Cslib.Crypto.Protocols.UC.syncSigBackQEquiv`,
  `Cslib.Crypto.Protocols.UC.syncSigBackREquiv`: bijective payload equivalences for the party and
  backdoor interfaces of `fsyncSig`.
* `Cslib.Crypto.Protocols.UC.syncSigInPort`,
  `Cslib.Crypto.Protocols.UC.syncSigPartyPort`,
  `Cslib.Crypto.Protocols.UC.syncSigBackPort`,
  `Cslib.Crypto.Protocols.UC.syncSigIdealNetPort`: per-party, `n`-party, backdoor, and statically
  routed network word ports for `fsyncSig` over `List Bool` payloads.

## Main results

* `Cslib.Crypto.Protocols.UC.length_encSyncSigChain`,
  `Cslib.Crypto.Protocols.UC.length_syncSigPartyPort_query_sendRound_le`,
  `Cslib.Crypto.Protocols.UC.length_syncSigBackPort_query_inject_le`,
  `Cslib.Crypto.Protocols.UC.length_syncSigPartyPort_reply`,
  `Cslib.Crypto.Protocols.UC.length_syncSigBackPort_reply`: query and reply bit-length bounds.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983],
  §4 (pp. 661–663).
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### `SyncSigChain` and interface equivalences and word ports -/

/-- Bijective equivalence between `SyncSigChain n (List Bool)` and `List Bool × List (Fin n)`. -/
@[expose] def syncSigChainEquiv (n : ℕ) :
    SyncSigChain n (List Bool) ≃ List Bool × List (Fin n) :=
  port_equiv% (SyncSigChain n (List Bool) ≃ List Bool × List (Fin n))
    | ⟨msg, signers⟩ <=> (msg, signers)

/-- Framed pair binary encoding of `SyncSigChain n (List Bool)` as
`encProd encBits (encList (encFinEnum (Fin n)))`: framed payload word followed by framed signer
indices. -/
@[expose] def encSyncSigChain (n : ℕ) : SyncSigChain n (List Bool) ↪ List Bool :=
  (syncSigChainEquiv n).toEmbedding.trans (encProd encBits (encList (encFinEnum (Fin n))))

/-- Total polynomial-time decoder for `encSyncSigChain n`. -/
@[expose] def syncSigChainDecoder (n : ℕ) [NeZero n] : Decoder (encSyncSigChain n) :=
  (Decoder.bits.pair (Decoder.list (WordPort.finDecoder n))).mapEquiv (syncSigChainEquiv n)

/-- Canonical sorted-set encoding shorthand for `Finset (SyncSigChain n (List Bool))`. -/
abbrev encChainSet (n : ℕ) : Finset (SyncSigChain n (List Bool)) ↪ List Bool :=
  encSortedFinset (encSyncSigChain n)

/-- Exact encoded bit length of `encSyncSigChain n ch`. -/
theorem length_encSyncSigChain {n : ℕ} (ch : SyncSigChain n (List Bool)) :
    (encSyncSigChain n ch).length =
      2 * ch.msg.length + (encList (encFinEnum (Fin n)) ch.signers).length + 1 := by
  change (encProd encBits (encList (encFinEnum (Fin n))) (ch.msg, ch.signers)).length = _
  enc_len

/-- Equivalence between `SyncSigIn n (List Bool)` and
`Option (ℕ × Finset (SyncSigChain n (List Bool)))`. -/
@[expose] def syncSigInEquiv (n : ℕ) :
    SyncSigIn n (List Bool) ≃ Option (ℕ × Finset (SyncSigChain n (List Bool))) :=
  port_equiv% (SyncSigIn n (List Bool) ≃ Option (ℕ × Finset (SyncSigChain n (List Bool))))
    | .readInbox <=> none
    | .sendRound r chains <=> some (r, chains)

/-- Equivalence between `SyncSigOut n (List Bool)` and
`Option (ℕ × Finset (SyncSigChain n (List Bool)))`. -/
@[expose] def syncSigOutEquiv (n : ℕ) :
    SyncSigOut n (List Bool) ≃ Option (ℕ × Finset (SyncSigChain n (List Bool))) :=
  port_equiv% (SyncSigOut n (List Bool) ≃ Option (ℕ × Finset (SyncSigChain n (List Bool))))
    | .ack <=> none
    | .inbox r chains <=> some (r, chains)

/-- Equivalence between `SyncSigBackQ n (List Bool)` and
`Option (Fin n ⊕ (Fin n × SyncSigChain n (List Bool)))`. -/
@[expose] def syncSigBackQEquiv (n : ℕ) :
    SyncSigBackQ n (List Bool) ≃ Option (Fin n ⊕ (Fin n × SyncSigChain n (List Bool))) :=
  port_equiv% (SyncSigBackQ n (List Bool) ≃ Option (Fin n ⊕ (Fin n × SyncSigChain n (List Bool))))
    | .advanceRound <=> none
    | .inspectParty i <=> some (.inl i)
    | .inject recipient ch <=> some (.inr (recipient, ch))

/-- Equivalence between `SyncSigBackR n (List Bool)` and
`(ℕ × Bool × Finset (SyncSigChain n (List Bool))) ⊕ (Bool ⊕ Bool)`. -/
@[expose] def syncSigBackREquiv (n : ℕ) :
    SyncSigBackR n (List Bool) ≃
      (ℕ × Bool × Finset (SyncSigChain n (List Bool))) ⊕ (Bool ⊕ Bool) :=
  port_equiv% (SyncSigBackR n (List Bool) ≃
      (ℕ × Bool × Finset (SyncSigChain n (List Bool))) ⊕ (Bool ⊕ Bool))
    | .partyView r ready outbox <=> .inl (r, ready, outbox)
    | .injected ok <=> .inr (.inl ok)
    | .advanced ok <=> .inr (.inr ok)

/-- Total binary word port for per-party `fsyncSig` inputs and outputs over `List Bool` payloads.
Round indices use binary `encNat` and chain sets use canonical `encChainSet n`. -/
@[expose] def syncSigInPort (n : ℕ) [NeZero n] :
    WordPort (SyncSigIn n (List Bool)) (SyncSigOut n (List Bool)) :=
  let dPair := Decoder.nat.pair (sortedFinsetDecoder (syncSigChainDecoder n))
  WordPort.ofEquiv (syncSigInEquiv n) (Decoder.option dPair)
    (syncSigOutEquiv n) (Decoder.option dPair)

/-- Total binary `n`-party word port for `fsyncSig` over `List Bool` payloads. -/
abbrev syncSigPartyPort (n : ℕ) [NeZero n] :
    WordPort (Fin n × SyncSigIn n (List Bool)) (Option (SyncSigOut n (List Bool))) :=
  WordPort.party (syncSigInPort n)

/-- Total binary backdoor word port for `fsyncSig` over `List Bool` payloads. -/
@[expose] def syncSigBackPort (n : ℕ) [NeZero n] :
    WordPort (SyncSigBackQ n (List Bool)) (SyncSigBackR n (List Bool)) :=
  let dFin := WordPort.finDecoder n
  let dQ := Decoder.option (dFin.sum (dFin.pair (syncSigChainDecoder n)))
  let dR := (Decoder.nat.pair (Decoder.bool.pair
    (sortedFinsetDecoder (syncSigChainDecoder n)))).sum (Decoder.bool.sum Decoder.bool)
  WordPort.ofEquiv (syncSigBackQEquiv n) dQ (syncSigBackREquiv n) dR

/-- Statically routed network word port of `fsyncSig` over `List Bool` payloads. -/
abbrev syncSigIdealNetPort (n : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SyncSigIn n (List Bool)) (SyncSigBackQ n (List Bool)))
      (RoutedNetR (SyncSigOut n (List Bool)) (SyncSigBackR n (List Bool))) :=
  WordPort.sum (syncSigPartyPort n) (syncSigBackPort n)

/-! ### Query and reply bit-length bounds -/

/-- The encoded chain set of `.sendRound r chains` fits within the encoded party query word. -/
theorem length_syncSigPartyPort_query_sendRound_le {n : ℕ} [NeZero n] (i : Fin n) (r : ℕ)
    (chains : Finset (SyncSigChain n (List Bool))) :
    (encChainSet n chains).length ≤ ((syncSigPartyPort n).query (i, .sendRound r chains)).length :=
  by
  change _ ≤ (encProd (encFinEnum (Fin n)) (encSilentOption (encProd encNat (encChainSet n)))
    (i, some (r, chains))).length
  enc_len

/-- The encoded chain of `.inject recipient ch` fits within the encoded backdoor query word. -/
theorem length_syncSigBackPort_query_inject_le {n : ℕ} [NeZero n] (recipient : Fin n)
    (ch : SyncSigChain n (List Bool)) :
    (encSyncSigChain n ch).length ≤ ((syncSigBackPort n).query (.inject recipient ch)).length := by
  change _ ≤ (encSilentOption (encSum (encFinEnum (Fin n))
    (encProd (encFinEnum (Fin n)) (encSyncSigChain n))) (some (.inr (recipient, ch)))).length
  enc_len

/-- Exact encoded bit length of a `syncSigPartyPort n` reply. -/
theorem length_syncSigPartyPort_reply {n : ℕ} [NeZero n] (r : Option (SyncSigOut n (List Bool))) :
    ((syncSigPartyPort n).reply r).length =
      match r with
      | none => 0
      | some .ack => 1
      | some (.inbox rd chains) => 2 * (encNat rd).length + (encChainSet n chains).length + 3 := by
  rcases r with _ | (_ | _)
  · change (encSilentOption (encSilentOption (encProd encNat (encChainSet n))) none).length = 0
    enc_len
  · change (encSilentOption (encSilentOption (encProd encNat (encChainSet n)))
      (some (some (_, _)))).length = _
    enc_len
  · change (encSilentOption (encSilentOption (encProd encNat (encChainSet n))) (some none)).length =
      1
    enc_len

/-- Exact encoded bit length of a `syncSigBackPort n` reply. -/
theorem length_syncSigBackPort_reply {n : ℕ} [NeZero n] (r : SyncSigBackR n (List Bool)) :
    ((syncSigBackPort n).reply r).length =
      match r with
      | .partyView rd _ outbox => 2 * (encNat rd).length + (encChainSet n outbox).length + 5
      | .injected _ => 3
      | .advanced _ => 3 := by
  rcases r with ⟨_, _, _⟩ | _ | _
  · change (encSum (encProd encNat (encProd encBool (encChainSet n))) (encSum encBool encBool)
      (.inl (_, _, _))).length = _
    enc_len
  · change (encSum (encProd encNat (encProd encBool (encChainSet n))) (encSum encBool encBool)
      (.inr (.inl _))).length = 3
    enc_len
  · change (encSum (encProd encNat (encProd encBool (encChainSet n))) (encSum encBool encBool)
      (.inr (.inr _))).length = 3
    enc_len

/-! ### Checked round-trip and length pins -/

private example :
    let ch : SyncSigChain 2 (List Bool) := ⟨[true, false, true], [0, 1]⟩
    let dP := (syncSigPartyPort 2).queryDecoder.decode
    let dB := (syncSigBackPort 2).queryDecoder.decode
    dP ((syncSigPartyPort 2).query (0, .sendRound 5 {ch})) = (0, .sendRound 5 {ch}) ∧
      dP ((syncSigPartyPort 2).query (1, .readInbox)) = (1, .readInbox) ∧
      dB ((syncSigBackPort 2).query (.inject 1 ch)) = .inject 1 ch ∧
      dB ((syncSigBackPort 2).query .advanceRound) = .advanceRound ∧
      ((syncSigPartyPort 2).reply (some .ack)).length = 1 ∧
      ((syncSigBackPort 2).reply (.injected false)).length = 3 ∧
      ((syncSigBackPort 2).reply (.advanced true)).length = 3 :=
  ⟨(syncSigPartyPort 2).queryDecoder.decode_enc _,
    (syncSigPartyPort 2).queryDecoder.decode_enc _,
    (syncSigBackPort 2).queryDecoder.decode_enc _,
    (syncSigBackPort 2).queryDecoder.decode_enc _,
    length_syncSigPartyPort_reply (some .ack),
    length_syncSigBackPort_reply (.injected false),
    length_syncSigBackPort_reply (.advanced true)⟩

end Cslib.Crypto.Protocols.UC

end
