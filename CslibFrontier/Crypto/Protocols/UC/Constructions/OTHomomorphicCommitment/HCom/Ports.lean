/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Protocol
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Tactic.EncLen

/-!
# Certified Binary Word Port for the `fotFixedLen`-Hybrid Commitment Protocol

This module defines the total, polynomial-time-decodable binary `WordPort` presentation
`hComNetPort` of the outer network interface (`HComNetQ` / `HComNetR`) of the `fotFixedLen`-hybrid
XOR-homomorphic commitment protocol `hComHybrid0` (#1212).

Every slot index `id : ℕ` uses binary `encNat` (`Decoder.nat`), every linear-combination list
`ids : List ℕ` uses framed `encList encNat`, and every bit string uses `encBits`. Party inputs and
outputs reuse `hcomPartyPort`.

The length lemmas bound the slot indices that a commit or opening query carries by the length of
the encoded query, and bound the encoded honest setup response by an explicit polynomial in `κ`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HCom.encSetupResp`, `setupRespDecoder`: framed encoding and total
  decoder of the setup-check response.
* `Cslib.Crypto.Protocols.UC.HCom.encHComNetQ`, `hComNetQDecoder`, `hComNetQEquiv`,
  `encHComNetR`, `hComNetRDecoder`, `hComNetREquiv`: binary sum encodings, total decoders, and
  equivalences of the outer network queries and replies.
* `Cslib.Crypto.Protocols.UC.hComNetPort`: word port of the outer network interface.

## Main results

* `Cslib.Crypto.Protocols.UC.length_sendSetupResp_le_hComNetPort`,
  `Cslib.Crypto.Protocols.UC.length_sendCommit_le_hComNetPort`,
  `Cslib.Crypto.Protocols.UC.length_recvCommit_le_hComNetPort`,
  `Cslib.Crypto.Protocols.UC.length_sendOpen_le_hComNetPort`,
  `Cslib.Crypto.Protocols.UC.length_recvOpen_le_hComNetPort`: payload bounds for the queries whose
  slot indices or challenge lists the parties inspect or store.
* `Cslib.Crypto.Protocols.UC.length_encSetupResp_mkSetupResp_le`: encoded-length bound for the
  honest setup response.
* `Cslib.Crypto.Protocols.UC.length_enc_of_lookup_eq_some`: encoded-value length bound from a
  framed association-list lookup hit.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

namespace HCom

/-! ### Codecs and total decoders for the outer network interface -/

/-- Framed encoding of a setup response: the claimed bits `ys` as a framed bit string, followed by
the framed list of tag vectors. -/
dec_structure encSetupResp setupRespDecoder : SetupResp where
  ys : Decoder.bits,
  tags : (Decoder.list Decoder.bits)

/-- Right-nested sum encoding (binary `encNat` slots, framed lists), total decoder, and equivalence
for `HComNetQ`. -/
dec_inductive encHComNetQ hComNetQDecoder hComNetQEquiv : HComNetQ where
  | startCommitterSetup
  | startVerifierSetup
  | sendSetupChallenge
  | sendSetupResponse : (Decoder.list Decoder.bits)
  | verifySetup : setupRespDecoder
  | sendCommit : Decoder.nat
  | recvCommit : Decoder.nat, Decoder.bool
  | sendOpen : (Decoder.list Decoder.nat)
  | recvOpen : (Decoder.list Decoder.nat), Decoder.bool, Decoder.bits

/-- Right-nested sum encoding (tagged options, framed lists), total decoder, and equivalence for
`HComNetR`. -/
dec_inductive encHComNetR hComNetRDecoder hComNetREquiv : HComNetR where
  | challenge : (Decoder.option (Decoder.list Decoder.bits))
  | setupResp : (Decoder.option setupRespDecoder)
  | commitBit : (Decoder.option Decoder.bool)
  | openMsg : (Decoder.option (Decoder.pair Decoder.bool Decoder.bits))
  | ack

end HCom

open HCom

/-- Word port for the outer network interface of `hComHybrid0`. -/
@[expose] def hComNetPort : WordPort HComNetQ HComNetR :=
  .ofDecoder hComNetQDecoder hComNetRDecoder

/-! ### Query-payload length bounds -/

/-- The challenge vector list of a `sendSetupResponse` query fits inside the encoded query. -/
theorem length_sendSetupResp_le_hComNetPort (es : List (List Bool)) :
    (encList encBits es).length ≤ (hComNetPort.query (.sendSetupResponse es)).length := by
  change _ ≤ (encHComNetQ (.sendSetupResponse es)).length
  rw [encHComNetQ_apply]
  enc_len [encHComNetQ_toSum]

/-- The slot index of a `sendCommit` query fits inside the encoded query. -/
theorem length_sendCommit_le_hComNetPort (id : ℕ) :
    (encNat id).length ≤ (hComNetPort.query (.sendCommit id)).length := by
  change _ ≤ (encHComNetQ (.sendCommit id)).length
  rw [encHComNetQ_apply]
  enc_len [encHComNetQ_toSum]

/-- The slot index of a `recvCommit` query fits inside the encoded query. -/
theorem length_recvCommit_le_hComNetPort (id : ℕ) (d : Bool) :
    (encNat id).length ≤ (hComNetPort.query (.recvCommit id d)).length := by
  change _ ≤ (encHComNetQ (.recvCommit id d)).length
  rw [encHComNetQ_apply]
  enc_len [encHComNetQ_toSum]

/-- The index list of a `sendOpen` query fits inside the encoded query. -/
theorem length_sendOpen_le_hComNetPort (ids : List ℕ) :
    (encList encNat ids).length ≤ (hComNetPort.query (.sendOpen ids)).length := by
  change _ ≤ (encHComNetQ (.sendOpen ids)).length
  rw [encHComNetQ_apply]
  enc_len [encHComNetQ_toSum]

/-- The index list of a `recvOpen` query fits inside the encoded query. -/
theorem length_recvOpen_le_hComNetPort (ids : List ℕ) (y : Bool) (tag : List Bool) :
    (encList encNat ids).length ≤ (hComNetPort.query (.recvOpen ids y tag)).length := by
  change _ ≤ (encHComNetQ (.recvOpen ids y tag)).length
  rw [encHComNetQ_apply]
  enc_len [encHComNetQ_toSum]

/-! ### Honest setup-response length bound -/

/-- The honest setup response encodes in at most `κ * (8 * κ + 3) + 1` bits, independently of
`cap`. -/
theorem length_encSetupResp_mkSetupResp_le (c κ : ℕ) (r : List Bool) (m0s es : List (List Bool)) :
    (encSetupResp (mkSetupResp c κ r m0s es)).length ≤ κ * (8 * κ + 3) + 1 := by
  have h : (encList encBits (mkSetupResp c κ r m0s es).tags).length ≤ κ * (2 * (4 * κ) + 1) :=
    length_encList_le_mul encBits (by simp [mkSetupResp]) fun t ht => by
      simp only [mkSetupResp, List.mem_ofFn] at ht
      obtain ⟨_, rfl⟩ := ht
      simp
  have hy : (mkSetupResp c κ r m0s es).ys.length = κ := by simp [mkSetupResp]
  have hk : κ * (8 * κ + 3) = κ * (2 * (4 * κ) + 1) + 2 * κ := by ring
  rw [encSetupResp_apply, hk]
  enc_len [encSetupRespFields, h, hy]

/-- Looking up a key in a framed association list bounds the matching value's encoding length by
`2 * (ev v).length + 1 ≤ (encList (encProd ek ev) l).length`. -/
theorem length_enc_of_lookup_eq_some {K V : Type} [BEq K] [LawfulBEq K]
    (ek : K ↪ List Bool) (ev : V ↪ List Bool) {l : List (K × V)} {k : K} {v : V}
    (h : l.lookup k = some v) :
    2 * (ev v).length + 1 ≤ (encList (encProd ek ev) l).length := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp only [Turing.MultiTapeTM.length_encList, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons, Cslib.Encoding.length_encProd]
  omega

end Cslib.Crypto.Protocols.UC

end
