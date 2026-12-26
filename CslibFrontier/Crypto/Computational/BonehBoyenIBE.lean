/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Tactic.SuppCases

/-!
# The Boneh–Boyen `BB₁` identity-based encryption scheme

This module defines the Boneh–Boyen `BB₁` identity-based encryption scheme over an asymmetric
(Type-3) pairing `e : G₀ × G₁ → G_T` of prime order `q` (`Cslib.Crypto.PairingGroupFamily`), with
identities in `ZMod q` and messages in `G_T`, and the simulator of its selective-identity security
reduction to the Decision Bilinear Diffie–Hellman assumption (`PairingGroupFamily.DecisionBDH`).

With generators `g₀, g₁, g_T = e(g₀, g₁)`, the scheme is:

* **Setup**: draw `α, β, δ`; the master public key is `(u₁, h₁, T) = (α • g₁, δ • g₁,
  (α * β) • g_T)` and the master secret key is `(α, β, δ)`.
* **KeyGen** for `id`: draw `r`; the key is `((α * β + r * (id * α + δ)) • g₀, r • g₀) ∈ G₀ × G₀`.
* **Encrypt** `m ∈ G_T` to `id`: draw `s`; the ciphertext is
  `(s • g₁, s • (id • u₁ + h₁), s • T + m) ∈ G₁ × G₁ × G_T`.
* **Decrypt** `(sk₀, sk₁)` and `(c₀, c₁, c₂)`: return `c₂ - (e(sk₀, c₀) - e(sk₁, c₁))`.

Additively, this is the scheme of [BonehBoyen2004], with `g₂ = β • g` and `h = δ • g`
written in the source groups of an asymmetric pairing so that every value of the security
reduction is computable from a Decision BDH tuple `(α • g₀, α • g₁, β • g₀, γ • g₁, z)`. This
development is an **unregistered step** after [BonehBoyen2004] (the primary EUROCRYPT 2004 PDF
was not inspected locally, so no internal section or theorem locators are asserted; registration is
tracked under `#5739`).

## Main definitions

* `BB1MPK`, `BB1MSK`, `BB1SK`, `BB1CT`: typed master public/secret keys, identity secret keys, and
  ciphertexts.
* `bb1TypedIBEWith`, `bb1TypedIBE`: the typed scheme over a fixed group, with an arbitrary exponent
  sampler or exact uniform exponents.
* `isCanonicalIdWord`: the canonical binary words of identities in `ZMod q`.
* `decBB1MPK`, `decBB1MSK`, `decBB1SK`, `decBB1CT`: strict polynomial-time partial decoders for
  master public keys, master secret keys, identity secret keys, and ciphertexts given a
  `PartialDecoder P.G₀.encDesc`.
* `bb1WordDecrypt`: computable word-level decryption using `decBB1SK` and `decBB1CT`.
* `bb1WordIBE`: the word-level family of schemes (`Cslib.Crypto.Encryption.WordIBE`) over a
  `BiDecodablePairingGroupFamily`, a descriptor decoder `decDesc : PartialDecoder P.G₀.encDesc`,
  a `G_T` membership test `isElemT`, and a group generator `gen`, drawing all exponents via
  `sampleExp` and enforcing canonical framing, canonical identity, subgroup, and `G_T` validation
  across key generation, encryption, and decryption.
* `bb1Valid`: computable challenge-admissibility predicate (canonical MPK framing, one canonical
  identity, two `G_T` messages).
* `bb1SimBase`, `bb1SimHandler`, `bb1SelectiveToDBDH`: the simulated identity base, simulated key
  oracle, and Decision BDH distinguisher of the selective-identity reduction ([BonehBoyen2004]).

## Main results

* `bb1TypedIBEWith_correct`, `bb1TypedIBE_correct`: correctness with zero error
  ([BonehShoup2023], Definition 15.8).
* `bb1WordIBE_correct`: unconditional word-level correctness for every prime order `q` (including
  `q = 2`), every canonical identity word (including `ofBits w * a + δ ≡ 0 [MOD q]`), and every
  `G_T` message.
* `bb1EncryptWord_eq_none_iff`, `bb1WordIBE_encrypt_eq_pure_nil_of_invalid`,
  `eval_bb1WordIBE_encrypt`: rejection of invalid encryption inputs and exact evaluation of
  `(bb1WordIBE P decDesc isElemT gen n).encrypt` on honest master public keys, canonical
  identities, and valid `G_T` messages.
* `bb1WordIBE_keyGen_eq_pure_nil_of_invalid`: rejection of non-canonical identities with `pure []`.
* `bb1DecryptWord_eq_none_iff`, `bb1WordIBE_decrypt_eq_none_iff`: exact rejection of non-subgroup
  `G₀` secret-key components, non-subgroup `G₁` ciphertext components, and non-`G_T` payload words
  `c₂`.
* `isCanonicalIdWord_injective`: distinct canonical words name distinct identities.

## References

* [D. Boneh, X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004, pp. 223–238][BonehBoyen2004].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.4, 15.6.1–15.6.2, and 15.6.3.2.
-/

public section

namespace Cslib.Crypto.BonehBoyenIBE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

section Base

variable (P : PairingGroupFamily)

/-! ### The typed scheme over a fixed group -/

/-- Master public key `(u₁, h₁, T) = (α • g₁, δ • g₁, (α * β) • g_T)`. -/
@[ext]
structure BB1MPK (d : P.G₀.Desc) where
  /-- Public element `u₁ = α • g₁ ∈ G₁`. -/
  u₁ : P.G₁.Carrier d
  /-- Blinding element `h₁ = δ • g₁ ∈ G₁`. -/
  h₁ : P.G₁.Carrier d
  /-- Target pairing element `T = (α * β) • g_T ∈ G_T`. -/
  targetT : P.GT.Carrier d

/-- Master secret key `(α, β, δ)`. -/
@[ext]
structure BB1MSK (d : P.G₀.Desc) where
  /-- Master exponent `α`. -/
  α : ZMod (P.G₀.order d)
  /-- Master exponent `β`. -/
  β : ZMod (P.G₀.order d)
  /-- Blinding exponent `δ`. -/
  δ : ZMod (P.G₀.order d)

/-- Identity secret key `(sk₀, sk₁) ∈ G₀ × G₀`. -/
@[ext]
structure BB1SK (d : P.G₀.Desc) where
  /-- Primary decryption component `(α * β + r * (id * α + δ)) • g₀`. -/
  sk₀ : P.G₀.Carrier d
  /-- Randomness component `r • g₀`. -/
  sk₁ : P.G₀.Carrier d

/-- Ciphertext `(c₀, c₁, c₂) ∈ G₁ × G₁ × G_T`. -/
@[ext]
structure BB1CT (d : P.G₀.Desc) where
  /-- Ephemeral base component `s • g₁ ∈ G₁`. -/
  c₀ : P.G₁.Carrier d
  /-- Identity-bound component `s • (id • u₁ + h₁) ∈ G₁`. -/
  c₁ : P.G₁.Carrier d
  /-- Masked message component `s • T + m ∈ G_T`. -/
  c₂ : P.GT.Carrier d

/-- The master public key `(α • g₁, δ • g₁, (α * β) • g_T)` of the master secret key
`(α, β, δ)`. -/
@[expose] def bb1MPKOf {d : P.G₀.Desc} (msk : BB1MSK P d) : BB1MPK P d where
  u₁ := msk.α • P.G₁.generator d
  h₁ := msk.δ • P.G₁.generator d
  targetT := (msk.α * msk.β) • P.GT.generator d

/-- The secret key `((α * β + r * (id * α + δ)) • g₀, r • g₀)` for `id` with randomness `r`. -/
@[expose] def bb1SecretKey {d : P.G₀.Desc} (msk : BB1MSK P d) (id r : ZMod (P.G₀.order d)) :
    BB1SK P d where
  sk₀ := (msk.α * msk.β + r * (id * msk.α + msk.δ)) • P.G₀.generator d
  sk₁ := r • P.G₀.generator d

/-- The ciphertext `(s • g₁, s • (id • u₁ + h₁), s • T + m)` of `m` to `id` with randomness
`s`. -/
@[expose] def bb1Ciphertext {d : P.G₀.Desc} (mpk : BB1MPK P d) (id s : ZMod (P.G₀.order d))
    (m : P.GT.Carrier d) : BB1CT P d where
  c₀ := s • P.G₁.generator d
  c₁ := s • (id • mpk.u₁ + mpk.h₁)
  c₂ := s • mpk.targetT + m

/-- Decryption `c₂ - (e(sk₀, c₀) - e(sk₁, c₁))`. -/
@[expose] def bb1Decrypt {d : P.G₀.Desc} (sk : BB1SK P d) (ct : BB1CT P d) : P.GT.Carrier d :=
  ct.c₂ - (P.pair d sk.sk₀ ct.c₀ - P.pair d sk.sk₁ ct.c₁)

/-- **Exact decryption**: for all exponents, decrypting an encryption of `m` to `id` with a key for
`id` returns `m`. -/
theorem bb1Decrypt_ciphertext {d : P.G₀.Desc} (msk : BB1MSK P d)
    (id r s : ZMod (P.G₀.order d)) (m : P.GT.Carrier d) :
    bb1Decrypt P (bb1SecretKey P msk id r) (bb1Ciphertext P (bb1MPKOf P msk) id s m) = m := by
  obtain ⟨a, b, δ⟩ := msk
  simp only [bb1Decrypt, bb1SecretKey, bb1Ciphertext, bb1MPKOf, smul_smul, ← add_smul]
  rw [P.pair_smul_generator_smul_generator, P.pair_smul_generator_smul_generator]
  have h : (s * (a * b)) • P.GT.generator d -
      (((a * b + r * (id * a + δ)) * s) • P.GT.generator d -
        (r * (s * (id * a + δ))) • P.GT.generator d) = 0 := by
    rw [← sub_smul, ← sub_smul]
    exact (congrArg (· • P.GT.generator d) (by ring)).trans (zero_smul _ _)
  rw [add_sub_right_comm, h, zero_add]

/-- The typed `BB₁` scheme over the group with parameters `d`, drawing every exponent from
`sample`. -/
@[expose] noncomputable def bb1TypedIBEWith (d : P.G₀.Desc)
    (sample : ProbComp (ZMod (P.G₀.order d))) :
    IBE (BB1MPK P d) (BB1MSK P d) (ZMod (P.G₀.order d)) (BB1SK P d) (P.GT.Carrier d)
      (BB1CT P d) where
  setup := do
    let a ← sample
    let b ← sample
    let δ ← sample
    let msk : BB1MSK P d := ⟨a, b, δ⟩
    return (bb1MPKOf P msk, msk)
  keyGen msk id := (fun r => bb1SecretKey P msk id r) <$> sample
  encrypt mpk id m := (fun s => bb1Ciphertext P mpk id s m) <$> sample
  decrypt sk ct := some (bb1Decrypt P sk ct)

/-- **Correctness of `BB₁`** with zero error ([BonehShoup2023], Definition 15.8), for every
exponent sampler. -/
theorem bb1TypedIBEWith_correct (d : P.G₀.Desc) (sample : ProbComp (ZMod (P.G₀.order d))) :
    (bb1TypedIBEWith P d sample).Correct := by
  intro keys hkeys id m sk hsk c hc
  simp only [bb1TypedIBEWith] at hkeys hsk hc
  supp_cases hkeys with ⟨a, -, b, -, δ, -, rfl⟩
  supp_cases hsk with ⟨r, -, rfl⟩
  supp_cases hc with ⟨s, -, rfl⟩
  exact congrArg some (bb1Decrypt_ciphertext P ⟨a, b, δ⟩ id r s m)

/-- The typed `BB₁` scheme with exact uniform exponents. -/
@[expose] noncomputable def bb1TypedIBE (d : P.G₀.Desc) :
    IBE (BB1MPK P d) (BB1MSK P d) (ZMod (P.G₀.order d)) (BB1SK P d) (P.GT.Carrier d)
      (BB1CT P d) :=
  bb1TypedIBEWith P d ($ᵗ ZMod (P.G₀.order d))

/-- Correctness of the typed scheme with uniform exponents. -/
theorem bb1TypedIBE_correct (d : P.G₀.Desc) : (bb1TypedIBE P d).Correct :=
  bb1TypedIBEWith_correct P d _

/-! ### Canonical identity words -/

/-- A word is a canonical identity word for `ZMod q` when it is the binary encoding `encNat k` of
some `k < q`. Identity words are compared as words by `Encryption.privateIBEGameOn`, so the
scheme accepts only canonical words, which name distinct identities
(`isCanonicalIdWord_injective`). -/
@[expose] def isCanonicalIdWord (q : ℕ) (w : List Bool) : Bool :=
  (encNat (ofBits w) == w) && decide (ofBits w < q)

/-- Unfolding `isCanonicalIdWord`. -/
theorem isCanonicalIdWord_iff {q : ℕ} {w : List Bool} :
    isCanonicalIdWord q w = true ↔ encNat (ofBits w) = w ∧ ofBits w < q := by
  simp [isCanonicalIdWord]

/-- The canonical word `encNat x.val` of an identity `x : ZMod q`. -/
theorem isCanonicalIdWord_encNat_val {q : ℕ} [NeZero q] (x : ZMod q) :
    isCanonicalIdWord q (encNat x.val) = true :=
  isCanonicalIdWord_iff.2 ⟨by rw [ofBits_encNat], by rw [ofBits_encNat]; exact ZMod.val_lt x⟩

/-- **Canonical words name distinct identities**: two canonical words for the same element of
`ZMod q` are equal. -/
theorem isCanonicalIdWord_injective {q : ℕ} {w₁ w₂ : List Bool}
    (h₁ : isCanonicalIdWord q w₁ = true) (h₂ : isCanonicalIdWord q w₂ = true)
    (h : (ofBits w₁ : ZMod q) = ofBits w₂) : w₁ = w₂ := by
  obtain ⟨he₁, hl₁⟩ := isCanonicalIdWord_iff.1 h₁
  obtain ⟨he₂, hl₂⟩ := isCanonicalIdWord_iff.1 h₂
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hl₁, Nat.mod_eq_of_lt hl₂] at h
  rw [← he₁, ← he₂, h]

/-! ### Word encodings -/

/-- Right-nested product encoding of a master public key `(d, u₁, h₁, T)` as encoded group words;
`d`, `u₁`, and `h₁` are length-delimited (`encProd`) and `T` is trailing. -/
abbrev encBB1MPK : P.G₀.Desc × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))

/-- Right-nested product encoding of a master secret key `(d, α, β, δ)` with binary exponents
(`encNat`); `d`, `α`, and `β` are length-delimited (`encProd`) and `δ` is trailing. -/
abbrev encBB1MSK : P.G₀.Desc × ℕ × ℕ × ℕ ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encNat (encProd encNat encNat))

/-- Right-nested product encoding of an identity secret key `(d, sk₀, sk₁)` as encoded group words;
`d` and `sk₀` are length-delimited (`encProd`) and `sk₁` is trailing. -/
abbrev encBB1SK : P.G₀.Desc × List Bool × List Bool ↪ List Bool :=
  encProd P.G₀.encDesc (encProd encBits encBits)

/-- Right-nested product encoding of a ciphertext `(c₀, c₁, c₂)` as encoded group words; `c₀` and
`c₁` are length-delimited (`encProd`) and `c₂` is trailing. -/
abbrev encBB1CT : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Strict polynomial-time partial decoder for master public key words (`encBB1MPK P`). -/
@[expose] def decBB1MPK (decDesc : PartialDecoder P.G₀.encDesc) : PartialDecoder (encBB1MPK P) :=
  PartialDecoder.pair decDesc
    (PartialDecoder.pair (.ofDecoder Decoder.bits)
      (PartialDecoder.pair (.ofDecoder Decoder.bits) (.ofDecoder Decoder.bits)))

/-- Strict polynomial-time partial decoder for master secret key words (`encBB1MSK P`). -/
@[expose] def decBB1MSK (decDesc : PartialDecoder P.G₀.encDesc) : PartialDecoder (encBB1MSK P) :=
  PartialDecoder.pair decDesc
    (PartialDecoder.pair (.ofDecoder Decoder.nat)
      (PartialDecoder.pair (.ofDecoder Decoder.nat) (.ofDecoder Decoder.nat)))

/-- Strict polynomial-time partial decoder for identity secret key words (`encBB1SK P`). -/
@[expose] def decBB1SK (decDesc : PartialDecoder P.G₀.encDesc) : PartialDecoder (encBB1SK P) :=
  PartialDecoder.pair decDesc
    (PartialDecoder.pair (.ofDecoder Decoder.bits) (.ofDecoder Decoder.bits))

/-- Strict polynomial-time partial decoder for ciphertext words (`encBB1CT`). -/
@[expose] def decBB1CT : PartialDecoder encBB1CT :=
  PartialDecoder.pair (.ofDecoder Decoder.bits)
    (PartialDecoder.pair (.ofDecoder Decoder.bits) (.ofDecoder Decoder.bits))

/-- The master public key word of the exponents `(α, β, δ)`. -/
@[expose] def bb1MPKWord (d : P.G₀.Desc) (a b δ : ℕ) : List Bool :=
  let mpk := bb1MPKOf P ⟨(a : ZMod (P.G₀.order d)), (b : ZMod (P.G₀.order d)),
    (δ : ZMod (P.G₀.order d))⟩
  encBB1MPK P (d, P.G₁.encode d mpk.u₁, P.G₁.encode d mpk.h₁, P.GT.encode d mpk.targetT)

/-- The secret key word for identity `id` with randomness `r` under exponents `(α, β, δ)`. -/
@[expose] def bb1SKWord (d : P.G₀.Desc) (a b δ id r : ℕ) : List Bool :=
  let sk := bb1SecretKey P ⟨(a : ZMod (P.G₀.order d)), (b : ZMod (P.G₀.order d)),
    (δ : ZMod (P.G₀.order d))⟩ (id : ZMod (P.G₀.order d)) (r : ZMod (P.G₀.order d))
  encBB1SK P (d, P.G₀.encode d sk.sk₀, P.G₀.encode d sk.sk₁)

/-- The computable challenge-admissibility predicate of `BB₁`: the master public key decodes
canonically under `decDesc`, the two challenge identities are one canonical identity word for
`ZMod q`, and both messages are accepted by the `G_T` membership test `isElemT`. -/
@[expose] def bb1Valid (decDesc : PartialDecoder P.G₀.encDesc)
    (isElemT : P.G₀.Desc × List Bool → Bool) (_n : ℕ)
    (mpk : List Bool) (c₀ c₁ : List Bool × List Bool) : Bool :=
  match (decBB1MPK P decDesc).decode mpk with
  | some (d, _) =>
    (c₀.1 == c₁.1) && isCanonicalIdWord (P.G₀.order d) c₀.1 && isElemT (d, c₀.2) &&
      isElemT (d, c₁.2)
  | none => false

end Base

section WordScheme

variable (P : BiDecodablePairingGroupFamily)

/-- The ciphertext word of the message word `m` to the identity word `w` with randomness `s` over
a `BiDecodablePairingGroupFamily` and `G_T` membership test `isElemT`, computed with the encoded
group operations from the public key words `u₁, h₁, T`. Validates canonical identity `w`, canonical
`G₁` subgroup words `(u₁, h₁)`, and `G_T` membership of `(T, m)`, returning `none` otherwise. -/
@[expose] def bb1EncryptWord (isElemT : P.G₀.Desc × List Bool → Bool)
    (d : P.G₀.Desc) (u₁ h₁ T w m : List Bool) (s : ℕ) : Option (List Bool) :=
  let q := P.G₀.order d
  let base₁ := P.G₁.add (d, P.G₁.smul (d, ofBits w, u₁), h₁)
  if isCanonicalIdWord q w && P.isElem₁ (d, u₁) && P.isElem₁ (d, h₁) &&
      isElemT (d, T) && isElemT (d, m) then
    some (encBB1CT (P.G₁.smul (d, s, P.G₁.encode d (P.G₁.generator d)),
      P.G₁.smul (d, s, base₁),
      P.GT.add (d, P.GT.smul (d, s, T), m)))
  else none

/-- Decryption on unpacked words over a `BiDecodablePairingGroupFamily` and `G_T` membership test
`isElemT`: validates canonical `G₀` subgroup membership on `(sk₀, sk₁)`, canonical `G₁` subgroup
membership on `(c₀, c₁)`, and `G_T` membership on `c₂`, returning
`some (c₂ + (e(sk₁, c₁) + (q - 1) • e(sk₀, c₀)))` when valid and `none` otherwise. -/
@[expose] def bb1DecryptWord (isElemT : P.G₀.Desc × List Bool → Bool)
    (d : P.G₀.Desc) (sk₀ sk₁ c₀ c₁ c₂ : List Bool) : Option (List Bool) :=
  if P.isElem₀ (d, sk₀) && P.isElem₀ (d, sk₁) &&
      P.isElem₁ (d, c₀) && P.isElem₁ (d, c₁) &&
      isElemT (d, c₂) then
    some (P.GT.add (d, c₂, P.GT.add (d, P.pairEncoded (d, sk₁, c₁),
      P.GT.smul (d, P.G₀.order d - 1, P.pairEncoded (d, sk₀, c₀)))))
  else none

/-- Computable word-level decryption for `BB₁`: decodes framed secret-key and ciphertext words via
`decBB1SK` and `decBB1CT` and delegates to `bb1DecryptWord`, returning `none` on malformed framing,
non-subgroup source elements, or non-`G_T` payloads. -/
@[expose] def bb1WordDecrypt (decDesc : PartialDecoder P.G₀.encDesc)
    (isElemT : P.G₀.Desc × List Bool → Bool) (sk ct : List Bool) : Option (List Bool) :=
  match (decBB1SK P.toPairingGroupFamily decDesc).decode sk, decBB1CT.decode ct with
  | some (d, sk₀, sk₁), some (c₀, c₁, c₂) => bb1DecryptWord P isElemT d sk₀ sk₁ c₀ c₁ c₂
  | _, _ => none

/-- The word-level `BB₁` scheme family ([BonehBoyen2004]) over a `BiDecodablePairingGroupFamily`,
a strict descriptor decoder `decDesc`, a `G_T` membership test `isElemT`, and a group generator
`gen`: at security parameter `n`, the group parameters are drawn by `gen n` and all master, key,
and encryption exponents by `sampleExp n d`. Key generation and encryption fail closed with
`pure []` on malformed framing or invalid keys, identities, or messages, and decryption
(`bb1WordDecrypt`) fails closed with `none` on malformed framing, non-subgroup source elements, or
non-`G_T` payloads. -/
@[expose] noncomputable def bb1WordIBE (decDesc : PartialDecoder P.G₀.encDesc)
    (isElemT : P.G₀.Desc × List Bool → Bool) (gen : ℕ → ProbComp P.G₀.Desc) :
    Encryption.WordIBE (List Bool) := fun n =>
  { setup := do
      let d ← gen n
      let a ← P.G₀.sampleExp n d
      let b ← P.G₀.sampleExp n d
      let δ ← P.G₀.sampleExp n d
      return (bb1MPKWord P.toPairingGroupFamily d a b δ,
        encBB1MSK P.toPairingGroupFamily (d, a, b, δ))
    keyGen := fun msk w =>
      match (decBB1MSK P.toPairingGroupFamily decDesc).decode msk with
      | some (d, a, b, δ) =>
        if isCanonicalIdWord (P.G₀.order d) w then
          (fun r => bb1SKWord P.toPairingGroupFamily d a b δ (ofBits w) r) <$>
            P.G₀.sampleExp n d
        else pure []
      | none => pure []
    encrypt := fun mpk w m =>
      match (decBB1MPK P.toPairingGroupFamily decDesc).decode mpk with
      | some (d, u₁, h₁, T) =>
        if isCanonicalIdWord (P.G₀.order d) w && P.isElem₁ (d, u₁) && P.isElem₁ (d, h₁) &&
            isElemT (d, T) && isElemT (d, m) then
          (fun s => (bb1EncryptWord P isElemT d u₁ h₁ T w m s).getD []) <$>
            P.G₀.sampleExp n d
        else pure []
      | none => pure []
    decrypt := bb1WordDecrypt P decDesc isElemT }

/-! ### Word-level rejection and correctness -/

/-- Exact rejection characterization for `bb1EncryptWord`. -/
theorem bb1EncryptWord_eq_none_iff (isElemT : P.G₀.Desc × List Bool → Bool)
    (d : P.G₀.Desc) (u₁ h₁ T w m : List Bool) (s : ℕ) :
    bb1EncryptWord P isElemT d u₁ h₁ T w m s = none ↔
      ¬ (isCanonicalIdWord (P.G₀.order d) w = true ∧
        P.isElem₁ (d, u₁) = true ∧ P.isElem₁ (d, h₁) = true ∧
        isElemT (d, T) = true ∧ isElemT (d, m) = true) := by
  simp only [bb1EncryptWord, ite_eq_right_iff, reduceCtorEq, imp_false, Bool.and_eq_true, and_assoc]

/-- Exact rejection characterization for `bb1DecryptWord`. -/
theorem bb1DecryptWord_eq_none_iff (isElemT : P.G₀.Desc × List Bool → Bool)
    (d : P.G₀.Desc) (sk₀ sk₁ c₀ c₁ c₂ : List Bool) :
    bb1DecryptWord P isElemT d sk₀ sk₁ c₀ c₁ c₂ = none ↔
      ¬ (P.isElem₀ (d, sk₀) = true ∧ P.isElem₀ (d, sk₁) = true ∧
        P.isElem₁ (d, c₀) = true ∧ P.isElem₁ (d, c₁) = true ∧
        isElemT (d, c₂) = true) := by
  simp only [bb1DecryptWord, ite_eq_right_iff, reduceCtorEq, imp_false, Bool.and_eq_true, and_assoc]

/-- `(bb1WordIBE P decDesc isElemT gen n).keyGen` rejects non-canonical identities with
`pure []`. -/
theorem bb1WordIBE_keyGen_eq_pure_nil_of_invalid (decDesc : PartialDecoder P.G₀.encDesc)
    (isElemT : P.G₀.Desc × List Bool → Bool) (gen : ℕ → ProbComp P.G₀.Desc) (n : ℕ)
    (d : P.G₀.Desc) (a b δ : ℕ) (w : List Bool)
    (h : isCanonicalIdWord (P.G₀.order d) w = false) :
    (bb1WordIBE P decDesc isElemT gen n).keyGen (encBB1MSK P.toPairingGroupFamily (d, a, b, δ)) w =
      pure [] := by
  simp only [bb1WordIBE, PartialDecoder.decode_enc, h, Bool.false_eq_true, ↓reduceIte]

/-- `(bb1WordIBE P decDesc isElemT gen n).encrypt` rejects invalid identities, non-subgroup
public-key components, and non-`G_T` target or message words with `pure []`. -/
theorem bb1WordIBE_encrypt_eq_pure_nil_of_invalid (decDesc : PartialDecoder P.G₀.encDesc)
    (isElemT : P.G₀.Desc × List Bool → Bool) (gen : ℕ → ProbComp P.G₀.Desc) (n : ℕ)
    (d : P.G₀.Desc) (u₁ h₁ T w m : List Bool)
    (h : ¬ (isCanonicalIdWord (P.G₀.order d) w = true ∧
      P.isElem₁ (d, u₁) = true ∧ P.isElem₁ (d, h₁) = true ∧
      isElemT (d, T) = true ∧ isElemT (d, m) = true)) :
    (bb1WordIBE P decDesc isElemT gen n).encrypt
        (encBB1MPK P.toPairingGroupFamily (d, u₁, h₁, T)) w m = pure [] := by
  simp only [bb1WordIBE, PartialDecoder.decode_enc]
  rw [ite_eq_right]
  intro hc
  simp only [Bool.and_eq_true, and_assoc] at hc
  exact h hc

/-- Exact rejection characterization for `(bb1WordIBE P decDesc isElemT gen n).decrypt` on framed
key and ciphertext words. -/
theorem bb1WordIBE_decrypt_eq_none_iff (decDesc : PartialDecoder P.G₀.encDesc)
    (isElemT : P.G₀.Desc × List Bool → Bool) (gen : ℕ → ProbComp P.G₀.Desc) (n : ℕ)
    (d : P.G₀.Desc) (sk₀ sk₁ c₀ c₁ c₂ : List Bool) :
    (bb1WordIBE P decDesc isElemT gen n).decrypt (encBB1SK P.toPairingGroupFamily (d, sk₀, sk₁))
        (encBB1CT (c₀, c₁, c₂)) = none ↔
      ¬ (P.isElem₀ (d, sk₀) = true ∧ P.isElem₀ (d, sk₁) = true ∧
        P.isElem₁ (d, c₀) = true ∧ P.isElem₁ (d, c₁) = true ∧
        isElemT (d, c₂) = true) := by
  simp only [bb1WordIBE, bb1WordDecrypt, PartialDecoder.decode_enc, bb1DecryptWord_eq_none_iff]

/-- On an honest master public key for arbitrary exponents `a, b, δ`, a canonical identity word `w`,
and a valid `G_T` message word `m`, `(bb1WordIBE P decDesc isElemT gen n).encrypt` samples
`s ← sampleExp n d` and encrypts with `s` directly without falling back to `[]`. -/
theorem eval_bb1WordIBE_encrypt (decDesc : PartialDecoder P.G₀.encDesc)
    (isElemT : P.G₀.Desc × List Bool → Bool) (gen : ℕ → ProbComp P.G₀.Desc) (n : ℕ)
    (d : P.G₀.Desc) (a b δ : ℕ)
    (hT : isElemT (d, P.GT.encode d (((a : ZMod (P.G₀.order d)) * b) • P.GT.generator d)) = true)
    {w m : List Bool} (hw : isCanonicalIdWord (P.G₀.order d) w = true)
    (hm : isElemT (d, m) = true) :
    ProbComp.eval ((bb1WordIBE P decDesc isElemT gen n).encrypt
        (bb1MPKWord P.toPairingGroupFamily d a b δ) w m) =
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun s : ℕ =>
        encBB1CT (P.G₁.encode d ((s : ZMod (P.G₀.order d)) • P.G₁.generator d),
          P.G₁.encode d ((s : ZMod (P.G₀.order d)) •
            ((ofBits w : ZMod (P.G₀.order d)) •
              ((a : ZMod (P.G₀.order d)) • P.G₁.generator d) +
              (δ : ZMod (P.G₀.order d)) • P.G₁.generator d)),
          P.GT.add (d, P.GT.encode d
            ((s : ZMod (P.G₀.order d)) • (((a : ZMod (P.G₀.order d)) * b) • P.GT.generator d)),
            m)) := by
  simp only [bb1WordIBE, bb1MPKWord, bb1MPKOf, PartialDecoder.decode_enc, hw, hm,
    BiDecodablePairingGroupFamily.isElem₁, BiDecodablePairingGroupFamily.G₁Dec,
    DecodablePrimeOrderGroupFamily.isElem, P.decode₁_encode, Option.isSome_some, hT,
    Bool.and_self, ↓reduceIte, ProbComp.eval_map]
  refine PMF.map_congr_on_support _ _ _ fun s _ => ?_
  simp only [bb1EncryptWord, hw, hm, BiDecodablePairingGroupFamily.isElem₁,
    BiDecodablePairingGroupFamily.G₁Dec, DecodablePrimeOrderGroupFamily.isElem, P.decode₁_encode,
    Option.isSome_some, hT, P.G₁.smul_encode, P.G₁.add_encode, P.GT.smul_encode,
    Bool.and_self, ↓reduceIte, Option.getD_some]

private theorem bb1EncryptWord_eq (isElemT : P.G₀.Desc × List Bool → Bool)
    (hTcomplete : ∀ d (x : P.GT.Carrier d), isElemT (d, P.GT.encode d x) = true)
    (d : P.G₀.Desc) (a b δ s : ℕ) (w : List Bool) (x : P.GT.Carrier d)
    (hw : isCanonicalIdWord (P.G₀.order d) w = true) :
    let mpk := bb1MPKOf P.toPairingGroupFamily ⟨(a : ZMod (P.G₀.order d)),
      (b : ZMod (P.G₀.order d)), (δ : ZMod (P.G₀.order d))⟩
    let ct := bb1Ciphertext P.toPairingGroupFamily mpk (ofBits w : ZMod (P.G₀.order d))
      (s : ZMod (P.G₀.order d)) x
    bb1EncryptWord P isElemT d (P.G₁.encode d mpk.u₁) (P.G₁.encode d mpk.h₁)
        (P.GT.encode d mpk.targetT) w (P.GT.encode d x) s =
      some (encBB1CT (P.G₁.encode d ct.c₀, P.G₁.encode d ct.c₁, P.GT.encode d ct.c₂)) := by
  simp only [bb1EncryptWord, bb1Ciphertext, bb1MPKOf, hw, BiDecodablePairingGroupFamily.isElem₁,
    BiDecodablePairingGroupFamily.G₁Dec, DecodablePrimeOrderGroupFamily.isElem, P.decode₁_encode,
    Option.isSome_some, hTcomplete, P.G₁.smul_encode, P.G₁.add_encode, P.GT.smul_encode,
    P.GT.add_encode, Bool.and_self, ↓reduceIte]

private theorem bb1DecryptWord_eq (isElemT : P.G₀.Desc × List Bool → Bool)
    (hTcomplete : ∀ d (x : P.GT.Carrier d), isElemT (d, P.GT.encode d x) = true)
    (d : P.G₀.Desc) (sk : BB1SK P.toPairingGroupFamily d) (ct : BB1CT P.toPairingGroupFamily d) :
    bb1DecryptWord P isElemT d (P.G₀.encode d sk.sk₀) (P.G₀.encode d sk.sk₁)
        (P.G₁.encode d ct.c₀) (P.G₁.encode d ct.c₁) (P.GT.encode d ct.c₂) =
      some (P.GT.encode d (bb1Decrypt P.toPairingGroupFamily sk ct)) := by
  simp only [bb1DecryptWord, DecodablePairingGroupFamily.isElem₀,
    DecodablePairingGroupFamily.toDecodableG₀, BiDecodablePairingGroupFamily.isElem₁,
    BiDecodablePairingGroupFamily.G₁Dec, DecodablePrimeOrderGroupFamily.isElem, P.decode₀_encode,
    P.decode₁_encode, Option.isSome_some, hTcomplete,
    Bool.and_self, ↓reduceIte, P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode, bb1Decrypt]
  congr 2
  have hq : ((P.G₀.order d - 1 : ℕ) : ZMod (P.G₀.order d)) = -1 := by
    rw [Nat.cast_sub (NeZero.one_le), ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [hq, neg_one_smul]
  abel

/-- **Word-level correctness of `BB₁`**: every supported master key pair is honest with canonical
exponents `< P.G₀.order d`, and for every prime order `q` (including `q = 2`) and every canonical
identity word `w` (including `ofBits w * a + δ ≡ 0 [MOD q]`), every supported user key decrypts
every supported encryption of an encoded `G_T` element to that identity. -/
theorem bb1WordIBE_correct (decDesc : PartialDecoder P.G₀.encDesc)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (hTcomplete : ∀ d (x : P.GT.Carrier d), isElemT (d, P.GT.encode d x) = true)
    (gen : ℕ → ProbComp P.G₀.Desc) (n : ℕ) :
    ∀ keys ∈ (ProbComp.eval ((bb1WordIBE P decDesc isElemT gen n).setup)).support,
      ∃ d a b δ, a < P.G₀.order d ∧ b < P.G₀.order d ∧ δ < P.G₀.order d ∧
        keys = (bb1MPKWord P.toPairingGroupFamily d a b δ,
          encBB1MSK P.toPairingGroupFamily (d, a, b, δ)) ∧
        ∀ w (x : P.GT.Carrier d), isCanonicalIdWord (P.G₀.order d) w = true →
          ∀ sk ∈ (ProbComp.eval ((bb1WordIBE P decDesc isElemT gen n).keyGen keys.2 w)).support,
            ∀ c ∈ (ProbComp.eval ((bb1WordIBE P decDesc isElemT gen n).encrypt keys.1 w
              (P.GT.encode d x))).support,
              (bb1WordIBE P decDesc isElemT gen n).decrypt sk c = some (P.GT.encode d x) := by
  intro keys hkeys
  simp only [bb1WordIBE] at hkeys
  supp_cases hkeys with ⟨d, -, a, ha, b, hb, δ, hδ, rfl⟩
  refine ⟨d, a, b, δ, P.G₀.lt_order_of_mem_support_sampleExp ha,
    P.G₀.lt_order_of_mem_support_sampleExp hb, P.G₀.lt_order_of_mem_support_sampleExp hδ,
    rfl, fun w x hw sk hsk c hc => ?_⟩
  simp only [bb1WordIBE, PartialDecoder.decode_enc, hw, ↓reduceIte] at hsk
  supp_cases hsk with ⟨r, -, rfl⟩
  simp only [bb1WordIBE, bb1MPKWord, bb1MPKOf, PartialDecoder.decode_enc, hw,
    BiDecodablePairingGroupFamily.isElem₁, BiDecodablePairingGroupFamily.G₁Dec,
    DecodablePrimeOrderGroupFamily.isElem, P.decode₁_encode, Option.isSome_some, hTcomplete,
    Bool.and_self, ↓reduceIte] at hc
  supp_cases hc with ⟨s, -, rfl⟩
  have hEnc := bb1EncryptWord_eq P isElemT hTcomplete d a b δ s w x hw
  dsimp only at hEnc
  conv_lhs at hEnc => simp only [bb1MPKOf]
  simp only [bb1WordIBE, bb1WordDecrypt, bb1SKWord, hEnc, Option.getD_some,
    PartialDecoder.decode_enc, bb1DecryptWord_eq P isElemT hTcomplete d, bb1Decrypt_ciphertext]

end WordScheme

/-! ### The selective-identity simulator -/

section Simulator

variable (P : PairingGroupFamily)

/-- The data of the simulated key oracle: the security parameter, the group parameters, the words
of `u₀ = α • g₀` and `v₀ = β • g₀`, the blinding exponent `δ` and the target identity word. -/
structure BB1SimCaller where
  /-- The security parameter. -/
  secParam : ℕ
  /-- The group parameters. -/
  groupParameters : P.G₀.Desc
  /-- The word of `u₀ = α • g₀`. -/
  leftZero : List Bool
  /-- The word of `v₀ = β • g₀`. -/
  rightZero : List Bool
  /-- The blinding exponent `δ` of `h₁ = δ • g₁ - id* • u₁`. -/
  blind : ℕ
  /-- The target identity word `id*`. -/
  target : List Bool

/-- Encoding of the simulator data: unary security parameter, group parameters, the two group
element words, the binary blinding exponent and the target word. -/
enc_structure encBB1SimCaller (P : PairingGroupFamily) : BB1SimCaller P where
  secParam : encUnary,
  groupParameters : (P.G₀.encDesc),
  leftZero : encBits,
  rightZero : encBits,
  blind : encNat,
  target : encBits

/-- `(id - id*) mod q` for identity words `w` and `t`. -/
@[expose] def bb1DiffNat (q : ℕ) (w t : List Bool) : ℕ :=
  (ofBits w % q + (q - ofBits t % q)) % q

/-- `(id - id*)⁻¹ mod q` for identity words `w` and `t`, by `PrimeOrderGroupFamily.extractNat`. -/
@[expose] def bb1InvNat (q : ℕ) (w t : List Bool) : ℕ :=
  PrimeOrderGroupFamily.extractNat q (ofBits w) 1 (ofBits t) 0

/-- The simulated `G₀` identity base `(id - id*) • u₀ + δ • g₀` for the identity word `w`. -/
@[expose] def bb1SimBase (c : BB1SimCaller P) (w : List Bool) : List Bool :=
  let d := c.groupParameters
  let q := P.G₀.order d
  P.G₀.add (d, P.G₀.smul (d, bb1DiffNat q w c.target, c.leftZero),
    P.G₀.smul (d, c.blind, P.G₀.encode d (P.G₀.generator d)))

/-- The simulated secret key word for the identity word `w ≠ id*` with randomness `r'`:
`(r' • ((id - id*) • u₀ + δ • g₀) - (δ * inv) • v₀, r' • g₀ - inv • v₀)` with
`inv = (id - id*)⁻¹`, a real key with randomness `r = r' - β * inv` ([BonehBoyen2004]). -/
@[expose] def bb1SimKeyWord (c : BB1SimCaller P) (w : List Bool) (r : ℕ) : List Bool :=
  let d := c.groupParameters
  let q := P.G₀.order d
  let g₀ := P.G₀.encode d (P.G₀.generator d)
  let inv := bb1InvNat q w c.target
  let base := bb1SimBase P c w
  encBB1SK P (d,
    P.G₀.add (d, P.G₀.smul (d, r, base), P.G₀.smul (d, q - c.blind * inv % q, c.rightZero)),
    P.G₀.add (d, P.G₀.smul (d, r, g₀), P.G₀.smul (d, q - inv % q, c.rightZero)))

/-- The simulated logging key oracle: a canonical identity word other than the target gets a
simulated key with randomness drawn by `sampleExp`; every other word gets the empty word. Every
queried word is logged, as by `Encryption.ibeKeyOracle`. -/
@[expose] noncomputable def bb1SimHandler (c : BB1SimCaller P) (request : Unit × List Bool)
    (log : List (List Bool)) : ProbComp (List Bool × List (List Bool)) :=
  if isCanonicalIdWord (P.G₀.order c.groupParameters) request.2 && !(request.2 == c.target) then
    (fun r => (bb1SimKeyWord P c request.2 r, request.2 :: log)) <$>
      P.G₀.sampleExp c.secParam c.groupParameters
  else pure ([], request.2 :: log)

/-- The simulated master public key word `(u₁, h₁, T) = (u₁, δ • g₁ - id* • u₁, e(v₀, u₁))`. -/
@[expose] def bb1SimMPKWord (d : P.G₀.Desc) (u₁ v₀ : List Bool) (δ : ℕ) (t : List Bool) :
    List Bool :=
  encBB1MPK P (d, u₁,
    P.G₁.add (d, P.G₁.smul (d, P.G₀.order d - ofBits t % P.G₀.order d, u₁),
      P.G₁.smul (d, δ, P.G₁.encode d (P.G₁.generator d))),
    P.pairEncoded (d, v₀, u₁))

/-- The simulated challenge ciphertext word `(w₁, δ • w₁, z + m)`. -/
@[expose] def bb1SimCTWord (d : P.G₀.Desc) (w₁ z m : List Bool) (δ : ℕ) : List Bool :=
  encBB1CT (w₁, P.G₁.smul (d, δ, w₁), P.GT.add (d, z, m))

/-- The Decision BDH distinguisher of the selective-identity reduction of `BB₁`
([BonehBoyen2004]), encrypting the message of pair `bit`. On `(u₀, u₁, v₀, w₁, z)`, it
draws the target identity word; if it is canonical, it draws `δ`, runs the message stage on the
simulated public key against `bb1SimHandler`, checks both messages with `isElemT`, runs the
guessing stage on the simulated challenge and returns the guess when the target was not queried. -/
@[expose] noncomputable def bb1SelectiveToDBDH (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) : P.DBDHDistinguisher :=
  fun n d u₀ u₁ v₀ w₁ z => do
    let t ← A.target n
    if isCanonicalIdWord (P.G₀.order d) t.1 then do
      let δ ← P.G₀.sampleExp n d
      let caller : BB1SimCaller P := ⟨n, d, P.G₀.encode d u₀, P.G₀.encode d v₀, δ, t.1⟩
      let (choice, log₁) ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (bb1SimHandler P caller))
        (A.choose n t.2 (bb1SimMPKWord P d (P.G₁.encode d u₁) (P.G₀.encode d v₀) δ t.1))).run []
      if isElemT (d, choice.msg₀) && isElemT (d, choice.msg₁) then do
        let ct := bb1SimCTWord P d (P.G₁.encode d w₁) (P.GT.encode d z)
          (if bit then choice.msg₁ else choice.msg₀) δ
        let (guess, log₂) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (bb1SimHandler P caller))
          (A.guess n choice.state ct)).run log₁
        return guess && !(log₂.contains t.1)
      else return false
    else return false

end Simulator

end Cslib.Crypto.BonehBoyenIBE
