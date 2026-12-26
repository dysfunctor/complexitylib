/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBGHIBE
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.PowerTable
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level BBG '05 HIBE scheme, correctness, and efficiency

This module equips the algebraic BBG '05 constant-size-ciphertext HIBE construction
(`Cslib.Crypto.BBGHIBE`) with canonical hierarchical identity validation (`bbgValidIDNat`,
`decodeValidBBGID`), structured word-level keys and ciphertexts (`BBGWordMPK`, `BBGWordMSK`,
`BBGWordSK`, `BBGWordCT`), word-level nonzero-exponent setup (`bbgWordSetup`), validated
key-generation (`bbgWordSecretKey`), delegation (`bbgWordDelegateDet`), and encryption
(`bbgWordEncryptDet`, `bbgWordEncrypt`), and `BiDecodablePairingGroupFamily` subgroup- and
non-identity-validated decryption (`bbgWordDecrypt`) built on `PrimeOrderGroupFamily.dotProductNat`
and `PrimeOrderGroupFamily.cappedAddFold`, exact decryption and delegation compatibility, and
uniform strict-PPT certificates (`isPPTOn_bbgWordSetup`, `computableInPolyTime_bbgWordDecrypt`).

The certified selective-ID IND-sID-CPA reduction and intermediate security step under the novel
asymmetric `BGWBroadcastEnc.DecisionBDHEHard` assumption live in
`CslibFrontier.Crypto.Computational.BBGHIBE.Security`.

## Main definitions

* `Cslib.Crypto.BBGHIBE.bbgValidIDNat`, `Cslib.Crypto.BBGHIBE.decodeValidBBGID`: canonical
  hierarchical identity validation and decoding.
* `Cslib.Crypto.BBGHIBE.BBGWordMPK`, `Cslib.Crypto.BBGHIBE.encBBGWordMPK`,
  `Cslib.Crypto.BBGHIBE.BBGWordMSK`, `Cslib.Crypto.BBGHIBE.encBBGWordMSK`,
  `Cslib.Crypto.BBGHIBE.BBGWordSK`, `Cslib.Crypto.BBGHIBE.encBBGWordSK`,
  `Cslib.Crypto.BBGHIBE.BBGWordCT`, `Cslib.Crypto.BBGHIBE.encBBGWordCT`: structured word-level
  keys and constant-size (3-element) ciphertexts.
* `Cslib.Crypto.BBGHIBE.bbgValidMSK`, `Cslib.Crypto.BBGHIBE.bbgWordMPKOf`,
  `Cslib.Crypto.BBGHIBE.bbgWordSetup`, `Cslib.Crypto.BBGHIBE.bbgWordSecretKey`,
  `Cslib.Crypto.BBGHIBE.bbgWordDelegateDet`, `Cslib.Crypto.BBGHIBE.bbgWordEncryptDet`,
  `Cslib.Crypto.BBGHIBE.bbgWordEncrypt`, `Cslib.Crypto.BBGHIBE.bbgWordDecrypt`: word-level BBG '05
  HIBE algorithms and master-secret validation.
* `Cslib.Crypto.BBGHIBE.bbgWordMPKOfTyped`, `Cslib.Crypto.BBGHIBE.bbgWordSKOfTyped`,
  `Cslib.Crypto.BBGHIBE.bbgTypedMSKOf`: bridges between typed and word-level BBG '05 objects.

## Main results

* `Cslib.Crypto.BBGHIBE.bbgValidIDNat_eq_true_iff`,
  `Cslib.Crypto.BBGHIBE.decodeValidBBGID_eq_some_iff`: correctness of canonical identity
  validation and decoding.
* `Cslib.Crypto.BBGHIBE.natCast_add_dotProductNat_eq_bbgIdSum`,
  `Cslib.Crypto.BBGHIBE.cappedAddFold_hash₀`, `Cslib.Crypto.BBGHIBE.cappedAddFold_hash₁`:
  algebraic bridge lemmas for modular dot-product and capped-fold identity hashes.
* `Cslib.Crypto.BBGHIBE.bbgValidMSK_eq_true_iff`,
  `Cslib.Crypto.BBGHIBE.mem_support_bbgWordSetup`: master-secret validation and nonzero support
  guarantees for `bbgWordSetup`.
* `Cslib.Crypto.BBGHIBE.bbgWordSecretKey_eq_none_of_invalid`,
  `Cslib.Crypto.BBGHIBE.bbgWordDelegateDet_eq_none_of_invalid`,
  `Cslib.Crypto.BBGHIBE.bbgWordEncryptDet_eq_none_of_invalid`,
  `Cslib.Crypto.BBGHIBE.bbgWordDecrypt_eq_none_of_invalid`: rejection of degenerate/zero scalars,
  out-of-depth, malformed-tail, non-canonical-identity, non-subgroup, and identity-element inputs.
* `Cslib.Crypto.BBGHIBE.bbgWordSecretKey_eq_of_valid`,
  `Cslib.Crypto.BBGHIBE.bbgWordEncryptDet_eq_of_valid`,
  `Cslib.Crypto.BBGHIBE.bbgWordDecrypt_encryptDet`,
  `Cslib.Crypto.BBGHIBE.bbgWordDelegateDet_eq`: word-level bridge characterizations, decryption
  correctness, and delegation compatibility with `bbgSecretKey`.
* `Cslib.Crypto.BBGHIBE.isPPTOn_bbgWordSetup`,
  `Cslib.Crypto.BBGHIBE.computableInPolyTime_bbgWordDecrypt`: uniform strict-PPT setup and
  polynomial-time decryption certificates.

## References

* [D. Boneh, X. Boyen, and E.-J. Goh, *Hierarchical Identity Based Encryption with Constant Size
  Ciphertext*][BonehBoyenGoh2005], EUROCRYPT 2005, LNCS 3494, pp. 440–456.
-/

public section

namespace Cslib.Crypto.BBGHIBE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

attribute [local fun_prop] PairingGroupFamily.computableInPolyTime_pairEncoded

/-! ### Canonical hierarchical identities and word-level helpers -/

section WordHelpers

/-- Boolean validity check for a natural-number BBG '05 hierarchical identity `ids`:
depth `ids.length ≤ ℓ` and every component in `{1, ..., q - 1}`. -/
@[expose] def bbgValidIDNat (q ℓ : ℕ) (ids : List ℕ) : Bool :=
  decide (ids.length ≤ ℓ) && ids.all (fun x => decide (0 < x ∧ x < q))

/-- Characterization of `bbgValidIDNat q ℓ ids = true`. -/
theorem bbgValidIDNat_eq_true_iff {q ℓ : ℕ} {ids : List ℕ} :
    bbgValidIDNat q ℓ ids = true ↔ ids.length ≤ ℓ ∧ ∀ x ∈ ids, 0 < x ∧ x < q := by
  simp [bbgValidIDNat]

/-- Decode a canonical valid BBG '05 hierarchical identity word: a canonical `encList encNat` word
encoding `ids : List ℕ` of length `≤ ℓ` with every component in `{1, ..., q - 1}`. -/
@[expose] def decodeValidBBGID (q ℓ : ℕ) (w : List Bool) : Option (List ℕ) :=
  ((PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)).decode w).elim none fun ids =>
    if bbgValidIDNat q ℓ ids then some ids else none

/-- Characterization of `decodeValidBBGID q ℓ w = some ids`. -/
theorem decodeValidBBGID_eq_some_iff {q ℓ : ℕ} {w : List Bool} {ids : List ℕ} :
    decodeValidBBGID q ℓ w = some ids ↔
      encList encNat ids = w ∧ ids.length ≤ ℓ ∧ ∀ x ∈ ids, 0 < x ∧ x < q := by
  let dec : PartialDecoder (encList encNat) :=
    PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)
  change (dec.decode w).elim none (fun ids =>
    if bbgValidIDNat q ℓ ids then some ids else none) = some ids ↔ _
  cases h : dec.decode w with
  | none =>
    simp only [Option.elim_none, reduceCtorEq, false_iff, not_and]
    intro heq
    rw [dec.decode_eq_none_iff] at h
    exact (h ⟨ids, heq⟩).elim
  | some ys =>
    have hys : encList encNat ys = w := (dec.decode_eq_some_iff w ys).mp h
    simp only [Option.elim_some]
    split_ifs with hc
    · obtain ⟨hlen, hall⟩ := bbgValidIDNat_eq_true_iff.mp hc
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨hys, hlen, hall⟩
      · rintro ⟨hw, _, _⟩
        exact (encList encNat).injective (hys.trans hw.symm)
    · simp only [false_iff]
      rintro ⟨hw, hlen, hall⟩
      have hyeq : ys = ids := (encList encNat).injective (hys.trans hw.symm)
      subst hyeq
      exact hc (bbgValidIDNat_eq_true_iff.mpr ⟨hlen, hall⟩)

/-- `decodeValidBBGID` is computable in polynomial time (binary `q`, unary `ℓ`). -/
@[fun_prop] theorem computableInPolyTime_decodeValidBBGID {γ : Type} {encIn : γ ↪ List Bool}
    {q ℓ : γ → ℕ} {w : γ → List Bool}
    (hq : ComputableInPolyTime q encIn encNat)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => decodeValidBBGID (q a) (ℓ a) (w a))
      encIn (encSilentOption (encList encNat)) := by
  have hdec : ComputableInPolyTime
      (fun a => (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)).decode (w a))
      encIn (encSilentOption (encList encNat)) :=
    (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)).computable.comp hw
  have htest : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (0 < p.2 ∧ p.2 < p.1))
      (encProd encNat encNat) encBool := by realize_ppt
  have hall : ComputableInPolyTime
      (fun p : γ × List ℕ => p.2.all fun x => decide (0 < x ∧ x < q p.1))
      (encProd encIn (encList encNat)) encBool :=
    ComputableInPolyTime.allWith htest (hq.comp (by fun_prop)) (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun p : γ × List ℕ =>
        decide (p.2.length ≤ ℓ p.1) && p.2.all fun x => decide (0 < x ∧ x < q p.1))
      (encProd encIn (encList encNat)) encBool :=
    (ComputableInPolyTime.unary_le' (by fun_prop) (hℓ.comp (by fun_prop))).bool_and' hall
  unfold decodeValidBBGID bbgValidIDNat
  exact hdec.optionElimWithInput (.const none)
    (ComputableInPolyTime.ite hcond
      ((ComputableInPolyTime.optionSome (encList encNat)).comp (by fun_prop)) (.const none))

/-- Casting `(δ : ZMod q) + dotProductNat q ids hs` into `ZMod q` equals `bbgIdSum` on
`ids.map Nat.cast` against `hs`. -/
theorem natCast_add_dotProductNat_eq_bbgIdSum (q δ : ℕ) (ids hs : List ℕ) :
    (δ : ZMod q) + (PrimeOrderGroupFamily.dotProductNat q ids hs : ZMod q) =
      bbgIdSum (δ : ZMod q) (fun i : Fin hs.length => (hs[i] : ZMod q)) (ids.map Nat.cast) := by
  rw [PrimeOrderGroupFamily.dotProductNat_cast, bbgIdSum_eq_sum_padID]
  congr 1
  induction ids generalizing hs with
  | nil => simp [bbgPadID]
  | cons a as ih =>
    cases hs with
    | nil => simp
    | cons b bs =>
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons, ih]
      simp only [List.length_cons, Fin.sum_univ_succ, bbgPadID, List.map_cons, Fin.getElem_fin,
        Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]

end WordHelpers

/-! ### Word-level BBG '05 HIBE scheme, correctness, and efficiency -/

section WordScheme

variable (P : PairingGroupFamily)

/-- Word-level BBG '05 master public key over `P`. -/
@[ext] structure BBGWordMPK where
  /-- Public pairing-group descriptor `d`. -/
  desc : P.G₀.Desc
  /-- Encoded `α • g₁ ∈ G₁`. -/
  u₁ : List Bool
  /-- Encoded `β • g₀ ∈ G₀`. -/
  g₂ : List Bool
  /-- Encoded `δ • g₀ ∈ G₀`. -/
  h₀Zero : List Bool
  /-- Encoded list `[h_0 • g₀, …, h_{ℓ-1} • g₀]` in `G₀`. -/
  hsZero : List (List Bool)
  /-- Encoded `δ • g₁ ∈ G₁`. -/
  h₀One : List Bool
  /-- Encoded list `[h_0 • g₁, …, h_{ℓ-1} • g₁]` in `G₁`. -/
  hsOne : List (List Bool)

/-- Structured bit-string encoding of `BBGWordMPK P`. -/
enc_structure encBBGWordMPK (P : PairingGroupFamily) : BBGWordMPK P where
  desc : P.G₀.encDesc,
  u₁ : encBits,
  g₂ : encBits,
  h₀Zero : encBits,
  hsZero : (encList encBits),
  h₀One : encBits,
  hsOne : (encList encBits)

/-- Word-level BBG '05 master secret key storing `d` and binary exponents `(α, β, δ, h)`. -/
@[ext] structure BBGWordMSK where
  /-- Public pairing-group descriptor `d`. -/
  desc : P.G₀.Desc
  /-- Master exponent `α`. -/
  αNat : ℕ
  /-- Master exponent `β`. -/
  βNat : ℕ
  /-- Base hash exponent `δ`. -/
  δNat : ℕ
  /-- Per-level hash exponents `[h_0, …, h_{ℓ-1}]`. -/
  hNats : List ℕ

/-- Structured bit-string encoding of `BBGWordMSK P`. -/
enc_structure encBBGWordMSK (P : PairingGroupFamily) : BBGWordMSK P where
  desc : P.G₀.encDesc,
  αNat : encNat,
  βNat : encNat,
  δNat : encNat,
  hNats : (encList encNat)

/-- Word-level BBG '05 secret key `(a₀, a₁, bs)` as encoded `G₀` words. -/
@[ext] structure BBGWordSK where
  /-- Primary decryption component `(α * β + r * bbgIdSum δ h ID) • g₀`. -/
  a₀ : List Bool
  /-- Randomness component `r • g₀`. -/
  a₁ : List Bool
  /-- Delegation tail components `(r * h (k + j)) • g₀`. -/
  bs : List (List Bool)

/-- Structured bit-string encoding of `BBGWordSK`. -/
enc_structure encBBGWordSK : BBGWordSK where
  a₀ : encBits,
  a₁ : encBits,
  bs : (encList encBits)

/-- Word-level BBG '05 constant-size (3-element) ciphertext `(c₀, c₁, c₂)`. -/
@[ext] structure BBGWordCT where
  /-- Ephemeral base component `s • g₁ ∈ G₁`. -/
  c₀ : List Bool
  /-- Identity-hash component `s • bbgHash₁ mpk ID ∈ G₁`. -/
  c₁ : List Bool
  /-- Masked message component `s • e(mpk.g₂, mpk.u₁) + m ∈ G_T`. -/
  c₂ : List Bool

/-- Structured bit-string encoding of `BBGWordCT`. -/
enc_structure encBBGWordCT : BBGWordCT where
  c₀ : encBits,
  c₁ : encBits,
  c₂ : encBits

/-- Boolean validity check for a word-level BBG '05 master secret key `msk`: every scalar
`αNat`, `βNat`, `δNat`, and each entry of `hNats` lies in `{1, ..., q - 1}`. -/
@[expose] def bbgValidMSK (msk : BBGWordMSK P) : Bool :=
  let q := P.G₀.order msk.desc
  decide (0 < msk.αNat ∧ msk.αNat < q) &&
    decide (0 < msk.βNat ∧ msk.βNat < q) &&
    decide (0 < msk.δNat ∧ msk.δNat < q) &&
    msk.hNats.all (fun h => decide (0 < h ∧ h < q))

/-- Characterization of `bbgValidMSK P msk = true`. -/
theorem bbgValidMSK_eq_true_iff {msk : BBGWordMSK P} :
    bbgValidMSK P msk = true ↔
      (0 < msk.αNat ∧ msk.αNat < P.G₀.order msk.desc) ∧
      (0 < msk.βNat ∧ msk.βNat < P.G₀.order msk.desc) ∧
      (0 < msk.δNat ∧ msk.δNat < P.G₀.order msk.desc) ∧
      ∀ h ∈ msk.hNats, 0 < h ∧ h < P.G₀.order msk.desc := by
  simp [bbgValidMSK, and_assoc]

/-- Derive the word-level BBG '05 master public key from `(d, α, β, δ, hs)`. -/
@[expose] def bbgWordMPKOf (d : P.G₀.Desc) (α β δ : ℕ) (hs : List ℕ) : BBGWordMPK P where
  desc := d
  u₁ := P.G₁.toFamily.smul (d, α, P.G₁.encode d (P.G₁.generator d))
  g₂ := P.G₀.smul (d, β, P.G₀.encode d (P.G₀.generator d))
  h₀Zero := P.G₀.smul (d, δ, P.G₀.encode d (P.G₀.generator d))
  hsZero := hs.map fun h => P.G₀.smul (d, h, P.G₀.encode d (P.G₀.generator d))
  h₀One := P.G₁.toFamily.smul (d, δ, P.G₁.encode d (P.G₁.generator d))
  hsOne := hs.map fun h => P.G₁.toFamily.smul (d, h, P.G₁.encode d (P.G₁.generator d))

/-- Word-level BBG '05 setup: draw `d ← gen n`, nonzero exponents `α, β, δ` and `depth n`
nonzero hash exponents in `{1, ..., q - 1}` via `sampleNonzeroExp n d`. -/
@[expose] noncomputable def bbgWordSetup (depth : ℕ → ℕ) (gen : ℕ → ProbComp P.G₀.Desc)
    (n : ℕ) : ProbComp (BBGWordMPK P × BBGWordMSK P) := do
  let d ← gen n
  let α ← P.G₀.sampleNonzeroExp n d
  let β ← P.G₀.sampleNonzeroExp n d
  let δ ← P.G₀.sampleNonzeroExp n d
  let hs ← OracleComp.replicate (depth n) (P.G₀.sampleNonzeroExp n d)
  return (bbgWordMPKOf P d α β δ hs, ⟨d, α, β, δ, hs⟩)

/-- Every key pair `(mpk, msk)` in the support of `bbgWordSetup` derives `mpk` from `msk` over a
descriptor supported by `gen n`, has `msk.hNats.length = depth n`, and satisfies
`bbgValidMSK P msk = true` (ruling out `α = 0`, `β = 0`, `δ = 0`, and zero hash exponents). -/
theorem mem_support_bbgWordSetup {depth : ℕ → ℕ} {gen : ℕ → ProbComp P.G₀.Desc} {n : ℕ}
    {mpk : BBGWordMPK P} {msk : BBGWordMSK P}
    (h : (mpk, msk) ∈ (ProbComp.eval (bbgWordSetup P depth gen n)).support) :
    msk.desc ∈ (ProbComp.eval (gen n)).support ∧
      mpk = bbgWordMPKOf P msk.desc msk.αNat msk.βNat msk.δNat msk.hNats ∧
      msk.hNats.length = depth n ∧
      bbgValidMSK P msk = true := by
  supp_cases h [bbgWordSetup] with ⟨d, hd, α, hα, β, hβ, δ, hδ, hs, hhs, rfl, rfl⟩
  obtain ⟨hlen, hall⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hhs
  have h1 {x : ℕ} (hx : x ∈ (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).support) :
      0 < x ∧ x < P.G₀.order d := by
    have ⟨hge, hlt⟩ := P.G₀.mem_support_sampleNonzeroExp n d hx
    exact ⟨hge, hlt⟩
  exact ⟨hd, rfl, hlen, (bbgValidMSK_eq_true_iff P).mpr
    ⟨h1 hα, h1 hβ, h1 hδ, fun x hx => h1 (hall x hx)⟩⟩

/-- Deterministic word-level BBG '05 secret key for `ids` with randomness `r`. Enforces valid
nonzero master secret exponents (`bbgValidMSK`), depth bounds and canonical nonzero identity
components (`bbgValidIDNat`), canonical nonzero randomness `0 < r < q`, non-vanishing identity
hash `idSum ≠ 0`, and non-identity primary component `(α * β + r * idSum) % q ≠ 0`, returning
`none` otherwise. -/
@[expose] def bbgWordSecretKey (msk : BBGWordMSK P) (ids : List ℕ) (r : ℕ) : Option BBGWordSK :=
  let d := msk.desc
  let q := P.G₀.order d
  let idSum := (msk.δNat + PrimeOrderGroupFamily.dotProductNat q ids msk.hNats) % q
  let a₀Exp := (msk.αNat * msk.βNat + r * idSum) % q
  if bbgValidMSK P msk && bbgValidIDNat q msk.hNats.length ids &&
      decide (0 < r ∧ r < q) && decide (idSum ≠ 0) && decide (a₀Exp ≠ 0) then
    let g₀ := P.G₀.encode d (P.G₀.generator d)
    some
      { a₀ := P.G₀.smul (d, a₀Exp, g₀)
        a₁ := P.G₀.smul (d, r, g₀)
        bs := (List.range (msk.hNats.length - ids.length)).map fun j =>
          P.G₀.smul (d, (r * msk.hNats.getD (ids.length + j) 0) % q, g₀) }
  else none

/-- `bbgWordSecretKey` returns `none` on invalid master secrets, over-depth or non-canonical/zero
identities, zero or non-canonical randomness `r`, vanishing identity hash, or vanishing `a₀`. -/
theorem bbgWordSecretKey_eq_none_of_invalid (msk : BBGWordMSK P) (ids : List ℕ) (r : ℕ)
    (hbad : bbgValidMSK P msk = false ∨
      msk.hNats.length < ids.length ∨
      (∃ x ∈ ids, x = 0 ∨ P.G₀.order msk.desc ≤ x) ∨
      r = 0 ∨ P.G₀.order msk.desc ≤ r ∨
      (msk.δNat + PrimeOrderGroupFamily.dotProductNat (P.G₀.order msk.desc) ids msk.hNats) %
        P.G₀.order msk.desc = 0 ∨
      (msk.αNat * msk.βNat + r *
        ((msk.δNat + PrimeOrderGroupFamily.dotProductNat (P.G₀.order msk.desc) ids msk.hNats) %
          P.G₀.order msk.desc)) % P.G₀.order msk.desc = 0) :
    bbgWordSecretKey P msk ids r = none := by
  dsimp only [bbgWordSecretKey]
  split_ifs with h
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hmsk, hids⟩, hr⟩, hsum⟩, ha0⟩
    obtain ⟨hlen, hall⟩ := bbgValidIDNat_eq_true_iff.mp hids
    rcases hbad with h1 | h2 | ⟨x, hx, hxbad⟩ | h4 | h5 | h6 | h7
    · rw [h1] at hmsk; exact Bool.false_ne_true hmsk
    · omega
    · have := hall x hx
      omega
    · omega
    · omega
    · exact hsum h6
    · exact ha0 h7
  · rfl

/-- Deterministic word-level BBG '05 delegation from `ids` to `ids ++ [idNext]` with
rerandomization `t`, using only `mpk` and `sk`. Enforces depth bounds
(`ids.length < mpk.hsZero.length`), exact tail length
`sk.bs.length = mpk.hsZero.length - ids.length`, canonical nonzero components in `{1, ..., q - 1}`
for `ids`, `idNext`, and `t`, non-identity
public-key/parent-key components, and non-identity delegated hash and output key components,
returning `none` otherwise. -/
@[expose] noncomputable def bbgWordDelegateDet (mpk : BBGWordMPK P) (ids : List ℕ) (sk : BBGWordSK)
    (idNext t : ℕ) : Option BBGWordSK :=
  let d := mpk.desc
  let q := P.G₀.order d
  let zero₀ := P.G₀.encode d 0
  if decide (ids.length < mpk.hsZero.length) &&
      (sk.bs.length == mpk.hsZero.length - ids.length) &&
      ids.all (fun x => decide (0 < x ∧ x < q)) &&
      decide (0 < idNext ∧ idNext < q) &&
      decide (0 < t ∧ t < q) &&
      (mpk.h₀Zero != zero₀) &&
      mpk.hsZero.all (fun w => w != zero₀) &&
      (sk.a₀ != zero₀) && (sk.a₁ != zero₀) then
    let hash₀ := P.G₀.cappedAddFold (P.G₀.elemLenBound d) d mpk.h₀Zero
      ((List.range ids.length).map fun i =>
        P.G₀.smul (d, ids.getD i 0, mpk.hsZero.getD i zero₀))
    let hNext := mpk.hsZero.getD ids.length zero₀
    let hashNext := P.G₀.add (d, hash₀, P.G₀.smul (d, idNext, hNext))
    let a₀' := P.G₀.add (d,
      P.G₀.add (d, sk.a₀, P.G₀.smul (d, idNext, sk.bs.getD 0 zero₀)),
      P.G₀.smul (d, t, hashNext))
    let a₁' := P.G₀.add (d, sk.a₁, P.G₀.smul (d, t, P.G₀.encode d (P.G₀.generator d)))
    if (hashNext != zero₀) && (a₀' != zero₀) && (a₁' != zero₀) then
      some
        { a₀ := a₀'
          a₁ := a₁'
          bs := (List.range (mpk.hsZero.length - (ids.length + 1))).map fun j =>
            P.G₀.add (d, sk.bs.tail.getD j zero₀,
              P.G₀.smul (d, t, mpk.hsZero.getD (ids.length + 1 + j) zero₀)) }
    else none
  else none

/-- `bbgWordDelegateDet` rejects over-depth identities, malformed delegation tails
(`sk.bs.length ≠ mpk.hsZero.length - ids.length`, in particular `sk.bs = []`), non-canonical or zero
components in `ids`, `idNext`, or `t`, and identity public-key or parent-key elements. -/
theorem bbgWordDelegateDet_eq_none_of_invalid (mpk : BBGWordMPK P) (ids : List ℕ) (sk : BBGWordSK)
    (idNext t : ℕ)
    (hbad : mpk.hsZero.length ≤ ids.length ∨
      sk.bs.length ≠ mpk.hsZero.length - ids.length ∨
      (∃ x ∈ ids, x = 0 ∨ P.G₀.order mpk.desc ≤ x) ∨
      idNext = 0 ∨ P.G₀.order mpk.desc ≤ idNext ∨
      t = 0 ∨ P.G₀.order mpk.desc ≤ t ∨
      mpk.h₀Zero = P.G₀.encode mpk.desc 0 ∨
      (∃ w ∈ mpk.hsZero, w = P.G₀.encode mpk.desc 0) ∨
      sk.a₀ = P.G₀.encode mpk.desc 0 ∨
      sk.a₁ = P.G₀.encode mpk.desc 0) :
    bbgWordDelegateDet P mpk ids sk idNext t = none := by
  dsimp only [bbgWordDelegateDet]
  split_ifs with h
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, List.all_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hlt, hlen⟩, hall⟩, hnext⟩, ht⟩, hh0⟩, hhs⟩, ha0⟩, ha1⟩
    rcases hbad with hge | hne | ⟨x, hx, hxbad⟩ | h0 | hq | ht0 | htq | hz | ⟨w, hw, hweq⟩ |
      hsa0 | hsa1
    · omega
    · exact hne hlen
    · have := hall x hx
      omega
    · omega
    · omega
    · omega
    · omega
    · exact hh0 hz
    · exact hhs w hw hweq
    · exact ha0 hsa0
    · exact ha1 hsa1
  · rfl
  · rfl

/-- Deterministic word-level BBG '05 constant-size encryption of `m` to `ids` with randomness `s`.
Enforces depth bounds and canonical nonzero identity components (`bbgValidIDNat`), canonical
nonzero randomness `0 < s < q`, non-identity public-key elements (`u₁`, `g₂`, `h₀One`, `hsOne`),
and non-identity identity hash `hash₁ ≠ 0`, returning `none` on any invalid input. -/
@[expose] noncomputable def bbgWordEncryptDet (mpk : BBGWordMPK P) (ids : List ℕ) (s : ℕ)
    (m : List Bool) : Option BBGWordCT :=
  let d := mpk.desc
  let q := P.G₀.order d
  let zero₁ := P.G₁.encode d 0
  if bbgValidIDNat q mpk.hsOne.length ids && decide (0 < s ∧ s < q) &&
      (mpk.u₁ != zero₁) && (mpk.g₂ != P.G₀.encode d 0) &&
      (mpk.h₀One != zero₁) && mpk.hsOne.all (fun w => w != zero₁) then
    let hash₁ := P.G₁.toFamily.cappedAddFold (P.G₁.toFamily.elemLenBound d) d mpk.h₀One
      ((List.range ids.length).map fun i =>
        P.G₁.toFamily.smul (d, ids.getD i 0, mpk.hsOne.getD i zero₁))
    if hash₁ != zero₁ then
      some
        { c₀ := P.G₁.toFamily.smul (d, s, P.G₁.encode d (P.G₁.generator d))
          c₁ := P.G₁.toFamily.smul (d, s, hash₁)
          c₂ := P.GT.toFamily.add (d,
            P.GT.toFamily.smul (d, s, P.pairEncoded (d, mpk.g₂, mpk.u₁)), m) }
    else none
  else none

/-- `bbgWordEncryptDet` rejects over-depth identities (`mpk.hsOne.length < ids.length`), identities
containing zero or non-canonical (`≥ q`) components, zero or non-canonical randomness `s`, and
identity master public-key components (`u₁`, `g₂`, `h₀One`, or any entry of `hsOne`). -/
theorem bbgWordEncryptDet_eq_none_of_invalid (mpk : BBGWordMPK P) (ids : List ℕ) (s : ℕ)
    (m : List Bool)
    (hbad : mpk.hsOne.length < ids.length ∨
      (∃ x ∈ ids, x = 0 ∨ P.G₀.order mpk.desc ≤ x) ∨
      s = 0 ∨ P.G₀.order mpk.desc ≤ s ∨
      mpk.u₁ = P.G₁.encode mpk.desc 0 ∨
      mpk.g₂ = P.G₀.encode mpk.desc 0 ∨
      mpk.h₀One = P.G₁.encode mpk.desc 0 ∨
      ∃ w ∈ mpk.hsOne, w = P.G₁.encode mpk.desc 0) :
    bbgWordEncryptDet P mpk ids s m = none := by
  dsimp only [bbgWordEncryptDet]
  split_ifs with h
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨hids, hs⟩, hu⟩, hg⟩, hh0⟩, hhs⟩
    obtain ⟨hlen, hall⟩ := bbgValidIDNat_eq_true_iff.mp hids
    rcases hbad with hgt | ⟨x, hx, hxbad⟩ | hs0 | hsq | hu0 | hg0 | hh0' | ⟨w, hw, hweq⟩
    · omega
    · have := hall x hx
      omega
    · omega
    · omega
    · exact hu hu0
    · exact hg hg0
    · exact hh0 hh0'
    · exact hhs w hw hweq
  · rfl
  · rfl

/-- Probabilistic word-level BBG '05 encryption drawing nonzero `s ← sampleNonzeroExp n mpk.desc`,
returning `none` whenever `ids`, `mpk`, or the derived identity hash fails validation. -/
@[expose] noncomputable def bbgWordEncrypt (n : ℕ) (mpk : BBGWordMPK P) (ids : List ℕ)
    (m : List Bool) : ProbComp (Option BBGWordCT) :=
  (fun s => bbgWordEncryptDet P mpk ids s m) <$> P.G₀.sampleNonzeroExp n mpk.desc

/-- Word-level setup runs in uniform strict PPT whenever `gen` and `depth` do. -/
theorem isPPTOn_bbgWordSetup {depth : ℕ → ℕ} {gen : ℕ → ProbComp P.G₀.Desc}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hgen : IsPPTOn encUnary P.G₀.encDesc gen) :
    IsPPTOn encUnary (encProd (encBBGWordMPK P) (encBBGWordMSK P))
      (bbgWordSetup P depth gen) := by
  have _ : ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × ℕ × ℕ × List ℕ =>
        bbgWordMPKOf P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd P.G₀.encDesc (encProd encNat (encProd encNat (encProd encNat (encList encNat)))))
      (encBBGWordMPK P) := by
    realize_ppt [bbgWordMPKOf]
  realize_ppt [bbgWordSetup]

/-! #### Algebraic bridge between word-level and typed BBG '05 objects -/

/-- Lift a typed `BBGMPK P d ℓ` to a `BBGWordMPK P`. -/
@[expose] def bbgWordMPKOfTyped {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ) : BBGWordMPK P where
  desc := d
  u₁ := P.G₁.encode d mpk.u₁
  g₂ := P.G₀.encode d mpk.g₂
  h₀Zero := P.G₀.encode d mpk.h₀Zero
  hsZero := List.ofFn fun i : Fin ℓ => P.G₀.encode d (mpk.hsZero i)
  h₀One := P.G₁.encode d mpk.h₀One
  hsOne := List.ofFn fun i : Fin ℓ => P.G₁.encode d (mpk.hsOne i)

/-- Lift a typed `BBGSK P d` to a `BBGWordSK`. -/
@[expose] def bbgWordSKOfTyped {d : P.G₀.Desc} (sk : BBGSK P d) : BBGWordSK where
  a₀ := P.G₀.encode d sk.a₀
  a₁ := P.G₀.encode d sk.a₁
  bs := sk.bs.map (P.G₀.encode d)

/-- Lift a typed `BBGCT P d` to a `BBGWordCT`. -/
private def bbgWordCTOfTyped {d : P.G₀.Desc} (ct : BBGCT P d) : BBGWordCT where
  c₀ := P.G₁.encode d ct.c₀
  c₁ := P.G₁.encode d ct.c₁
  c₂ := P.GT.encode d ct.c₂

/-- Cast a `BBGWordMSK` into a typed `BBGMSK P d msk.hNats.length`. -/
@[expose] def bbgTypedMSKOf (msk : BBGWordMSK P) : BBGMSK P msk.desc msk.hNats.length where
  α := (msk.αNat : ZMod (P.G₀.order msk.desc))
  β := (msk.βNat : ZMod (P.G₀.order msk.desc))
  δ := (msk.δNat : ZMod (P.G₀.order msk.desc))
  h i := (msk.hNats[i] : ZMod (P.G₀.order msk.desc))

/-- `bbgWordMPKOf` matches `bbgWordMPKOfTyped (bbgMPKOf (bbgTypedMSKOf …))`. -/
theorem bbgWordMPKOf_eq (d : P.G₀.Desc) (α β δ : ℕ) (hs : List ℕ) :
    bbgWordMPKOf P d α β δ hs =
      bbgWordMPKOfTyped P (bbgMPKOf P (bbgTypedMSKOf P ⟨d, α, β, δ, hs⟩)) := by
  refine BBGWordMPK.ext rfl ?_ ?_ ?_ ?_ ?_ ?_
  · simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₁.smul_encode]
  · simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₀.smul_encode]
  · simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₀.smul_encode]
  · refine List.ext_getElem (by simp [bbgWordMPKOf, bbgWordMPKOfTyped]) fun i hi₁ _ => ?_
    simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₀.smul_encode]
  · simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₁.smul_encode]
  · refine List.ext_getElem (by simp [bbgWordMPKOf, bbgWordMPKOfTyped]) fun i hi₁ _ => ?_
    simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₁.smul_encode]

private lemma natCast_ne_zero_of_pos_of_lt {q x : ℕ} (hx : 0 < x ∧ x < q) : (x : ZMod q) ≠ 0 :=
  (ZMod.natCast_eq_zero_iff x q).not.mpr (Nat.not_dvd_of_pos_of_lt hx.1 hx.2)

/-- On valid master secrets, valid identities, and canonical nonzero randomness `r`,
`bbgWordSecretKey` returns `some (bbgWordSKOfTyped (bbgSecretKey ...))` iff both the identity hash
and `a₀` are nonzero, and `none` otherwise. -/
theorem bbgWordSecretKey_eq_of_valid (msk : BBGWordMSK P) (ids : List ℕ) (r : ℕ)
    (hmsk : bbgValidMSK P msk = true)
    (hids : bbgValidIDNat (P.G₀.order msk.desc) msk.hNats.length ids = true)
    (hr : 0 < r ∧ r < P.G₀.order msk.desc) :
    bbgWordSecretKey P msk ids r =
      if bbgIdSum (bbgTypedMSKOf P msk).δ (bbgTypedMSKOf P msk).h (ids.map Nat.cast) ≠ 0 ∧
          (bbgSecretKey P (bbgTypedMSKOf P msk) (ids.map Nat.cast)
            (r : ZMod (P.G₀.order msk.desc))).a₀ ≠ 0 then
        some (bbgWordSKOfTyped P (bbgSecretKey P (bbgTypedMSKOf P msk)
          (ids.map Nat.cast) (r : ZMod (P.G₀.order msk.desc))))
      else none := by
  set q := P.G₀.order msk.desc
  set mskZ := bbgTypedMSKOf P msk
  set idsZ := ids.map (Nat.cast : ℕ → ZMod q)
  set skZ := bbgSecretKey P mskZ idsZ (r : ZMod q)
  set idSum := (msk.δNat + PrimeOrderGroupFamily.dotProductNat q ids msk.hNats) % q
  set a₀Exp := (msk.αNat * msk.βNat + r * idSum) % q
  have hidSumZ : (idSum : ZMod q) = bbgIdSum mskZ.δ mskZ.h idsZ := by
    simp only [idSum, ZMod.natCast_mod, Nat.cast_add, natCast_add_dotProductNat_eq_bbgIdSum,
      mskZ, bbgTypedMSKOf, idsZ]
  have ha₀Z : (a₀Exp : ZMod q) =
      mskZ.α * mskZ.β + (r : ZMod q) * bbgIdSum mskZ.δ mskZ.h idsZ := by
    simp only [a₀Exp, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, hidSumZ, mskZ, bbgTypedMSKOf]
  have hsum_iff : idSum ≠ 0 ↔ bbgIdSum mskZ.δ mskZ.h idsZ ≠ 0 := by
    simp only [← hidSumZ, idSum, ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero,
      Nat.mod_mod]
  have ha₀_iff : a₀Exp ≠ 0 ↔ skZ.a₀ ≠ 0 := by
    simp only [skZ, bbgSecretKey, ne_eq, smul_eq_zero, P.G₀.generator_ne_zero, or_false,
      ← ha₀Z, a₀Exp, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
  dsimp only [bbgWordSecretKey]
  have hcond : (bbgValidMSK P msk && bbgValidIDNat q msk.hNats.length ids &&
      decide (0 < r ∧ r < q) && decide (idSum ≠ 0) && decide (a₀Exp ≠ 0)) =
      (decide (bbgIdSum mskZ.δ mskZ.h idsZ ≠ 0) && decide (skZ.a₀ ≠ 0)) := by
    simp only [hmsk, hids, decide_eq_true hr, Bool.true_and, hsum_iff, ha₀_iff]
  change (if (bbgValidMSK P msk && bbgValidIDNat q msk.hNats.length ids &&
      decide (0 < r ∧ r < q) && decide (idSum ≠ 0) && decide (a₀Exp ≠ 0)) = true then _ else _) = _
  rw [hcond]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split_ifs
  · refine congrArg some (BBGWordSK.ext ?_ (P.G₀.smul_encode msk.desc r _)
      (List.ext_getElem (by simp [bbgWordSKOfTyped, skZ, bbgSecretKey, idsZ]) fun i hi₁ _ => ?_))
    · rw [P.G₀.smul_encode]
      exact congrArg (P.G₀.encode msk.desc) (congrArg (· • _) ha₀Z)
    · simp only [List.length_map, List.length_range] at hi₁
      have hk : ids.length + i < msk.hNats.length := by omega
      simp only [bbgWordSKOfTyped, skZ, bbgSecretKey, mskZ, bbgTypedMSKOf, List.getElem_map,
        List.getElem_range, List.length_map, hk, ↓reduceDIte, P.G₀.smul_encode, ZMod.natCast_mod,
        Nat.cast_mul, List.getD_eq_getElem?_getD, getElem?_pos, Option.getD_some, idsZ]
      rfl
  · rfl

private theorem cappedAddFold_hash_ofFamily (F : PrimeOrderGroupFamily) {d : F.Desc} {ℓ : ℕ}
    (h₀ : F.Carrier d) (hs : Fin ℓ → F.Carrier d) (ids : List ℕ) :
    F.cappedAddFold (F.elemLenBound d) d (F.encode d h₀)
        ((List.range ids.length).map fun i =>
          F.smul (d, ids.getD i 0,
            (List.ofFn fun j => F.encode d (hs j)).getD i (F.encode d 0))) =
      F.encode d (h₀ + ∑ i : Fin (ids.map (Nat.cast : ℕ → ZMod (F.order d))).length,
        (ids.map (Nat.cast : ℕ → ZMod (F.order d)))[i.val] •
          if hi : i.val < ℓ then hs ⟨i.val, hi⟩ else 0) := by
  have hmap : ((List.range ids.length).map fun i =>
        F.smul (d, ids.getD i 0,
          (List.ofFn fun j => F.encode d (hs j)).getD i (F.encode d 0))) =
      ((List.range ids.length).map fun i =>
        (ids.getD i 0 : ZMod (F.order d)) •
          if hi : i < ℓ then hs ⟨i, hi⟩ else 0).map (F.encode d) := by
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, List.getD_eq_getElem?_getD]
    split_ifs with h <;> simp [h, F.smul_encode]
  rw [hmap, F.cappedAddFold_eq_encode _ d (F.length_encode_le_elemLenBound d),
    List.map_range_eq_ofFn, List.sum_ofFn]
  congr 2
  refine Finset.sum_bij (fun (i : Fin ids.length) _ => (⟨i.val, by simp⟩ : Fin (ids.map _).length))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := (ids.map _).length)) h))
    (fun j _ => ⟨⟨j.val, by simpa using j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun i _ => by simp [List.getD_eq_getElem?_getD, i.isLt]

/-- Word-level `G₀` identity hash matches `P.G₀.encode d (bbgHash₀ …)`. -/
theorem cappedAddFold_hash₀ {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ) (ids : List ℕ) :
    P.G₀.cappedAddFold (P.G₀.elemLenBound d) d (bbgWordMPKOfTyped P mpk).h₀Zero
        ((List.range ids.length).map fun i =>
          P.G₀.smul (d, ids.getD i 0,
            (bbgWordMPKOfTyped P mpk).hsZero.getD i (P.G₀.encode d 0))) =
      P.G₀.encode d (bbgHash₀ P mpk (ids.map Nat.cast)) :=
  cappedAddFold_hash_ofFamily P.G₀ mpk.h₀Zero mpk.hsZero ids

/-- Word-level `G₁` identity hash matches `P.G₁.encode d (bbgHash₁ …)`. -/
theorem cappedAddFold_hash₁ {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ) (ids : List ℕ) :
    P.G₁.toFamily.cappedAddFold (P.G₁.toFamily.elemLenBound d) d (bbgWordMPKOfTyped P mpk).h₀One
        ((List.range ids.length).map fun i =>
          P.G₁.toFamily.smul (d, ids.getD i 0,
            (bbgWordMPKOfTyped P mpk).hsOne.getD i (P.G₁.encode d 0))) =
      P.G₁.encode d (bbgHash₁ P mpk (ids.map Nat.cast)) :=
  cappedAddFold_hash_ofFamily P.G₁.toFamily mpk.h₀One mpk.hsOne ids

/-- On valid master secrets, valid identities, and canonical nonzero randomness `s`,
`bbgWordEncryptDet` returns `some` of the encoded ciphertext iff the identity hash `bbgIdSum` is
nonzero, and `none` otherwise. -/
theorem bbgWordEncryptDet_eq_of_valid (msk : BBGWordMSK P) (ids : List ℕ) (s : ℕ) (m : List Bool)
    (hmsk : bbgValidMSK P msk = true)
    (hids : bbgValidIDNat (P.G₀.order msk.desc) msk.hNats.length ids = true)
    (hs : 0 < s ∧ s < P.G₀.order msk.desc) :
    bbgWordEncryptDet P (bbgWordMPKOf P msk.desc msk.αNat msk.βNat msk.δNat msk.hNats) ids s m =
      if bbgIdSum (bbgTypedMSKOf P msk).δ (bbgTypedMSKOf P msk).h (ids.map Nat.cast) ≠ 0 then
        some
          { c₀ := P.G₁.encode msk.desc ((s : ZMod (P.G₀.order msk.desc)) • P.G₁.generator msk.desc)
            c₁ := P.G₁.encode msk.desc ((s : ZMod (P.G₀.order msk.desc)) •
              bbgHash₁ P (bbgMPKOf P (bbgTypedMSKOf P msk)) (ids.map Nat.cast))
            c₂ := P.GT.toFamily.add (msk.desc,
              P.GT.encode msk.desc ((s : ZMod (P.G₀.order msk.desc)) •
                P.pair msk.desc (bbgMPKOf P (bbgTypedMSKOf P msk)).g₂
                  (bbgMPKOf P (bbgTypedMSKOf P msk)).u₁), m) }
      else none := by
  rcases msk with ⟨d, α, β, δ, hNats⟩
  obtain ⟨hα, hβ, hδ, hh⟩ := (bbgValidMSK_eq_true_iff P).mp hmsk
  rw [bbgWordMPKOf_eq]
  set mskZ := bbgTypedMSKOf P ⟨d, α, β, δ, hNats⟩
  set mpkZ := bbgMPKOf P mskZ
  have hcond : (bbgValidIDNat (P.G₀.order d) (bbgWordMPKOfTyped P mpkZ).hsOne.length ids &&
      decide (0 < s ∧ s < P.G₀.order d) &&
      ((bbgWordMPKOfTyped P mpkZ).u₁ != P.G₁.encode d 0) &&
      ((bbgWordMPKOfTyped P mpkZ).g₂ != P.G₀.encode d 0) &&
      ((bbgWordMPKOfTyped P mpkZ).h₀One != P.G₁.encode d 0) &&
      (bbgWordMPKOfTyped P mpkZ).hsOne.all (fun w => w != P.G₁.encode d 0)) = true := by
    simp only [bbgWordMPKOfTyped, mpkZ, bbgMPKOf, mskZ, bbgTypedMSKOf, Bool.and_eq_true,
      decide_eq_true_eq, bne_iff_ne, List.all_eq_true, List.length_ofFn, List.mem_ofFn,
      forall_exists_index, forall_apply_eq_imp_iff, (P.G₀.encode_injective d).ne_iff,
      (P.G₁.encode_injective d).ne_iff, ne_eq, smul_eq_zero, P.G₀.generator_ne_zero,
      P.G₁.generator_ne_zero, or_false]
    exact ⟨⟨⟨⟨⟨hids, hs⟩, natCast_ne_zero_of_pos_of_lt hα⟩, natCast_ne_zero_of_pos_of_lt hβ⟩,
      natCast_ne_zero_of_pos_of_lt hδ⟩,
      fun i => natCast_ne_zero_of_pos_of_lt (hh _ (List.getElem_mem i.isLt))⟩
  dsimp only [bbgWordEncryptDet]
  rw [show (bbgWordMPKOfTyped P mpkZ).desc = d from rfl, hcond]
  simp only [↓reduceIte, cappedAddFold_hash₁]
  have hhash_eq : (P.G₁.encode d (bbgHash₁ P mpkZ (ids.map Nat.cast)) != P.G₁.encode d 0) =
      decide (bbgIdSum mskZ.δ mskZ.h (ids.map Nat.cast) ≠ 0) := by
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, decide_eq_true_eq, (P.G₁.encode_injective d).ne_iff,
      mpkZ, bbgHash₁_mpkOf, ne_eq, smul_eq_zero, P.G₁.generator_ne_zero, or_false]
  rw [hhash_eq]
  simp only [decide_eq_true_eq]
  split_ifs
  · refine congrArg some (BBGWordCT.ext (P.G₁.toFamily.smul_encode d s _)
      (P.G₁.toFamily.smul_encode d s _)
      (by simp only [bbgWordMPKOfTyped, P.pairEncoded_encode, P.GT.smul_encode]))
  · rfl

/-- **Word-level BBG '05 delegation compatibility**: whenever parent randomness `r` and
rerandomization `t` are canonical nonzero (`0 < r, t < q`) and the parent identity hash and primary
key component `a₀` are non-vanishing, delegating `bbgWordSecretKey P ⟨d, α, β, δ, hs⟩ ids r` to
`ids ++ [idNext]` via `bbgWordDelegateDet` agrees as an `Option BBGWordSK` with
`bbgWordSecretKey P ⟨d, α, β, δ, hs⟩ (ids ++ [idNext]) ((r + t) % q)`: both return `some` of the
exact delegated secret key on valid non-vanishing inputs, and both return `none` whenever master
secrets, depth/identity bounds, `(r + t) % q`, or delegated hash/`a₀` components fail validation. -/
theorem bbgWordDelegateDet_eq (d : P.G₀.Desc) (α β δ : ℕ) (hs ids : List ℕ)
    (r idNext t : ℕ) (hr : 0 < r ∧ r < P.G₀.order d) (ht : 0 < t ∧ t < P.G₀.order d)
    (hsum : bbgIdSum (δ : ZMod (P.G₀.order d))
      (fun i : Fin hs.length => (hs[i] : ZMod (P.G₀.order d))) (ids.map Nat.cast) ≠ 0)
    (ha₀ : (bbgSecretKey P (bbgTypedMSKOf P ⟨d, α, β, δ, hs⟩) (ids.map Nat.cast)
      (r : ZMod (P.G₀.order d))).a₀ ≠ 0) :
    (bbgWordSecretKey P ⟨d, α, β, δ, hs⟩ ids r).bind
        (fun sk => bbgWordDelegateDet P (bbgWordMPKOf P d α β δ hs) ids sk idNext t) =
      bbgWordSecretKey P ⟨d, α, β, δ, hs⟩ (ids ++ [idNext]) ((r + t) % P.G₀.order d) := by
  set q := P.G₀.order d
  by_cases hmsk : bbgValidMSK P ⟨d, α, β, δ, hs⟩ = false
  · simp [bbgWordSecretKey, hmsk]
  by_cases hnext : bbgValidIDNat q hs.length (ids ++ [idNext]) = false
  · rw [show bbgWordSecretKey P _ (ids ++ [idNext]) _ = none by simp [bbgWordSecretKey, q, hnext]]
    refine Option.bind_eq_none_iff.mpr fun sk _ => ite_eq_right fun h => Bool.false_ne_true ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact hnext ▸ bbgValidIDNat_eq_true_iff.mpr ⟨by simpa [bbgWordMPKOf] using h.1.1.1.1.1.1.1.1,
      fun x hx => (List.mem_append.mp hx).elim (h.1.1.1.1.1.1.2 x) fun h' =>
        List.mem_singleton.mp h' ▸ h.1.1.1.1.1.2⟩
  simp only [Bool.not_eq_false] at hmsk hnext
  obtain ⟨hids_le, hrg⟩ := bbgValidIDNat_eq_true_iff.mp hnext
  have hids : ids.length < hs.length := by simpa using hids_le
  set msk := bbgTypedMSKOf P ⟨d, α, β, δ, hs⟩
  set skZ := bbgSecretKey P msk (ids.map Nat.cast) (r : ZMod q)
  obtain ⟨_, _, hδ, hh⟩ := (bbgValidMSK_eq_true_iff P).mp hmsk
  have hc := (ZMod.natCast_mod (r + t) q).trans (Nat.cast_add r t)
  have hhead : (bbgWordSKOfTyped P skZ).bs.getD 0 (P.G₀.encode d 0) =
      P.G₀.encode d (skZ.bs.headD 0) := by cases h : skZ.bs <;> simp [bbgWordSKOfTyped, h]
  rw [bbgWordSecretKey_eq_of_valid P _ ids r hmsk (bbgValidIDNat_eq_true_iff.mpr
      ⟨hids.le, fun x hx => hrg x (by simp [hx])⟩) hr,
    ite_eq_left ⟨hsum, ha₀⟩, Option.bind_some, bbgWordMPKOf_eq]
  dsimp only [bbgWordDelegateDet]
  rw [show (bbgWordMPKOfTyped P (bbgMPKOf P msk)).desc = d from rfl, ite_eq_left ?_]
  · rw [cappedAddFold_hash₀, hhead]
    simp only [bbgWordMPKOfTyped, bbgWordSKOfTyped, List.getD_eq_getElem?_getD, List.length_ofFn,
      hids, getElem?_pos, List.getElem_ofFn, Option.getD_some, P.G₀.smul_encode, P.G₀.add_encode]
    have ha₀_eq := congrArg BBGSK.a₀
      (bbg_delegateDet_eq_secretKey P msk (ids.map Nat.cast) (by simpa using hids) r idNext t)
    simp only [bbgDelegateDet, List.length_map, hids, ↓reduceDIte, ← hc] at ha₀_eq
    have ha₁ : skZ.a₁ + (t : ZMod q) • P.G₀.generator d =
        (((r + t) % q : ℕ) : ZMod q) • P.G₀.generator d :=
      (add_smul (r : ZMod q) t _).symm.trans (congrArg (· • _) hc.symm)
    rw [ha₀_eq, ha₁, bbgHash₀_mpkOf]
    by_cases hrt0 : (r + t) % q = 0
    · simp [hrt0, bbgWordSecretKey, q]
    have hrt := And.intro (Nat.pos_of_ne_zero hrt0) (Nat.mod_lt (r + t) (P.G₀.prime_order d).pos)
    rw [bbgWordSecretKey_eq_of_valid P ⟨d, α, β, δ, hs⟩ (ids ++ [idNext]) _ hmsk hnext hrt]
    simp only [Bool.and_eq_true, bne_iff_ne, (P.G₀.encode_injective d).ne_iff, bbgMPKOf, smul_smul,
      ← add_smul, ne_eq, smul_eq_zero, P.G₀.generator_ne_zero, or_false,
      natCast_ne_zero_of_pos_of_lt hrt, not_false_eq_true, and_true, List.map_append, List.map_cons,
      List.map_nil, bbgIdSum_append_singleton, List.length_map, hids]
    refine ite_congr rfl (fun _ => congrArg some (BBGWordSK.ext rfl rfl
      (List.ext_getElem (by simp [bbgWordSKOfTyped, bbgSecretKey]) fun j hj _ => ?_))) fun _ => rfl
    simp only [List.length_map, List.length_range] at hj
    simp only [bbgWordSKOfTyped, bbgSecretKey, List.length_append, List.length_singleton,
      List.length_map, List.length_ofFn, ← List.map_tail,
      show ids.length + 1 + j < hs.length by omega,
      show j < (List.range (hs.length - ids.length)).tail.length by simpa [Nat.sub_sub] using hj,
      getElem?_pos, List.getElem_map, List.getElem_tail, List.getElem_range, List.getElem_ofFn,
      Option.getD_some, P.G₀.smul_encode, P.G₀.add_encode, smul_smul, ← add_smul, ← add_mul, ← hc,
      show ids.length + (j + 1) = ids.length + 1 + j by omega, ↓reduceDIte]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, List.all_eq_true,
      bbgWordMPKOfTyped, bbgWordSKOfTyped, bbgMPKOf, List.length_ofFn, List.length_map,
      List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, (P.G₀.encode_injective d).ne_iff,
      ne_eq, smul_eq_zero, P.G₀.generator_ne_zero, or_false]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hids, by simp [bbgSecretKey]⟩, fun x hx => hrg x (by simp [hx])⟩,
      hrg idNext (by simp)⟩, ht⟩, natCast_ne_zero_of_pos_of_lt hδ⟩,
      fun i => natCast_ne_zero_of_pos_of_lt (hh _ (List.getElem_mem i.isLt))⟩, ha₀⟩,
      by simp [bbgSecretKey, natCast_ne_zero_of_pos_of_lt hr, P.G₀.generator_ne_zero]⟩

end WordScheme

section WordDecrypt

variable (P : BiDecodablePairingGroupFamily)

/-- Deterministic word-level BBG '05 2-pairing decryption over a `BiDecodablePairingGroupFamily`.
Validates canonical `G₀` subgroup membership (`P.isElem₀`) and non-identity on `(sk.a₀, sk.a₁)`
and canonical `G₁` subgroup membership (`P.isElem₁`) and non-identity on `(ct.c₀, ct.c₁)`,
returning `none` if any check fails. -/
@[expose] def bbgWordDecrypt (d : P.G₀.Desc) (sk : BBGWordSK) (ct : BBGWordCT) :
    Option (List Bool) :=
  if P.isElem₀ (d, sk.a₀) && (sk.a₀ != P.G₀.encode d 0) &&
      P.isElem₀ (d, sk.a₁) && (sk.a₁ != P.G₀.encode d 0) &&
      P.isElem₁ (d, ct.c₀) && (ct.c₀ != P.G₁.encode d 0) &&
      P.isElem₁ (d, ct.c₁) && (ct.c₁ != P.G₁.encode d 0) then
    some (P.GT.toFamily.wordSub d ct.c₂
      (P.GT.toFamily.wordSub d (P.pairEncoded (d, sk.a₀, ct.c₀))
        (P.pairEncoded (d, sk.a₁, ct.c₁))))
  else none

/-- Word-level decryption runs in deterministic polynomial time. -/
theorem computableInPolyTime_bbgWordDecrypt :
    ComputableInPolyTime (fun p : P.G₀.Desc × BBGWordSK × BBGWordCT =>
      bbgWordDecrypt P p.1 p.2.1 p.2.2)
      (encProd P.G₀.encDesc (encProd encBBGWordSK encBBGWordCT)) (encSilentOption encBits) := by
  realize_ppt [bbgWordDecrypt]

/-- `bbgWordDecrypt` returns `none` whenever any key component fails canonical `G₀` subgroup
membership (`P.isElem₀`) or equals the `G₀` identity, or any ciphertext component fails canonical
`G₁` subgroup membership (`P.isElem₁`) or equals the `G₁` identity. -/
theorem bbgWordDecrypt_eq_none_of_invalid (d : P.G₀.Desc) (sk : BBGWordSK) (ct : BBGWordCT)
    (hbad : P.isElem₀ (d, sk.a₀) = false ∨ sk.a₀ = P.G₀.encode d 0 ∨
      P.isElem₀ (d, sk.a₁) = false ∨ sk.a₁ = P.G₀.encode d 0 ∨
      P.isElem₁ (d, ct.c₀) = false ∨ ct.c₀ = P.G₁.encode d 0 ∨
      P.isElem₁ (d, ct.c₁) = false ∨ ct.c₁ = P.G₁.encode d 0) :
    bbgWordDecrypt P d sk ct = none := by
  rcases hbad with h | h | h | h | h | h | h | h <;> simp [bbgWordDecrypt, h]

private theorem bbgWordDecrypt_eq {d : P.G₀.Desc} (sk : BBGSK P.toPairingGroupFamily d)
    (ct : BBGCT P.toPairingGroupFamily d)
    (ha₀ : sk.a₀ ≠ 0) (ha₁ : sk.a₁ ≠ 0) (hc₀ : ct.c₀ ≠ 0) (hc₁ : ct.c₁ ≠ 0) :
    bbgWordDecrypt P d (bbgWordSKOfTyped P.toPairingGroupFamily sk)
        (bbgWordCTOfTyped P.toPairingGroupFamily ct) =
      some (P.GT.encode d (bbgDecrypt P.toPairingGroupFamily sk ct)) := by
  have ha0 : P.isElem₀ (d, P.G₀.encode d sk.a₀) = true := P.toDecodableG₀.isElem_encode d sk.a₀
  have ha1 : P.isElem₀ (d, P.G₀.encode d sk.a₁) = true := P.toDecodableG₀.isElem_encode d sk.a₁
  have hc0 : P.isElem₁ (d, P.G₁.encode d ct.c₀) = true := P.G₁Dec.isElem_encode d ct.c₀
  have hc1 : P.isElem₁ (d, P.G₁.encode d ct.c₁) = true := P.G₁Dec.isElem_encode d ct.c₁
  simp only [bbgWordDecrypt, bbgWordSKOfTyped, bbgWordCTOfTyped, ha0, ha1, hc0, hc1,
    bne_iff_ne.mpr ((P.G₀.encode_injective d).ne ha₀),
    bne_iff_ne.mpr ((P.G₀.encode_injective d).ne ha₁),
    bne_iff_ne.mpr ((P.G₁.encode_injective d).ne hc₀),
    bne_iff_ne.mpr ((P.G₁.encode_injective d).ne hc₁),
    Bool.and_self, ↓reduceIte, P.pairEncoded_encode, bbgDecrypt]
  congr 1
  change P.GT.toFamily.wordSub d (P.GT.toFamily.encode d ct.c₂)
    (P.GT.toFamily.wordSub d (P.GT.toFamily.encode d (P.pair d sk.a₀ ct.c₀))
      (P.GT.toFamily.encode d (P.pair d sk.a₁ ct.c₁))) = _
  rw [P.GT.toFamily.wordSub_encode, P.GT.toFamily.wordSub_encode]

/-- **Word-level BBG '05 decryption correctness**: for any valid master key pair derived from
`(d, α, β, δ, hs)` over a `BiDecodablePairingGroupFamily`, any canonical valid identity `ids` with
non-vanishing identity hash, canonical nonzero exponents `r, s` with non-vanishing `a₀`, and
target-group message `m`, key generation and encryption succeed and word-level decryption recovers
`some (P.GT.encode d m)`. -/
theorem bbgWordDecrypt_encryptDet (d : P.G₀.Desc) (α β δ : ℕ) (hs ids : List ℕ)
    (hmsk : bbgValidMSK P.toPairingGroupFamily ⟨d, α, β, δ, hs⟩ = true)
    (hids : bbgValidIDNat (P.G₀.order d) hs.length ids = true)
    (r s : ℕ) (hr : 0 < r ∧ r < P.G₀.order d) (hs_nz : 0 < s ∧ s < P.G₀.order d)
    (hsum : bbgIdSum (δ : ZMod (P.G₀.order d))
      (fun i : Fin hs.length => (hs[i] : ZMod (P.G₀.order d))) (ids.map Nat.cast) ≠ 0)
    (ha₀ : (bbgSecretKey P.toPairingGroupFamily
      (bbgTypedMSKOf P.toPairingGroupFamily ⟨d, α, β, δ, hs⟩)
      (ids.map Nat.cast) (r : ZMod (P.G₀.order d))).a₀ ≠ 0)
    (m : P.GT.Carrier d) :
    (bbgWordSecretKey P.toPairingGroupFamily ⟨d, α, β, δ, hs⟩ ids r).bind (fun sk =>
      (bbgWordEncryptDet P.toPairingGroupFamily
          (bbgWordMPKOf P.toPairingGroupFamily d α β δ hs) ids s (P.GT.encode d m)).bind
        (bbgWordDecrypt P d sk)) =
      some (P.GT.encode d m) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hrz : (r : ZMod (P.G₀.order d)) ≠ 0 := natCast_ne_zero_of_pos_of_lt hr
  have hsz : (s : ZMod (P.G₀.order d)) ≠ 0 := natCast_ne_zero_of_pos_of_lt hs_nz
  rw [bbgWordSecretKey_eq_of_valid P.toPairingGroupFamily ⟨d, α, β, δ, hs⟩ ids r hmsk hids hr,
    ite_eq_left ⟨hsum, ha₀⟩, Option.bind_some,
    bbgWordEncryptDet_eq_of_valid P.toPairingGroupFamily ⟨d, α, β, δ, hs⟩ ids s (P.GT.encode d m)
      hmsk hids hs_nz]
  have hsum' : bbgIdSum (bbgTypedMSKOf P.toPairingGroupFamily ⟨d, α, β, δ, hs⟩).δ
      (bbgTypedMSKOf P.toPairingGroupFamily ⟨d, α, β, δ, hs⟩).h (ids.map Nat.cast) ≠ 0 := hsum
  simp only [hsum', ne_eq, not_false_eq_true, ↓reduceIte, Option.bind_some, P.GT.add_encode]
  have hdec := bbgWordDecrypt_eq P
    (bbgSecretKey P.toPairingGroupFamily (bbgTypedMSKOf P.toPairingGroupFamily ⟨d, α, β, δ, hs⟩)
      (ids.map Nat.cast) (r : ZMod (P.G₀.order d)))
    (bbgCiphertext P.toPairingGroupFamily
      (bbgMPKOf P.toPairingGroupFamily (bbgTypedMSKOf P.toPairingGroupFamily ⟨d, α, β, δ, hs⟩))
      (ids.map Nat.cast) (s : ZMod (P.G₀.order d)) m)
    ha₀ (smul_ne_zero hrz (P.G₀.generator_ne_zero d))
    (smul_ne_zero hsz (P.G₁.generator_ne_zero d))
    (by simp only [bbgCiphertext, bbgHash₁_mpkOf, smul_smul]
        exact smul_ne_zero (mul_ne_zero hsz hsum) (P.G₁.generator_ne_zero d))
  rw [bbgDecrypt_ciphertext] at hdec
  exact hdec

end WordDecrypt

end Cslib.Crypto.BBGHIBE
