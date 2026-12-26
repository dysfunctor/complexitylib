/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PartiallyBlindSig
public import CslibFrontier.Crypto.Computational.DiscreteLog.CanonicalMembership
public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.SchnorrIdentification
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Algebra.Module.TwoRepresentations
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Computational Abe–Okamoto partially blind Schnorr-OR signatures over prime-order groups

This module realizes the Abe–Okamoto partially blind Schnorr-OR signature scheme over a
`PrimeOrderGroupFamily` `F`:

1. **Wire structures and `enc_structure` encodings**: bit-level wire structures and canonical
   conversions to/from `Cslib.Crypto.Protocols.PartiallyBlindSig`.
2. **Polynomial-time word algorithms and algebraic bridges**: word-level signer, blinding,
   unblinding, and verification algorithms certified in `ComputableInPolyTime`, paired with exact
   equivalence lemmas to the typed algebraic operations and four-move completeness.
3. **Fair-coin `sampleExp` / `sampleNonzeroExp` samplers and interactive ROM execution**: nonzero
   signer commitment nonce (`sampleNonzeroExp`) and blinding coin (`sampleExp`) samplers, nonzero
   key and tag generation (`sampleNonzeroExp`), and interactive word-ROM session and verification
   procedures certified strict PPT / oracle-PPT with explicit statistical-distance bounds
   (`(F.order d)⁻¹ + 3 / 2 ^ n`, `3 / 2 ^ n` to nonzero units, `4 / 2 ^ n`, `2 / 2 ^ n`).
4. **Static-info Word-ROM and Native-ROM scheme interface**: word-level Sigma protocol, OR
   witness extractor, injective ROM point embedding, and native static-info scheme bridging
   `wordEufCmaGame` to `FiatShamir.fiatShamir`.

**Scope.** Key generation, tag sampling, and signer real-branch commitment nonces use
`F.sampleNonzeroExp n d` within statistical distance `2 ^ (-n)` per draw of uniform nonzero
exponents, while `pbsVerifyWord`, `pbsViewValidWord`, `pbsSignSessionHonest`, `pbsROMVerify`, and
`pbsStaticInfoEncodedROMScheme` validate canonical non-identity subgroup elements (`pbsKeyValid`),
canonical nonzero secret scalars (`pbsSecretKeyValid`), canonical response/signature scalars, and
non-identity real-branch commitments; `pbsStaticInfoNativeROMScheme` models static-tag unblinded
signing on a shared public tag `z`. Interactive two-session partial blindness and computational
ROM EUF-CMA security under `F.DiscreteLog` live in
`CslibFrontier.Crypto.Computational.PartiallyBlindSig.Security`.

## Main definitions

* `PbsSignerCoinsWord`, `PbsBlindingCoinsWord`, `PbsCommitPairWord`, `PbsSignerRespWord`,
  `PbsSignatureWord`, `PbsSessionInput`, `PbsVerifyInput`, `decoderPbsSignatureWord`, and
  `decodeCanonicalPbsSignatureWord`: bit-level wire types, domain records, `enc_structure`
  encodings, and total/canonical signature decoders.
* `pbsSignerCommitWord`, `pbsBlindCommitWord`, `pbsShiftBlindingCoinsWord`,
  `pbsShiftBlindingCoins`, `pbsBlindChallengeWord`, `pbsSignerRespondWord`,
  `pbsUnblindWord`, `pbsReconCommitWord`, `pbsSigCanonical`, `pbsRespCanonical`,
  `pbsSecretKeyValid`, `pbsVerifyWord`: deterministic word-level four-move signature operations,
  blinding-coin non-identity shift helpers, non-identity commitment checks, and canonical scalar
  checks.
* `pbsSampleSignerCoins`, `pbsSampleBlindingCoins`, `pbsIdealBlindingCoins`,
  `pbsStaticInfoKeyGen`, `DecodablePrimeOrderGroupFamily.pbsKeyValid`,
  `DecodablePrimeOrderGroupFamily.pbsViewValidWord`,
  `DecodablePrimeOrderGroupFamily.pbsSignSessionHonest`,
  `DecodablePrimeOrderGroupFamily.pbsROMVerify`: native fair-coin samplers and interactive ROM
  signing/verification protocols (with non-identity subgroup, commitment, and canonical scalar
  validation).
* `pbsWordSigma`, `PbsOrWitnessRel`, `pbsWordSimulate`, `pbsWordExtract`, `pbsHashPointEmbedding`,
  `pbsIdealWitnessKeyGen`, `pbsWordROMScheme`, `pbsDecodedForger`,
  `DecodablePrimeOrderGroupFamily.pbsStaticInfoEncodedROMScheme`,
  `DecodablePrimeOrderGroupFamily.pbsStaticInfoNativeROMScheme`: static-info Word-ROM and
  Native-ROM interface.

## Main results

* `pbsVerifyWord_unblind_honest`, `DecodablePrimeOrderGroupFamily.pbsViewValidWord_honest`,
  `DecodablePrimeOrderGroupFamily.pbsSignSessionHonest_complete`,
  `DecodablePrimeOrderGroupFamily.pbsSignSessionHonest_complete_of_mem_support`,
  `DecodablePrimeOrderGroupFamily.pbsStaticInfoNativeROMScheme_correct`:
  four-move deterministic, interactive ROM, and honest-support static-info completeness.
* `isPPTOn_pbsSampleSignerCoins`, `closeTo_pbsSampleSignerCoins_units`,
  `closeTo_pbsSampleSignerCoins`, `isPPTOn_pbsSampleBlindingCoins`,
  `closeTo_pbsSampleBlindingCoins`, `isPPTOn_pbsStaticInfoKeyGen`,
  `exists_of_mem_support_pbsStaticInfoKeyGen`,
  `DecodablePrimeOrderGroupFamily.isOraclePPTOn_pbsSignSessionHonest`,
  `DecodablePrimeOrderGroupFamily.isOraclePPTOn_pbsROMVerify`: uniform strict PPT and oracle-PPT
  certificates, nonzero keygen/nonce support guarantees, and statistical-distance bounds.
* `pbsWordSigma_complete`, `pbsWordSigma_specialHVZK`, `pbsWordSigma_specialSoundness`,
  `pbsWordSigma_commit_map_fst_le`, `pbsWordROMScheme_correct`: Sigma-protocol properties and
  ideal Word-ROM scheme correctness.
* `exists_closeTo_wordEufCmaGame_pbsStaticInfoNativeROMScheme`: parameter-only query budget
  and statistical-distance bridge from `wordEufCmaGame` on `pbsStaticInfoNativeROMScheme` to
  `eufCmaGame` on `pbsWordROMScheme`.

## References

* Masayuki Abe and Tatsuaki Okamoto, *Provably Secure Partially Blind Signatures*, CRYPTO 2000.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 19.2 and 19.6.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
  Protocols.SigmaProtocol Protocols.ROMSignature OracleComp
open scoped ENNReal NNReal

/-! ### Wire structures and encodings -/

/-- Word-level signer coins `(u, s, d)` for one Abe–Okamoto signing session. -/
@[ext] structure PbsSignerCoinsWord where
  /-- Binary word for nonce `u`. -/
  u : List Bool
  /-- Binary word for simulated witness response `s`. -/
  s : List Bool
  /-- Binary word for simulated OR challenge `d`. -/
  d : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsSignerCoinsWord` as `(u, s, d)`. -/
enc_structure encPbsSignerCoinsWord : PbsSignerCoinsWord where
  u : encBits, s : encBits, d : encBits

/-- Word-level user blinding coins `(t₁, t₂, t₃, t₄)` for one session. -/
@[ext] structure PbsBlindingCoinsWord where
  /-- Binary word for `t₁`. -/
  t₁ : List Bool
  /-- Binary word for `t₂`. -/
  t₂ : List Bool
  /-- Binary word for `t₃`. -/
  t₃ : List Bool
  /-- Binary word for `t₄`. -/
  t₄ : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsBlindingCoinsWord` as `(t₁, t₂, t₃, t₄)`. -/
enc_structure encPbsBlindingCoinsWord : PbsBlindingCoinsWord where
  t₁ : encBits, t₂ : encBits, t₃ : encBits, t₄ : encBits

/-- Word-level commitment pair `(a, b)` of encoded group elements. -/
@[ext] structure PbsCommitPairWord where
  /-- Encoded `pk`-branch commitment `a`. -/
  a : List Bool
  /-- Encoded `z`-branch commitment `b`. -/
  b : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsCommitPairWord` as `(a, b)`. -/
enc_structure encPbsCommitPairWord : PbsCommitPairWord where
  a : encBits, b : encBits

/-- Word-level signer third-move response `(r, c, s, d)`. -/
@[ext] structure PbsSignerRespWord where
  /-- Binary word for `r`. -/
  r : List Bool
  /-- Binary word for `c`. -/
  c : List Bool
  /-- Binary word for `s`. -/
  s : List Bool
  /-- Binary word for `d`. -/
  d : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsSignerRespWord` as `(r, c, s, d)`. -/
enc_structure encPbsSignerRespWord : PbsSignerRespWord where
  r : encBits, c : encBits, s : encBits, d : encBits

/-- Word-level unblinded Abe–Okamoto partially blind signature `(rho, omega, sigma, delta)`. -/
@[ext] structure PbsSignatureWord where
  /-- Binary word for `ρ`. -/
  rho : List Bool
  /-- Binary word for `ω`. -/
  omega : List Bool
  /-- Binary word for `σ`. -/
  sigma : List Bool
  /-- Binary word for `δ`. -/
  delta : List Bool
  deriving DecidableEq, Inhabited

/-- Encoding of `PbsSignatureWord` as `(rho, omega, sigma, delta)`. -/
dec_structure encPbsSignatureWord decoderPbsSignatureWord : PbsSignatureWord where
  rho : Decoder.bits, omega : Decoder.bits, sigma : Decoder.bits, delta : Decoder.bits

/-- Decode `raw` into a `PbsSignatureWord`, returning the non-canonical sentinel
`⟨[false], [], [], []⟩` whenever `encPbsSignatureWord` does not round-trip to `raw`. -/
@[expose] def decodeCanonicalPbsSignatureWord (raw : List Bool) : PbsSignatureWord :=
  let sig := decoderPbsSignatureWord.decode raw
  if encPbsSignatureWord sig == raw then sig else ⟨[false], [], [], []⟩

/-- `decodeCanonicalPbsSignatureWord` inverts `encPbsSignatureWord`. -/
theorem decodeCanonicalPbsSignatureWord_enc (sig : PbsSignatureWord) :
    decodeCanonicalPbsSignatureWord (encPbsSignatureWord sig) = sig := by
  simp only [decodeCanonicalPbsSignatureWord, Decoder.decode_enc, beq_self_eq_true, ↓reduceIte]

/-- Composition polynomial-time certificate for `decodeCanonicalPbsSignatureWord`. -/
@[fun_prop] theorem computableInPolyTime_decodeCanonicalPbsSignatureWord
    {α : Type} {encIn : α ↪ List Bool} {raw : α → List Bool}
    (hraw : ComputableInPolyTime raw encIn encBits) :
    ComputableInPolyTime (fun p => decodeCanonicalPbsSignatureWord (raw p))
      encIn encPbsSignatureWord := by
  have henc : ComputableInPolyTime (fun s : PbsSignatureWord => encPbsSignatureWord s)
      encPbsSignatureWord encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  realize_ppt [decodeCanonicalPbsSignatureWord]

/-- Encoding of a pair `(pk, z)` or `(sk, z)` as framed bit strings. -/
abbrev encPbsKeyPairWord : (List Bool × List Bool) ↪ List Bool :=
  encProd encBits encBits

/-- Encoding of a partially blind signature random-oracle point `(cm', z, msg)`. -/
abbrev encPbsHashInput : (PbsCommitPairWord × List Bool × List Bool) ↪ List Bool :=
  encProd encPbsCommitPairWord (encProd encBits encBits)

variable (F : PrimeOrderGroupFamily)

/-! ### Typed-to-word conversions -/

/-- Canonical word encoding of typed `SignerCoins (F.order d)`. -/
@[expose] def toPbsSignerCoinsWord (d : F.Desc) (sc : SignerCoins (F.order d)) :
    PbsSignerCoinsWord :=
  ⟨F.encScalar d sc.u, F.encScalar d sc.s, F.encScalar d sc.d⟩

/-- Total scalar decoding of `PbsSignerCoinsWord` modulo `F.order d`. -/
@[expose] def decodePbsSignerCoins (d : F.Desc) (sc : PbsSignerCoinsWord) :
    SignerCoins (F.order d) :=
  ⟨ofBits sc.u, ofBits sc.s, ofBits sc.d⟩

@[simp] theorem decodePbsSignerCoins_toWord (d : F.Desc) (sc : SignerCoins (F.order d)) :
    F.decodePbsSignerCoins d (F.toPbsSignerCoinsWord d sc) = sc := by
  simp [decodePbsSignerCoins, toPbsSignerCoinsWord, encScalar, encNat_apply, ofBits_bits]

/-- Canonical word encoding of typed `BlindingCoins (F.order d)`. -/
def toPbsBlindingCoinsWord (d : F.Desc) (bc : BlindingCoins (F.order d)) :
    PbsBlindingCoinsWord :=
  ⟨F.encScalar d bc.t₁, F.encScalar d bc.t₂, F.encScalar d bc.t₃, F.encScalar d bc.t₄⟩

/-- Total scalar decoding of `PbsBlindingCoinsWord` modulo `F.order d`. -/
@[expose] def decodePbsBlindingCoins (d : F.Desc) (bc : PbsBlindingCoinsWord) :
    BlindingCoins (F.order d) :=
  ⟨ofBits bc.t₁, ofBits bc.t₂, ofBits bc.t₃, ofBits bc.t₄⟩

@[simp] theorem decodePbsBlindingCoins_toWord (d : F.Desc) (bc : BlindingCoins (F.order d)) :
    F.decodePbsBlindingCoins d (F.toPbsBlindingCoinsWord d bc) = bc := by
  simp [decodePbsBlindingCoins, toPbsBlindingCoinsWord, encScalar, encNat_apply, ofBits_bits]

/-- Canonical word encoding of `CommitPair (F.Carrier d)`. -/
@[expose] def toPbsCommitPairWord (d : F.Desc) (cm : CommitPair (F.Carrier d)) :
    PbsCommitPairWord :=
  ⟨F.encode d cm.a, F.encode d cm.b⟩

/-- Canonical word encoding of typed `SignerResp (F.order d)`. -/
@[expose] def toPbsSignerRespWord (d : F.Desc) (resp : SignerResp (F.order d)) :
    PbsSignerRespWord :=
  ⟨F.encScalar d resp.r, F.encScalar d resp.c, F.encScalar d resp.s, F.encScalar d resp.d⟩

/-- Total scalar decoding of `PbsSignerRespWord` modulo `F.order d`. -/
@[expose] def decodePbsSignerResp (d : F.Desc) (resp : PbsSignerRespWord) :
    SignerResp (F.order d) :=
  ⟨ofBits resp.r, ofBits resp.c, ofBits resp.s, ofBits resp.d⟩

@[simp] theorem decodePbsSignerResp_toWord (d : F.Desc) (resp : SignerResp (F.order d)) :
    F.decodePbsSignerResp d (F.toPbsSignerRespWord d resp) = resp := by
  ext <;> simp [decodePbsSignerResp, toPbsSignerRespWord, encScalar, encNat_apply, ofBits_bits]

/-- Canonical word encoding of typed `PartiallyBlindSig.Signature (F.order d)`. -/
@[expose] def toPbsSignatureWord (d : F.Desc)
    (sig : Protocols.PartiallyBlindSig.Signature (F.order d)) : PbsSignatureWord :=
  ⟨F.encScalar d sig.rho, F.encScalar d sig.omega, F.encScalar d sig.sigma, F.encScalar d sig.delta⟩

/-- Total scalar decoding of `PbsSignatureWord` modulo `F.order d`. -/
@[expose] def decodePbsSignature (d : F.Desc) (sig : PbsSignatureWord) :
    Protocols.PartiallyBlindSig.Signature (F.order d) :=
  ⟨ofBits sig.rho, ofBits sig.omega, ofBits sig.sigma, ofBits sig.delta⟩

@[simp] theorem decodePbsSignature_toWord (d : F.Desc)
    (sig : Protocols.PartiallyBlindSig.Signature (F.order d)) :
    F.decodePbsSignature d (F.toPbsSignatureWord d sig) = sig := by
  ext <;> simp [decodePbsSignature, toPbsSignatureWord, encScalar, encNat_apply, ofBits_bits]

/-! ### Word-level protocol operations and polynomial-time certificates -/

/-- Word-level signer first-move commitment `(u • g, s • g + d • z)`. -/
@[expose] def pbsSignerCommitWord (d : F.Desc) (z : List Bool) (sc : PbsSignerCoinsWord) :
    PbsCommitPairWord :=
  let g := F.encode d (F.generator d)
  ⟨F.smul (d, ofBits sc.u, g),
   F.add (d, F.smul (d, ofBits sc.s, g), F.smul (d, ofBits sc.d, z))⟩

/-- `pbsSignerCommitWord` matches `PartiallyBlindSig.signerCommit` on canonical `z`. -/
@[simp] theorem pbsSignerCommitWord_encode (d : F.Desc) (zv : F.Carrier d)
    (sc : PbsSignerCoinsWord) :
    F.pbsSignerCommitWord d (F.encode d zv) sc =
      F.toPbsCommitPairWord d (signerCommit (F.generator d) zv (F.decodePbsSignerCoins d sc)) := by
  simp [pbsSignerCommitWord, toPbsCommitPairWord, signerCommit, decodePbsSignerCoins,
    F.smul_encode, F.add_encode]

/-- Composition polynomial-time certificate for `pbsSignerCommitWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsSignerCommitWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {z : α → List Bool} {sc : α → PbsSignerCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hz : ComputableInPolyTime z encIn encBits)
    (hsc : ComputableInPolyTime sc encIn encPbsSignerCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsSignerCommitWord (d p) (z p) (sc p))
      encIn encPbsCommitPairWord := by
  realize_ppt [pbsSignerCommitWord]

/-- Word-level user blinded commitment `(a + t₁•g + t₂•pk, b + t₃•g + t₄•z)`. -/
@[expose] def pbsBlindCommitWord (d : F.Desc) (pk z : List Bool) (cm : PbsCommitPairWord)
    (bc : PbsBlindingCoinsWord) : PbsCommitPairWord :=
  let g := F.encode d (F.generator d)
  ⟨F.add (d, cm.a, F.add (d, F.smul (d, ofBits bc.t₁, g), F.smul (d, ofBits bc.t₂, pk))),
   F.add (d, cm.b, F.add (d, F.smul (d, ofBits bc.t₃, g), F.smul (d, ofBits bc.t₄, z)))⟩

/-- `pbsBlindCommitWord` matches `PartiallyBlindSig.blindCommit` on canonical elements. -/
@[simp] theorem pbsBlindCommitWord_encode (d : F.Desc) (u zv : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (bc : PbsBlindingCoinsWord) :
    F.pbsBlindCommitWord d (F.encode d u) (F.encode d zv) (F.toPbsCommitPairWord d cm) bc =
      F.toPbsCommitPairWord d
        (blindCommit (F.generator d) u zv cm (F.decodePbsBlindingCoins d bc)) := by
  simp [pbsBlindCommitWord, toPbsCommitPairWord, blindCommit, decodePbsBlindingCoins,
    F.smul_encode, F.add_encode, add_assoc]

/-- Composition polynomial-time certificate for `pbsBlindCommitWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsBlindCommitWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk z : α → List Bool} {cm : α → PbsCommitPairWord}
    {bc : α → PbsBlindingCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hpk : ComputableInPolyTime pk encIn encBits)
    (hz : ComputableInPolyTime z encIn encBits)
    (hcm : ComputableInPolyTime cm encIn encPbsCommitPairWord)
    (hbc : ComputableInPolyTime bc encIn encPbsBlindingCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsBlindCommitWord (d p) (pk p) (z p) (cm p) (bc p))
      encIn encPbsCommitPairWord := by
  realize_ppt [pbsBlindCommitWord]

/-- Shift `bc.t₁` by `+ 1 mod F.order d` whenever the blinded real-branch commitment hits the
group identity `F.encode d 0` (leaving `(t₂, t₃, t₄)` unchanged), ensuring non-identity blinded
and reconstructed real-branch commitments. -/
@[expose] def pbsShiftBlindingCoinsWord (d : F.Desc) (pk : List Bool) (cm : PbsCommitPairWord)
    (bc : PbsBlindingCoinsWord) : PbsBlindingCoinsWord :=
  let g := F.encode d (F.generator d)
  let a' := F.add (d, cm.a, F.add (d, F.smul (d, ofBits bc.t₁, g), F.smul (d, ofBits bc.t₂, pk)))
  if a' == F.encode d 0 then
    ⟨((ofBits bc.t₁ + 1) % F.order d).bits, bc.t₂, bc.t₃, bc.t₄⟩
  else
    bc

/-- Composition polynomial-time certificate for `pbsShiftBlindingCoinsWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsShiftBlindingCoinsWord
    {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk : α → List Bool} {cm : α → PbsCommitPairWord}
    {bc : α → PbsBlindingCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hpk : ComputableInPolyTime pk encIn encBits)
    (hcm : ComputableInPolyTime cm encIn encPbsCommitPairWord)
    (hbc : ComputableInPolyTime bc encIn encPbsBlindingCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsShiftBlindingCoinsWord (d p) (pk p) (cm p) (bc p))
      encIn encPbsBlindingCoinsWord := by
  have hord := F.computableInPolyTime_order
  realize_ppt [pbsShiftBlindingCoinsWord]

/-- Typed counterpart of `pbsShiftBlindingCoinsWord`: shifts `bc.t₁` by `+ 1` in
`ZMod (F.order d)` whenever `cm.a + (bc.t₁ • g + bc.t₂ • pk) = 0`. -/
@[expose] noncomputable def pbsShiftBlindingCoins (d : F.Desc) (pk : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (bc : BlindingCoins (F.order d)) :
    BlindingCoins (F.order d) :=
  haveI : DecidableEq (F.Carrier d) := Classical.decEq _
  if cm.a + (bc.t₁ • F.generator d + bc.t₂ • pk) = 0 then
    ⟨bc.t₁ + 1, bc.t₂, bc.t₃, bc.t₄⟩
  else
    bc

/-- `pbsShiftBlindingCoinsWord` commutes with `decodePbsBlindingCoins` on encoded group elements. -/
@[simp] theorem decodePbsBlindingCoins_pbsShiftBlindingCoinsWord (d : F.Desc) (u : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (bc : PbsBlindingCoinsWord) :
    F.decodePbsBlindingCoins d
        (F.pbsShiftBlindingCoinsWord d (F.encode d u) (F.toPbsCommitPairWord d cm) bc) =
      F.pbsShiftBlindingCoins d u cm (F.decodePbsBlindingCoins d bc) := by
  classical
  simp only [pbsShiftBlindingCoinsWord, pbsShiftBlindingCoins, toPbsCommitPairWord,
    F.smul_encode, F.add_encode]
  by_cases h0 : cm.a + ((ofBits bc.t₁ : ZMod (F.order d)) • F.generator d +
      (ofBits bc.t₂ : ZMod (F.order d)) • u) = 0
  · simp [h0, decodePbsBlindingCoins, ofBits_bits, ZMod.natCast_mod, Nat.cast_add]
  · simp [h0, beq_eq_false_iff_ne.mpr ((F.encode_injective d).ne h0), decodePbsBlindingCoins]

/-- `pbsShiftBlindingCoins` always produces a non-identity blinded real-branch commitment. -/
theorem blindCommit_a_pbsShiftBlindingCoins_ne_zero (d : F.Desc) (u zv : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (bc : BlindingCoins (F.order d)) :
    (blindCommit (F.generator d) u zv cm (F.pbsShiftBlindingCoins d u cm bc)).a ≠ 0 := by
  classical
  dsimp only [pbsShiftBlindingCoins]
  split_ifs with h0
  · have ha : (blindCommit (F.generator d) u zv cm ⟨bc.t₁ + 1, bc.t₂, bc.t₃, bc.t₄⟩).a =
        (cm.a + (bc.t₁ • F.generator d + bc.t₂ • u)) + F.generator d := by
      simp only [blindCommit, add_smul, one_smul]
      abel
    rw [ha, h0, zero_add]
    exact F.generator_ne_zero d
  · simpa only [blindCommit, add_assoc] using h0

/-- Word-level blinded challenge `((eps - t₂ - t₄) mod q).bits`. -/
@[expose] def pbsBlindChallengeWord (d : F.Desc) (eps : List Bool)
    (bc : PbsBlindingCoinsWord) : List Bool :=
  let q := F.order d
  ((ofBits eps + (q - ofBits bc.t₂ % q) + (q - ofBits bc.t₄ % q)) % q).bits

/-- Scalar cast of `pbsBlindChallengeWord`. -/
@[simp] theorem pbsBlindChallengeWord_cast (d : F.Desc) (eps : List Bool)
    (bc : PbsBlindingCoinsWord) :
    (ofBits (F.pbsBlindChallengeWord d eps bc) : ZMod (F.order d)) =
      (ofBits eps : ZMod (F.order d)) - ofBits bc.t₂ - ofBits bc.t₄ := by
  simp only [pbsBlindChallengeWord, ofBits_bits, ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_sub_mod_eq_neg, ← sub_eq_add_neg]

/-- Composition polynomial-time certificate for `pbsBlindChallengeWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsBlindChallengeWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {eps : α → List Bool} {bc : α → PbsBlindingCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (heps : ComputableInPolyTime eps encIn encBits)
    (hbc : ComputableInPolyTime bc encIn encPbsBlindingCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsBlindChallengeWord (d p) (eps p) (bc p)) encIn encBits := by
  realize_ppt [pbsBlindChallengeWord]

/-- Word-level signer third-move response `(u - (e - d)*sk, e - d, s, d) mod q`. -/
@[expose] def pbsSignerRespondWord (d : F.Desc) (sk e : List Bool) (sc : PbsSignerCoinsWord) :
    PbsSignerRespWord :=
  let q := F.order d
  let c := (ofBits e + (q - ofBits sc.d % q)) % q
  let r := (ofBits sc.u + (q - (c * ofBits sk) % q)) % q
  ⟨r.bits, c.bits, (ofBits sc.s % q).bits, (ofBits sc.d % q).bits⟩

/-- `pbsSignerRespondWord` matches `PartiallyBlindSig.signerRespond` after decoding. -/
@[simp] theorem decodePbsSignerResp_pbsSignerRespondWord (d : F.Desc) (sk e : List Bool)
    (sc : PbsSignerCoinsWord) :
    F.decodePbsSignerResp d (F.pbsSignerRespondWord d sk e sc) =
      signerRespond (ofBits sk : ZMod (F.order d)) (F.decodePbsSignerCoins d sc) (ofBits e) := by
  ext <;> simp [decodePbsSignerResp, pbsSignerRespondWord, signerRespond, decodePbsSignerCoins,
    ofBits_bits, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg,
    ← sub_eq_add_neg]

/-- Composition polynomial-time certificate for `pbsSignerRespondWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsSignerRespondWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {sk e : α → List Bool} {sc : α → PbsSignerCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hsk : ComputableInPolyTime sk encIn encBits)
    (he : ComputableInPolyTime e encIn encBits)
    (hsc : ComputableInPolyTime sc encIn encPbsSignerCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsSignerRespondWord (d p) (sk p) (e p) (sc p))
      encIn encPbsSignerRespWord := by
  realize_ppt [pbsSignerRespondWord]

/-- Word-level unblinding `(r + t₁, c + t₂, s + t₃, d + t₄) mod q`. -/
@[expose] def pbsUnblindWord (d : F.Desc) (resp : PbsSignerRespWord)
    (bc : PbsBlindingCoinsWord) : PbsSignatureWord :=
  let q := F.order d
  ⟨((ofBits resp.r + ofBits bc.t₁) % q).bits,
   ((ofBits resp.c + ofBits bc.t₂) % q).bits,
   ((ofBits resp.s + ofBits bc.t₃) % q).bits,
   ((ofBits resp.d + ofBits bc.t₄) % q).bits⟩

/-- `pbsUnblindWord` matches `PartiallyBlindSig.unblind` canonically. -/
@[simp] theorem pbsUnblindWord_eq (d : F.Desc) (resp : PbsSignerRespWord)
    (bc : PbsBlindingCoinsWord) :
    F.pbsUnblindWord d resp bc =
      F.toPbsSignatureWord d (unblind (F.decodePbsSignerResp d resp)
        (F.decodePbsBlindingCoins d bc)) := by
  ext <;> simp [pbsUnblindWord, toPbsSignatureWord, unblind, decodePbsSignerResp,
    decodePbsBlindingCoins, encScalar, encNat_apply, ← ZMod.val_natCast, Nat.cast_add]

/-- Composition polynomial-time certificate for `pbsUnblindWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsUnblindWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {resp : α → PbsSignerRespWord} {bc : α → PbsBlindingCoinsWord}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hresp : ComputableInPolyTime resp encIn encPbsSignerRespWord)
    (hbc : ComputableInPolyTime bc encIn encPbsBlindingCoinsWord) :
    ComputableInPolyTime (fun p => F.pbsUnblindWord (d p) (resp p) (bc p))
      encIn encPbsSignatureWord := by
  realize_ppt [pbsUnblindWord]

/-- Word-level verifier commitment reconstruction `(ρ•g + ω•pk, σ•g + δ•z)`. -/
@[expose] def pbsReconCommitWord (d : F.Desc) (pk z : List Bool) (sig : PbsSignatureWord) :
    PbsCommitPairWord :=
  let g := F.encode d (F.generator d)
  ⟨F.add (d, F.smul (d, ofBits sig.rho, g), F.smul (d, ofBits sig.omega, pk)),
   F.add (d, F.smul (d, ofBits sig.sigma, g), F.smul (d, ofBits sig.delta, z))⟩

/-- `pbsReconCommitWord` matches `PartiallyBlindSig.reconCommit` on canonical elements. -/
@[simp] theorem pbsReconCommitWord_encode (d : F.Desc) (u zv : F.Carrier d)
    (sig : PbsSignatureWord) :
    F.pbsReconCommitWord d (F.encode d u) (F.encode d zv) sig =
      F.toPbsCommitPairWord d (reconCommit (F.generator d) u zv (F.decodePbsSignature d sig)) := by
  simp [pbsReconCommitWord, toPbsCommitPairWord, reconCommit, decodePbsSignature,
    F.smul_encode, F.add_encode]

/-- Composition polynomial-time certificate for `pbsReconCommitWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsReconCommitWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk z : α → List Bool} {sig : α → PbsSignatureWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hpk : ComputableInPolyTime pk encIn encBits)
    (hz : ComputableInPolyTime z encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encPbsSignatureWord) :
    ComputableInPolyTime (fun p => F.pbsReconCommitWord (d p) (pk p) (z p) (sig p))
      encIn encPbsCommitPairWord := by
  realize_ppt [pbsReconCommitWord]

/-- Boolean check that all four scalar fields of `sig : PbsSignatureWord` satisfy
`ofBits s < F.order d` and `(ofBits s).bits == s`. -/
@[expose] def pbsSigCanonical (d : F.Desc) (sig : PbsSignatureWord) : Bool :=
  (decide (ofBits sig.rho < F.order d) && ((ofBits sig.rho).bits == sig.rho)) &&
  (decide (ofBits sig.omega < F.order d) && ((ofBits sig.omega).bits == sig.omega)) &&
  (decide (ofBits sig.sigma < F.order d) && ((ofBits sig.sigma).bits == sig.sigma)) &&
  (decide (ofBits sig.delta < F.order d) && ((ofBits sig.delta).bits == sig.delta))

/-- Every canonically encoded `toPbsSignatureWord` satisfies `pbsSigCanonical`. -/
@[simp] theorem pbsSigCanonical_toWord (d : F.Desc)
    (sig : Protocols.PartiallyBlindSig.Signature (F.order d)) :
    F.pbsSigCanonical d (F.toPbsSignatureWord d sig) = true := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simp [pbsSigCanonical, toPbsSignatureWord, encScalar, encNat_apply, ofBits_bits, ZMod.val_lt]

/-- `pbsSigCanonical` on `decodeCanonicalPbsSignatureWord raw` checks both canonical wire framing
`encPbsSignatureWord sig == raw` and canonical scalar bounds/bits on `sig`. -/
@[simp] theorem pbsSigCanonical_decodeCanonicalPbsSignatureWord (d : F.Desc) (raw : List Bool) :
    F.pbsSigCanonical d (decodeCanonicalPbsSignatureWord raw) =
      ((encPbsSignatureWord (decoderPbsSignatureWord.decode raw) == raw) &&
        F.pbsSigCanonical d (decoderPbsSignatureWord.decode raw)) := by
  dsimp only [decodeCanonicalPbsSignatureWord]
  cases encPbsSignatureWord (decoderPbsSignatureWord.decode raw) == raw
  · have hf : ((ofBits [false]).bits == [false]) = false := rfl
    simp [pbsSigCanonical, hf]
  · simp

/-- Signature words formed directly from `pbsSignerRespondWord` satisfy `pbsSigCanonical`. -/
@[simp] theorem pbsSigCanonical_pbsSignerRespondWord (d : F.Desc) (sk e : List Bool)
    (sc : PbsSignerCoinsWord) :
    let resp := F.pbsSignerRespondWord d sk e sc
    F.pbsSigCanonical d ⟨resp.r, resp.c, resp.s, resp.d⟩ = true := by
  simp [pbsSigCanonical, pbsSignerRespondWord, ofBits_bits, Nat.mod_lt _ (F.prime_order d).pos]

/-- Composition polynomial-time certificate for `pbsSigCanonical`. -/
@[fun_prop] theorem computableInPolyTime_pbsSigCanonical {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {sig : α → PbsSignatureWord}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsig : ComputableInPolyTime sig encIn encPbsSignatureWord) :
    ComputableInPolyTime (fun p => F.pbsSigCanonical (d p) (sig p)) encIn encBool := by
  have hord := F.computableInPolyTime_order
  realize_ppt [pbsSigCanonical]

/-- Boolean check that all four scalar fields of `resp : PbsSignerRespWord` satisfy
`ofBits s < F.order d` and `(ofBits s).bits == s`. -/
@[expose] def pbsRespCanonical (d : F.Desc) (resp : PbsSignerRespWord) : Bool :=
  F.pbsSigCanonical d ⟨resp.r, resp.c, resp.s, resp.d⟩

/-- Every canonically encoded `toPbsSignerRespWord` satisfies `pbsRespCanonical`. -/
@[simp] theorem pbsRespCanonical_toWord (d : F.Desc) (resp : SignerResp (F.order d)) :
    F.pbsRespCanonical d (F.toPbsSignerRespWord d resp) = true :=
  F.pbsSigCanonical_toWord d ⟨resp.r, resp.c, resp.s, resp.d⟩

/-- Responses produced by `pbsSignerRespondWord` satisfy `pbsRespCanonical`. -/
@[simp] theorem pbsRespCanonical_pbsSignerRespondWord (d : F.Desc) (sk e : List Bool)
    (sc : PbsSignerCoinsWord) :
    F.pbsRespCanonical d (F.pbsSignerRespondWord d sk e sc) = true :=
  F.pbsSigCanonical_pbsSignerRespondWord d sk e sc

/-- Composition polynomial-time certificate for `pbsRespCanonical`. -/
@[fun_prop] theorem computableInPolyTime_pbsRespCanonical {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {resp : α → PbsSignerRespWord}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hresp : ComputableInPolyTime resp encIn encPbsSignerRespWord) :
    ComputableInPolyTime (fun p => F.pbsRespCanonical (d p) (resp p)) encIn encBool := by
  realize_ppt [pbsRespCanonical]

/-- Boolean check that `sk : List Bool` is a canonical nonzero scalar `< F.order d`
(`(sk != []) && F.isScalarWord d sk`). -/
@[expose] def pbsSecretKeyValid (d : F.Desc) (sk : List Bool) : Bool :=
  (sk != []) && F.isScalarWord d sk

/-- On `F.encScalar d x`, `pbsSecretKeyValid` decides `x ≠ 0`. -/
@[simp] theorem pbsSecretKeyValid_encScalar (d : F.Desc) (x : ZMod (F.order d)) :
    F.pbsSecretKeyValid d (F.encScalar d x) = decide (x ≠ 0) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have h0 : F.encScalar d 0 = [] := by
    simp [encScalar, encNat_apply, show (0 : ℕ).bits = [] from rfl]
  simp only [pbsSecretKeyValid, F.isScalarWord_encScalar, Bool.and_true, ← h0]
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, (F.encScalar d).injective.ne_iff]

/-- `pbsSecretKeyValid d sk = true` iff `sk = F.encScalar d x` for a nonzero
`x : ZMod (F.order d)`. -/
theorem pbsSecretKeyValid_eq_true_iff (d : F.Desc) (sk : List Bool) :
    F.pbsSecretKeyValid d sk = true ↔
      ∃ x : ZMod (F.order d), x ≠ 0 ∧ sk = F.encScalar d x := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  rw [pbsSecretKeyValid, Bool.and_eq_true, bne_iff_ne, F.isScalarWord_eq_true_iff]
  refine ⟨fun ⟨hne, x, hx⟩ => ⟨x, fun h => hne ?_, hx⟩, fun ⟨x, hx, hsk⟩ => ?_⟩
  · subst h hx
    simp [encScalar, encNat_apply, show (0 : ℕ).bits = [] from rfl]
  · subst hsk
    have hvalid : F.pbsSecretKeyValid d (F.encScalar d x) = true := by simp [hx]
    exact ⟨bne_iff_ne.mp (Bool.and_eq_true_iff.mp hvalid).1, x, rfl⟩

/-- Composition polynomial-time certificate for `pbsSecretKeyValid`. -/
@[fun_prop] theorem computableInPolyTime_pbsSecretKeyValid {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {sk : α → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk : ComputableInPolyTime sk encIn encBits) :
    ComputableInPolyTime (fun p => F.pbsSecretKeyValid (d p) (sk p)) encIn encBool := by
  realize_ppt [pbsSecretKeyValid]

/-- Word-level signature verification enforcing non-identity reconstructed real-branch commitment
`!(F.add (d, F.smul (d, ofBits sig.rho, g), F.smul (d, ofBits sig.omega, pk)) == F.encode d 0)`,
canonical `< F.order d` binary encodings on all four signature scalars (`pbsSigCanonical`), and
`(omega + delta) = eps (mod q)` for the digest `eps`. -/
@[expose] def pbsVerifyWord (d : F.Desc) (pk : List Bool) (sig : PbsSignatureWord)
    (eps : List Bool) : Bool :=
  let a := F.add (d, F.smul (d, ofBits sig.rho, F.encode d (F.generator d)),
    F.smul (d, ofBits sig.omega, pk))
  !(a == F.encode d 0) &&
    F.pbsSigCanonical d sig &&
    ((ofBits sig.omega + ofBits sig.delta) % F.order d == ofBits eps % F.order d)

/-- `pbsVerifyWord` holds iff the reconstructed real-branch commitment is non-identity, `sig`
satisfies `pbsSigCanonical`, and `omega + delta = eps` in `ZMod (F.order d)`. -/
theorem pbsVerifyWord_eq_true_iff (d : F.Desc) (pk : List Bool) (sig : PbsSignatureWord)
    (eps : List Bool) :
    F.pbsVerifyWord d pk sig eps = true ↔
      F.add (d, F.smul (d, ofBits sig.rho, F.encode d (F.generator d)),
          F.smul (d, ofBits sig.omega, pk)) ≠ F.encode d 0 ∧
        F.pbsSigCanonical d sig = true ∧
        (F.decodePbsSignature d sig).omega + (F.decodePbsSignature d sig).delta =
          (ofBits eps : ZMod (F.order d)) := by
  simp only [pbsVerifyWord, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    decodePbsSignature, beq_iff_eq, ← ZMod.natCast_eq_natCast_iff' (c := F.order d),
    Nat.cast_add, and_assoc]

/-- Composition polynomial-time certificate for `pbsVerifyWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsVerifyWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk : α → List Bool} {sig : α → PbsSignatureWord} {eps : α → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encPbsSignatureWord)
    (heps : ComputableInPolyTime eps encIn encBits) :
    ComputableInPolyTime (fun p => F.pbsVerifyWord (d p) (pk p) (sig p) (eps p))
      encIn encBool := by
  realize_ppt [pbsVerifyWord]

/-! ### Deterministic completeness -/

/-- Full 4-move word-level completeness: for valid `sk`, canonical `u, zv`, coins `sc, bc` with
nonzero blinded real-branch commitment, and any digest word `eps`, unblinding recovers `blindCommit`
and passes `pbsVerifyWord`. -/
theorem pbsVerifyWord_unblind_honest (d : F.Desc) (sk : List Bool) (u zv : F.Carrier d)
    (hsk : (ofBits sk : ZMod (F.order d)) • F.generator d = u) (sc : PbsSignerCoinsWord)
    (bc : PbsBlindingCoinsWord) (eps : List Bool)
    (ha : (blindCommit (F.generator d) u zv
      (signerCommit (F.generator d) zv (F.decodePbsSignerCoins d sc))
      (F.decodePbsBlindingCoins d bc)).a ≠ 0) :
    let cm := F.pbsSignerCommitWord d (F.encode d zv) sc
    let cm' := F.pbsBlindCommitWord d (F.encode d u) (F.encode d zv) cm bc
    let e := F.pbsBlindChallengeWord d eps bc
    let resp := F.pbsSignerRespondWord d sk e sc
    let sig := F.pbsUnblindWord d resp bc
    F.pbsReconCommitWord d (F.encode d u) (F.encode d zv) sig = cm' ∧
      F.pbsVerifyWord d (F.encode d u) sig eps = true := by
  subst hsk
  have hrecEq : reconCommit (F.generator d) ((ofBits sk : ZMod (F.order d)) • F.generator d) zv
      (unblind (signerRespond (ofBits sk : ZMod (F.order d)) (F.decodePbsSignerCoins d sc)
        ((ofBits eps : ZMod (F.order d)) - ofBits bc.t₂ - ofBits bc.t₄))
        (F.decodePbsBlindingCoins d bc)) =
      blindCommit (F.generator d) ((ofBits sk : ZMod (F.order d)) • F.generator d) zv
        (signerCommit (F.generator d) zv (F.decodePbsSignerCoins d sc))
        (F.decodePbsBlindingCoins d bc) := by
    ext <;> simp only [reconCommit, unblind, blindCommit, signerRespond, signerCommit] <;> module
  have haEq := congrArg CommitPair.a hrecEq
  simp only [reconCommit] at haEq
  refine ⟨by
    simp only [pbsSignerCommitWord_encode, pbsBlindCommitWord_encode, pbsUnblindWord_eq,
      pbsReconCommitWord_encode, decodePbsSignature_toWord,
      decodePbsSignerResp_pbsSignerRespondWord, pbsBlindChallengeWord_cast, hrecEq], ?_⟩
  rw [pbsVerifyWord_eq_true_iff]
  simp only [pbsUnblindWord_eq, pbsSigCanonical_toWord, decodePbsSignature_toWord,
    decodePbsSignerResp_pbsSignerRespondWord, pbsBlindChallengeWord_cast, true_and]
  refine ⟨?_, by simp only [unblind, signerRespond, decodePbsBlindingCoins]; ring⟩
  simpa only [toPbsSignatureWord, encScalar, Function.Embedding.coeFn_mk, encNat_apply,
    ofBits_bits, ZMod.natCast_zmod_val, F.smul_encode, F.add_encode, haEq] using
    (F.encode_injective d).ne ha

/-! ### Fair-coin samplers and native ROM execution -/

/-- Fair-coin sampler of `PbsSignerCoinsWord`: draws nonzero commitment nonce
`u ← F.sampleNonzeroExp n d` and simulated branch scalars `s, dv ← F.sampleExp n d`. -/
@[expose] noncomputable def pbsSampleSignerCoins (n : ℕ) (d : F.Desc) :
    ProbComp PbsSignerCoinsWord := do
  let u ← F.sampleNonzeroExp n d
  let s ← F.sampleExp n d
  let dv ← F.sampleExp n d
  return ⟨(u % F.order d).bits, (s % F.order d).bits, (dv % F.order d).bits⟩

/-- `pbsSampleSignerCoins` is uniform strict PPT. -/
theorem isPPTOn_pbsSampleSignerCoins :
    IsPPTOn (encProd encUnary F.encDesc) encPbsSignerCoinsWord
      (fun input => F.pbsSampleSignerCoins input.1 input.2) := by
  realize_ppt [pbsSampleSignerCoins]

/-- Every `sc` in `(ProbComp.eval (F.pbsSampleSignerCoins n d)).support` has nonzero commitment
nonce `(ofBits sc.u : ZMod (F.order d)) ≠ 0` (so `sc.u ≠ []`). -/
theorem ofBits_u_ne_zero_of_mem_pbsSampleSignerCoins (n : ℕ) (d : F.Desc)
    {sc : PbsSignerCoinsWord}
    (hsc : sc ∈ (ProbComp.eval (F.pbsSampleSignerCoins n d)).support) :
    (ofBits sc.u : ZMod (F.order d)) ≠ 0 := by
  supp_cases hsc [pbsSampleSignerCoins] with ⟨u, hu, s, -, dv, -, rfl⟩
  simp only [ofBits_bits, ZMod.natCast_mod]
  exact F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hu

/-- `pbsSampleSignerCoins` is within `3 / 2 ^ n` of uniform nonzero-nonce
`(ZMod (F.order d))ˣ × ZMod (F.order d) × ZMod (F.order d)` triples. -/
theorem closeTo_pbsSampleSignerCoins_units (n : ℕ) (d : F.Desc) :
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    CloseTo
      ((PMF.uniformOfFintype ((ZMod (F.order d))ˣ × ZMod (F.order d) × ZMod (F.order d))).map
        fun (u, s, dv) => F.toPbsSignerCoinsWord d ⟨(u : ZMod (F.order d)), s, dv⟩)
      (ProbComp.eval (F.pbsSampleSignerCoins n d)) (3 / 2 ^ n : ℝ≥0) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have hu := (F.closeTo_sampleNonzeroExp_units n d).symm
  have h1 := F.closeTo_uniform_sampleExp n d
  convert hu.bind fun u _ => h1.bind fun s _ =>
    h1.map fun dv => F.toPbsSignerCoinsWord d ⟨u, s, dv⟩ using 1
  · relabel_uniform
      (Equiv.refl ((ZMod (F.order d))ˣ × ZMod (F.order d) × ZMod (F.order d)))
  · simp only [pbsSampleSignerCoins, pmf_norm, toPbsSignerCoinsWord, encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_natCast, ← PMF.bind_pure_comp]
  · exact_mod_cast (by ring : (3 / 2 ^ n : ℝ≥0) = 1 / 2 ^ n + (1 / 2 ^ n + 1 / 2 ^ n))

/-- `pbsSampleSignerCoins` is within `(F.order d)⁻¹ + 3 / 2 ^ n` of uniform
`ZMod (F.order d)` triples. -/
theorem closeTo_pbsSampleSignerCoins (n : ℕ) (d : F.Desc) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        fun (u, s, dv) => F.toPbsSignerCoinsWord d ⟨u, s, dv⟩)
      (ProbComp.eval (F.pbsSampleSignerCoins n d))
      ((F.order d : ℝ≥0)⁻¹ + 3 / 2 ^ n : ℝ≥0) := by
  have hu := F.closeTo_sampleNonzeroExp_uniform n d
  have h1 := F.closeTo_uniform_sampleExp n d
  convert hu.bind fun u _ => h1.bind fun s _ =>
    h1.map fun dv => F.toPbsSignerCoinsWord d ⟨u, s, dv⟩ using 1
  · relabel_uniform (Equiv.refl (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))
  · simp only [pbsSampleSignerCoins, pmf_norm, toPbsSignerCoinsWord, encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_natCast, ← PMF.bind_pure_comp]
  · exact_mod_cast (by ring :
      ((F.order d : ℝ≥0)⁻¹ + 3 / 2 ^ n : ℝ≥0) =
        ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n) + (1 / 2 ^ n + 1 / 2 ^ n))

/-- Fair-coin `sampleExp` sampler of `PbsBlindingCoinsWord` (`4` exponent draws). -/
noncomputable def pbsSampleBlindingCoins (n : ℕ) (d : F.Desc) :
    ProbComp PbsBlindingCoinsWord := do
  let t₁ ← F.sampleExp n d
  let t₂ ← F.sampleExp n d
  let t₃ ← F.sampleExp n d
  let t₄ ← F.sampleExp n d
  return ⟨(t₁ % F.order d).bits, (t₂ % F.order d).bits,
    (t₃ % F.order d).bits, (t₄ % F.order d).bits⟩

/-- `pbsSampleBlindingCoins` is uniform strict PPT. -/
theorem isPPTOn_pbsSampleBlindingCoins :
    IsPPTOn (encProd encUnary F.encDesc) encPbsBlindingCoinsWord
      (fun input => F.pbsSampleBlindingCoins input.1 input.2) := by
  realize_ppt [pbsSampleBlindingCoins]

/-- Ideal uniform law of encoded blinding coins. -/
@[expose] noncomputable def pbsIdealBlindingCoins (d : F.Desc) : PMF PbsBlindingCoinsWord :=
  (PMF.uniformOfFintype (BlindingCoins (F.order d))).map (F.toPbsBlindingCoinsWord d)

/-- `pbsSampleBlindingCoins` is within `4 / 2 ^ n` of `pbsIdealBlindingCoins`. -/
theorem closeTo_pbsSampleBlindingCoins (n : ℕ) (d : F.Desc) :
    CloseTo (F.pbsIdealBlindingCoins d) (ProbComp.eval (F.pbsSampleBlindingCoins n d))
      (4 / 2 ^ n : ℝ≥0) := by
  have h1 := F.closeTo_uniform_sampleExp n d
  convert h1.bind fun t₁ _ => h1.bind fun t₂ _ => h1.bind fun t₃ _ =>
    h1.map fun t₄ => F.toPbsBlindingCoinsWord d ⟨t₁, t₂, t₃, t₄⟩ using 1
  · rw [pbsIdealBlindingCoins]
    relabel_uniform (⟨fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, fun x => (x.t₁, x.t₂, x.t₃, x.t₄),
      fun ⟨_, _, _, _⟩ => rfl, fun ⟨_, _, _, _⟩ => rfl⟩ : _ ≃ BlindingCoins (F.order d))
  · simp only [pbsSampleBlindingCoins, pmf_norm, toPbsBlindingCoinsWord, encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, ZMod.val_natCast, ← PMF.bind_pure_comp]
  · exact_mod_cast (by ring : (4 / 2 ^ n : ℝ≥0) = 1 / 2 ^ n + (1 / 2 ^ n + (1 / 2 ^ n + 1 / 2 ^ n)))

/-- Static-info key generation: draw independent nonzero secret and public-tag exponents
`sk ← F.sampleNonzeroExp n d` and `α ← F.sampleNonzeroExp n d`, set
`pk := F.smul (d, sk, F.encode d (F.generator d))` and
`z := F.smul (d, α, F.encode d (F.generator d))`, and return
`(encPbsKeyPairWord (pk, z), encPbsKeyPairWord ((sk % F.order d).bits, z))`. -/
@[expose] noncomputable def pbsStaticInfoKeyGen (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool × List Bool) := do
  let sk ← F.sampleNonzeroExp n d
  let α ← F.sampleNonzeroExp n d
  let g := F.encode d (F.generator d)
  let z := F.smul (d, α, g)
  return (encPbsKeyPairWord (F.smul (d, sk, g), z), encPbsKeyPairWord ((sk % F.order d).bits, z))

/-- `pbsStaticInfoKeyGen` is uniform strict PPT. -/
theorem isPPTOn_pbsStaticInfoKeyGen :
    IsPPTOn (encProd encUnary F.encDesc) encPbsKeyPairWord
      (fun input => F.pbsStaticInfoKeyGen input.1 input.2) := by
  realize_ppt [pbsStaticInfoKeyGen]

/-- Every key pair in the support of `pbsStaticInfoKeyGen` consists of canonical non-identity
group elements `pk = F.encode d (x • F.generator d)` and `z = F.encode d (α • F.generator d)` with
`x ≠ 0` and `α ≠ 0`, paired with canonical secret scalar `F.encScalar d x`. -/
theorem exists_of_mem_support_pbsStaticInfoKeyGen (n : ℕ) (d : F.Desc)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.pbsStaticInfoKeyGen n d)).support) :
    ∃ x α : ZMod (F.order d), x ≠ 0 ∧ α ≠ 0 ∧
      x • F.generator d ≠ 0 ∧ α • F.generator d ≠ 0 ∧
      keys = (encPbsKeyPairWord
          (F.encode d (x • F.generator d), F.encode d (α • F.generator d)),
        encPbsKeyPairWord (F.encScalar d x, F.encode d (α • F.generator d))) := by
  supp_cases hkeys [pbsStaticInfoKeyGen] with ⟨sk, hsk, α, hα, rfl⟩
  have hsk0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hsk
  have hα0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp n d hα
  refine ⟨sk, α, hsk0, hα0, smul_ne_zero hsk0 (F.generator_ne_zero d),
    smul_ne_zero hα0 (F.generator_ne_zero d), ?_⟩
  simp [F.smul_encode, encScalar, encNat_apply, ZMod.val_natCast]

/-- Ideal uniform nonzero static-info key generation. -/
private noncomputable def pbsStaticInfoIdealKeyGen (d : F.Desc) :
    PMF (List Bool × List Bool) :=
  (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x =>
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun α =>
      (encPbsKeyPairWord
          (F.encode d ((x : ZMod (F.order d)) • F.generator d),
            F.encode d ((α : ZMod (F.order d)) • F.generator d)),
        encPbsKeyPairWord
          (F.encScalar d (x : ZMod (F.order d)),
            F.encode d ((α : ZMod (F.order d)) • F.generator d)))

/-- `pbsStaticInfoKeyGen` is within `2 / 2 ^ n` of `pbsStaticInfoIdealKeyGen`. -/
private theorem closeTo_pbsStaticInfoKeyGen (n : ℕ) (d : F.Desc) :
    CloseTo (F.pbsStaticInfoIdealKeyGen d) (ProbComp.eval (F.pbsStaticInfoKeyGen n d))
      (2 / 2 ^ n : ℝ≥0) := by
  have h1 := (F.closeTo_sampleNonzeroExp_units n d).symm
  convert h1.bind (fun x _ => h1.map fun α =>
    (encPbsKeyPairWord (F.encode d (x • F.generator d), F.encode d (α • F.generator d)),
      encPbsKeyPairWord (F.encScalar d x, F.encode d (α • F.generator d)))) using 1
  · simp [pbsStaticInfoIdealKeyGen, pmf_norm, ← PMF.bind_pure_comp]
  · simp [pbsStaticInfoKeyGen, pmf_norm, F.smul_encode, encScalar, encNat_apply, ZMod.val_natCast]
  · exact_mod_cast (by ring : (2 / 2 ^ n : ℝ≥0) = 1 / 2 ^ n + 1 / 2 ^ n)

/-! ### Static-info word-ROM and native-ROM schemes -/

/-- Witness-indistinguishable Schnorr-OR Sigma protocol for Abe-Okamoto static-info signatures
with non-identity real-branch commitments (`t.2.a ≠ 0`). -/
@[expose] noncomputable def pbsWordSigma (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    SigmaProtocol (ZMod (F.order d) ⊕ ZMod (F.order d)) (F.Carrier d × F.Carrier d)
      (F.Carrier d × CommitPair (F.Carrier d)) (BitString m) PbsSignatureWord where
  State := SignerCoins (F.order d)
  commit w y :=
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    (PMF.uniformOfFintype
      ((ZMod (F.order d))ˣ × ZMod (F.order d) × ZMod (F.order d))).map
      fun (u, s, d') =>
        match w with
        | .inl _ =>
          let sc : SignerCoins (F.order d) := ⟨(u : ZMod (F.order d)), s, d'⟩
          ((y.2, signerCommit (F.generator d) y.2 sc), sc)
        | .inr _ =>
          let x := Classical.choose (F.smul_generator_surjective d y.1)
          let sc : SignerCoins (F.order d) := ⟨(u : ZMod (F.order d)) - s * x, s, d'⟩
          ((y.2, ⟨sc.u • F.generator d + sc.s • y.1, sc.d • F.generator d⟩), sc)
  respond w _ sc eps :=
    match w with
    | .inl x =>
      let resp := signerRespond x sc (F.challengeEmbedding d hm eps)
      F.toPbsSignatureWord d ⟨resp.r, resp.c, resp.s, resp.d⟩
    | .inr α =>
      let d' := F.challengeEmbedding d hm eps - sc.s
      let s' := sc.d - d' * α
      F.toPbsSignatureWord d ⟨sc.u, sc.s, s', d'⟩
  verify y t eps sigW :=
    let sig := F.decodePbsSignature d sigW
    F.pbsSigCanonical d sigW &&
      decide (t.1 = y.2 ∧ t.2.a ≠ 0 ∧ reconCommit (F.generator d) y.1 y.2 sig = t.2 ∧
        sig.omega + sig.delta = F.challengeEmbedding d hm eps)

/-- Witness relation `(inl x, (pk, z)) ↦ x•g = pk`, `(inr α, (pk, z)) ↦ α•g = z`. -/
@[expose] def PbsOrWitnessRel (d : F.Desc) :
    (ZMod (F.order d) ⊕ ZMod (F.order d)) → (F.Carrier d × F.Carrier d) → Prop
  | .inl x, (pk, _) => x • F.generator d = pk
  | .inr α, (_, z) => α • F.generator d = z

noncomputable instance (d : F.Desc) : DecidableRel (F.PbsOrWitnessRel d) :=
  fun _ _ => Classical.propDecidable _

/-- Characterization of `pbsWordSigma` acceptance. -/
theorem pbsWordSigma_accepts_iff (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (y : F.Carrier d × F.Carrier d) (t : F.Carrier d × CommitPair (F.Carrier d))
    (eps : BitString m) (sigW : PbsSignatureWord) :
    (F.pbsWordSigma d hm).Accepts y t eps sigW ↔
      F.pbsSigCanonical d sigW = true ∧
        t.1 = y.2 ∧ t.2.a ≠ 0 ∧
        reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW) = t.2 ∧
        (F.decodePbsSignature d sigW).omega + (F.decodePbsSignature d sigW).delta =
          F.challengeEmbedding d hm eps := by
  simp only [SigmaProtocol.Accepts, pbsWordSigma, Bool.and_eq_true, decide_eq_true_eq]

/-- `pbsWordSigma` is complete for `PbsOrWitnessRel`. -/
theorem pbsWordSigma_complete (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.pbsWordSigma d hm).Complete (F.PbsOrWitnessRel d) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  intro w ⟨pk, z⟩ hw eps tr hmem
  rcases w with x | α
  · simp only [SigmaProtocol.transcript, pbsWordSigma, pmf_norm] at hmem
    rcases (PMF.mem_support_map_iff _ _ _).mp hmem with ⟨⟨u, s, d'⟩, -, rfl⟩
    dsimp only [PbsOrWitnessRel] at hw
    subst hw
    simp only [pbsWordSigma_accepts_iff, pbsSigCanonical_toWord, decodePbsSignature_toWord,
      reconCommit, signerRespond, signerCommit, CommitPair.mk.injEq, sub_add_cancel, true_and,
      and_true]
    exact ⟨smul_ne_zero u.ne_zero (F.generator_ne_zero d),
      by rw [← mul_smul, ← add_smul, sub_add_cancel]⟩
  · simp only [SigmaProtocol.transcript, pbsWordSigma, pmf_norm] at hmem
    rcases (PMF.mem_support_map_iff _ _ _).mp hmem with ⟨⟨u, s, d'⟩, -, rfl⟩
    dsimp only [PbsOrWitnessRel] at hw
    subst hw
    set x := Classical.choose (F.smul_generator_surjective d pk)
    have hx : x • F.generator d = pk := Classical.choose_spec (F.smul_generator_surjective d pk)
    have hua : ((u : ZMod (F.order d)) - s * x) • F.generator d + s • pk =
        (u : ZMod (F.order d)) • F.generator d := by
      rw [← hx, ← mul_smul, ← add_smul, sub_add_cancel]
    simp only [pbsWordSigma_accepts_iff, pbsSigCanonical_toWord, decodePbsSignature_toWord,
      reconCommit, CommitPair.mk.injEq, hua, add_sub_cancel, true_and, and_true]
    exact ⟨smul_ne_zero u.ne_zero (F.generator_ne_zero d),
      by rw [← mul_smul, ← add_smul, sub_add_cancel]⟩

/-- Witness-free OR simulator for `pbsWordSigma` preserving non-identity `a`-commitments. -/
@[expose] noncomputable def pbsWordSimulate (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (y : F.Carrier d × F.Carrier d) (eps : BitString m) :
    PMF ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) :=
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let x := Classical.choose (F.smul_generator_surjective d y.1)
  (PMF.uniformOfFintype ((ZMod (F.order d))ˣ × ZMod (F.order d) × ZMod (F.order d))).map
    fun (u, omega, sigma) =>
      let rho := (u : ZMod (F.order d)) - omega * x
      let delta := F.challengeEmbedding d hm eps - omega
      let sig : Protocols.PartiallyBlindSig.Signature (F.order d) := ⟨rho, omega, sigma, delta⟩
      ((y.2, reconCommit (F.generator d) y.1 y.2 sig), F.toPbsSignatureWord d sig)

/-- `pbsWordSigma` satisfies exact `SpecialHVZK` with `pbsWordSimulate`. -/
theorem pbsWordSigma_specialHVZK (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.pbsWordSigma d hm).SpecialHVZK (F.PbsOrWitnessRel d) (F.pbsWordSimulate d hm) where
  accepts y eps tr hmem := by
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    supp_cases hmem [pbsWordSimulate] with ⟨⟨u, omega, sigma⟩, -, rfl⟩
    set x := Classical.choose (F.smul_generator_surjective d y.1)
    have hx : x • F.generator d = y.1 := Classical.choose_spec (F.smul_generator_surjective d y.1)
    have hua : ((u : ZMod (F.order d)) - omega * x) • F.generator d + omega • y.1 =
        (u : ZMod (F.order d)) • F.generator d := by
      rw [← hx, ← mul_smul, ← add_smul, sub_add_cancel]
    simp only [pbsWordSigma_accepts_iff, pbsSigCanonical_toWord, decodePbsSignature_toWord,
      reconCommit, hua, add_sub_cancel, true_and, and_true]
    exact smul_ne_zero u.ne_zero (F.generator_ne_zero d)
  transcript_eq w y hw eps := by
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    rcases y with ⟨pk, z⟩
    set c₀ := F.challengeEmbedding d hm eps
    let T := (ZMod (F.order d))ˣ × ZMod (F.order d) × ZMod (F.order d)
    simp only [SigmaProtocol.transcript, pbsWordSimulate, pbsWordSigma]
    symm
    rcases w with x | α
    · dsimp only [PbsOrWitnessRel] at hw
      have hxEq : Classical.choose (F.smul_generator_surjective d pk) = x :=
        F.smul_generator_injective d
          ((Classical.choose_spec (F.smul_generator_surjective d pk)).trans hw.symm)
      relabel_uniform (⟨fun (u, s, d') => (u, c₀ - d', s),
        fun (u, c, s) => (u, s, c₀ - c), fun ⟨_, _, _⟩ => by simp only [sub_sub_cancel],
        fun ⟨_, _, _⟩ => by simp only [sub_sub_cancel]⟩ : T ≃ T) with abc
      rcases abc with ⟨u, s, d'⟩
      simp only [Equiv.coe_fn_mk, Prod.mk.injEq, CommitPair.mk.injEq,
        signerCommit, reconCommit, signerRespond, c₀, hxEq, sub_sub_cancel, true_and, and_true]
      subst hw
      module
    · relabel_uniform (⟨fun (u, c, v) => (u, c, v - (c₀ - c) * α),
        fun (u, c, s) => (u, c, s + (c₀ - c) * α), fun ⟨_, _, _⟩ => by simp only [sub_add_cancel],
        fun ⟨_, _, _⟩ => by simp only [add_sub_cancel_right]⟩ : T ≃ T) with abc
      rcases abc with ⟨u, c, v⟩
      dsimp only [PbsOrWitnessRel] at hw
      simp only [Equiv.coe_fn_mk, Prod.mk.injEq, CommitPair.mk.injEq,
        reconCommit, c₀, true_and, and_true]
      subst hw
      module

/-- Two-fork OR-branch extractor for `pbsWordSigma`. -/
@[expose] noncomputable def pbsWordExtract (d : F.Desc) {m : ℕ} (_ : 2 ^ m ≤ F.order d)
    (_ : F.Carrier d × F.Carrier d) (_ : F.Carrier d × CommitPair (F.Carrier d))
    (_ : BitString m) (sigW₁ : PbsSignatureWord) (_ : BitString m) (sigW₂ : PbsSignatureWord) :
    ZMod (F.order d) ⊕ ZMod (F.order d) :=
  let s₁ := F.decodePbsSignature d sigW₁
  let s₂ := F.decodePbsSignature d sigW₂
  if s₁.omega ≠ s₂.omega then
    .inl (extractDlog s₁.rho s₁.omega s₂.rho s₂.omega)
  else
    .inr (extractDlog s₁.sigma s₁.delta s₂.sigma s₂.delta)

/-- `pbsWordSigma` satisfies `SpecialSoundness` via `PartiallyBlindSig.extract_witness_of_fork`
and `inv_sub_mul_sub_smul_eq_of_smul_add_smul_eq`. -/
theorem pbsWordSigma_specialSoundness (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.pbsWordSigma d hm).SpecialSoundness (F.PbsOrWitnessRel d) (F.pbsWordExtract d hm) := by
  intro ⟨pk, z⟩ ⟨z', cm'⟩ eps₁ sigW₁ eps₂ sigW₂ hne hv₁ hv₂
  obtain ⟨-, rfl, -, hrec₁, hchal₁⟩ := (F.pbsWordSigma_accepts_iff d hm _ _ _ _).mp hv₁
  obtain ⟨-, -, -, hrec₂, hchal₂⟩ := (F.pbsWordSigma_accepts_iff d hm _ _ _ _).mp hv₂
  have hrecon := hrec₁.trans hrec₂.symm
  dsimp only [pbsWordExtract]
  split_ifs with hω
  · exact inv_sub_mul_sub_smul_eq_of_smul_add_smul_eq (congrArg CommitPair.a hrecon) hω
  · exact (extract_witness_of_fork hrecon
      (hchal₁ ▸ hchal₂ ▸ (F.challengeEmbedding d hm).injective.ne hne)).elim
      (fun h => absurd h.1 hω) And.right

/-- Unpredictable commitments for `pbsWordSigma`: `≤ 1 / F.order d` via the `b`-commitment. -/
theorem pbsWordSigma_commit_map_fst_le (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (w : ZMod (F.order d) ⊕ ZMod (F.order d)) (y : F.Carrier d × F.Carrier d)
    (t : F.Carrier d × CommitPair (F.Carrier d)) :
    ((F.pbsWordSigma d hm).commit w y).map Prod.fst t ≤ (F.order d : ℝ≥0∞)⁻¹ := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  classical
  have hsmul (c g : F.Carrier d) :
      ((PMF.uniformOfFintype (ZMod (F.order d))).map (fun s => s • F.generator d + c)) g ≤
        (F.order d : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply]
    rcases em (∃ a : ZMod (F.order d), a • F.generator d + c = g) with ⟨a, rfl⟩ | hg
    · rw [tsum_eq_single a]
      · simp only [↓reduceIte, PMF.uniformOfFintype_apply, ZMod.card, le_rfl]
      · intro b hb
        simp only [add_left_inj, (F.smul_generator_injective d).eq_iff, hb.symm, ↓reduceIte]
    · simp only [show ∀ a : ZMod (F.order d), g ≠ a • F.generator d + c from
        fun a h => hg ⟨a, h.symm⟩, ↓reduceIte, tsum_zero, zero_le]
  rcases w with _ | _
  · refine (PMF.le_map_apply _ (fun p => p.2.b) t).trans ?_
    have hproj :
        (((F.pbsWordSigma d hm).commit (.inl ‹_›) y).map Prod.fst).map (fun p => p.2.b) =
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun d' =>
            (PMF.uniformOfFintype (ZMod (F.order d))).map fun s =>
              s • F.generator d + d' • y.2 := by
      simp only [pbsWordSigma, signerCommit, PMF.map_comp, Function.comp_def]
      calc
        _ = ((PMF.uniformOfFintype
              ((ZMod (F.order d))ˣ × ZMod (F.order d) × ZMod (F.order d))).map Prod.snd).map
              (fun (s, d') => s • F.generator d + d' • y.2) := by
            rw [PMF.map_comp]
            rfl
        _ = (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).map
              (fun (s, d') => s • F.generator d + d' • y.2) := by
            rw [PMF.uniformOfFintype_prod_map_snd]
        _ = _ := by
            relabel_uniform (Equiv.prodComm (ZMod (F.order d)) (ZMod (F.order d)))
    rw [hproj]
    exact PMF.bind_apply_le_on_support _ fun d' _ => hsmul (d' • y.2) t.2.b
  · refine (PMF.le_map_apply _ (fun p => p.2.b) t).trans ?_
    have hproj :
        (((F.pbsWordSigma d hm).commit (.inr ‹_›) y).map Prod.fst).map (fun p => p.2.b) =
          (PMF.uniformOfFintype (ZMod (F.order d))).map (fun d' => d' • F.generator d + 0) := by
      simpa only [pbsWordSigma, add_zero, PMF.map_comp, Function.comp_def] using
        (PMF.map_comp (f := Prod.snd ∘ Prod.snd) (g := (· • F.generator d))
          (PMF.uniformOfFintype
            ((ZMod (F.order d))ˣ × ZMod (F.order d) × ZMod (F.order d)))).symm.trans
          (by simp only [← PMF.map_comp, PMF.uniformOfFintype_prod_map_snd])
    exact hproj ▸ hsmul 0 t.2.b

/-- Injective ROM hash embedding mapping `(msg, (z, cm'))` to `encPbsHashInput (cm', z, msg)`. -/
@[expose] def pbsHashPointEmbedding (d : F.Desc) :
    (List Bool × (F.Carrier d × CommitPair (F.Carrier d))) ↪ List Bool where
  toFun := fun (msg, (z, cm)) =>
    encPbsHashInput (F.toPbsCommitPairWord d cm, F.encode d z, msg)
  inj' := fun (msg₁, (z₁, cm₁)) (msg₂, (z₂, cm₂)) h => by
    obtain ⟨hcm, hzm⟩ := Prod.mk.inj (encPbsHashInput.injective h)
    obtain ⟨hz, hmsg⟩ := Prod.mk.inj hzm
    exact Prod.ext hmsg (Prod.ext (F.encode_injective d hz) (CommitPair.ext
      (F.encode_injective d (congrArg PbsCommitPairWord.a hcm))
      (F.encode_injective d (congrArg PbsCommitPairWord.b hcm))))

/-- Ideal static-info witness-statement key generator over uniform units `((x, α_z) ← units)`. -/
@[expose] noncomputable def pbsIdealWitnessKeyGen (d : F.Desc) :
    PMF ((ZMod (F.order d) ⊕ ZMod (F.order d)) × (F.Carrier d × F.Carrier d)) :=
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x =>
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun α =>
      (.inl (x : ZMod (F.order d)),
        ((x : ZMod (F.order d)) • F.generator d, (α : ZMod (F.order d)) • F.generator d))

theorem mem_support_pbsIdealWitnessKeyGen (d : F.Desc)
    {key : (ZMod (F.order d) ⊕ ZMod (F.order d)) × (F.Carrier d × F.Carrier d)}
    (h : key ∈ (F.pbsIdealWitnessKeyGen d).support) : F.PbsOrWitnessRel d key.1 key.2 := by
  supp_cases h [pbsIdealWitnessKeyGen]
  rfl

/-- Canonical word-ROM Fiat–Shamir instantiation of Abe–Okamoto static-info signatures. -/
@[expose] noncomputable def pbsWordROMScheme (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    ROMSignature.Scheme (F.Carrier d × F.Carrier d)
      ((ZMod (F.order d) ⊕ ZMod (F.order d)) × (F.Carrier d × F.Carrier d))
      (List Bool) ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord)
      (List Bool) (BitString m) :=
  fiatShamir (F.pbsHashPointEmbedding d) (F.pbsWordSigma d hm) (F.pbsIdealWitnessKeyGen d)

/-- Word-ROM scheme correctness. -/
theorem pbsWordROMScheme_correct (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d) :
    (F.pbsWordROMScheme d hm).Correct :=
  fiatShamir_correct (F.pbsHashPointEmbedding d) (F.pbsWordSigma_complete d hm)
    fun _ h => F.mem_support_pbsIdealWitnessKeyGen d h

/-- Adapt a word forger `A` to the canonical statement `(pk, z)` and `(T × Z)` output of
`pbsWordROMScheme`. Non-canonically framed raw signature words decode to the rejected sentinel
`⟨[false], [], [], []⟩` via `decodeCanonicalPbsSignatureWord`. -/
@[expose] def pbsDecodedForger (d : F.Desc) {Digest : Type}
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest) :
    Forger (F.Carrier d × F.Carrier d) (List Bool)
      ((F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord) (List Bool) Digest where
  Coins := A.Coins
  coins := A.coins
  forge y coins :=
    (fun out : List Bool × List Bool =>
      let sigW := decodeCanonicalPbsSignatureWord out.2
      let cm := reconCommit (F.generator d) y.1 y.2 (F.decodePbsSignature d sigW)
      (out.1, ((y.2, cm), sigW))) <$>
    OracleComp.interpret (OracleComp.sumHandler
      (fun msg => (fun s : _ × PbsSignatureWord => encPbsSignatureWord s.2) <$>
        OracleComp.query (spec := ForgerSpec _ _ _ Digest) (Sum.inl msg))
      (fun word => OracleComp.query (spec := ForgerSpec _ _ _ Digest) (Sum.inr word)))
      (A.forge (encPbsKeyPairWord (F.encode d y.1, F.encode d y.2)) coins)

/-- Preserves both call budgets of any word forger. -/
theorem callBounded_pbsDecodedForger (d : F.Desc) {Digest : Type}
    {A : Forger (List Bool) (List Bool) (List Bool) (List Bool) Digest} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) : (F.pbsDecodedForger d A).CallBounded Qs Qro := by
  intro y coins
  refine ⟨?_, ?_⟩ <;> exact (isCostBounded_map_iff _ _ _).mpr <|
    IsCostBounded.interpret (fun q => by
      cases q <;> [exact (isCostBounded_map_iff _ _ _).mpr (.query _); exact .query _])
      (by first | exact (hA _ coins).1 | exact (hA _ coins).2)

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols Protocols.PartiallyBlindSig
  Protocols.SigmaProtocol Protocols.ROMSignature OracleComp PrimeOrderGroupFamily
open scoped ENNReal NNReal

/-- Input record `(secParam, desc, width, pk, sk, tag, msg)` of `pbsSignSessionHonest`. -/
@[ext] structure PbsSessionInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Challenge bit-length. -/
  width : ℕ
  /-- Signer public key word. -/
  pk : List Bool
  /-- Signer secret key word. -/
  sk : List Bool
  /-- Shared public info tag word. -/
  tag : List Bool
  /-- Signed message word. -/
  msg : List Bool

/-- Encoding of `PbsSessionInput F`. -/
enc_structure encPbsSessionInput (F : DecodablePrimeOrderGroupFamily) : PbsSessionInput F where
  secParam : encUnary, desc : (F.encDesc), width : encUnary, pk : encBits,
  sk : encBits, tag : encBits, msg : encBits

/-- Input record `(desc, width, pk, tag, msg, sig)` of `pbsROMVerify`. -/
@[ext] structure PbsVerifyInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Group description. -/
  desc : F.Desc
  /-- Challenge bit-length. -/
  width : ℕ
  /-- Signer public key word. -/
  pk : List Bool
  /-- Shared public info tag word. -/
  tag : List Bool
  /-- Signed message word. -/
  msg : List Bool
  /-- Partially blind signature word. -/
  sig : PbsSignatureWord

/-- Encoding of `PbsVerifyInput F`. -/
enc_structure encPbsVerifyInput (F : DecodablePrimeOrderGroupFamily) : PbsVerifyInput F where
  desc : (F.encDesc), width : encUnary, pk : encBits, tag : encBits,
  msg : encBits, sig : encPbsSignatureWord

variable (F : DecodablePrimeOrderGroupFamily)

/-- Boolean public key and tag validation on `(d, pk, z)`: requires both `pk` and `z` to be
canonical non-identity encodings in `F.Carrier d` (`F.isElem` and `!= F.encode d 0`). -/
@[expose] def pbsKeyValid (d : F.Desc) (pk z : List Bool) : Bool :=
  F.isElem (d, pk) && !(pk == F.encode d 0) && F.isElem (d, z) && !(z == F.encode d 0)

/-- On encoded group elements, `pbsKeyValid` decides whether both elements are nonzero. -/
@[simp] theorem pbsKeyValid_encode (d : F.Desc) (u zv : F.Carrier d) :
    F.pbsKeyValid d (F.encode d u) (F.encode d zv) = (decide (u ≠ 0) && decide (zv ≠ 0)) := by
  by_cases hu : u = 0 <;> by_cases hzv : zv = 0 <;>
    simp [pbsKeyValid, hu, hzv, (F.encode_injective d).eq_iff]

/-- `pbsKeyValid d pk z = true` iff `pk` and `z` encode nonzero elements of `F.Carrier d`. -/
theorem pbsKeyValid_eq_true_iff (d : F.Desc) (pk z : List Bool) :
    F.pbsKeyValid d pk z = true ↔
      ∃ u zv : F.Carrier d, u ≠ 0 ∧ zv ≠ 0 ∧ F.encode d u = pk ∧ F.encode d zv = z := by
  constructor
  · intro h
    simp only [pbsKeyValid, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    obtain ⟨⟨⟨hpkE, hpk0⟩, hzE⟩, hz0⟩ := h
    obtain ⟨u, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hpkE
    obtain ⟨zv, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hzE
    exact ⟨u, zv, fun h => hpk0 (congrArg _ h), fun h => hz0 (congrArg _ h), rfl, rfl⟩
  · rintro ⟨u, zv, hu, hzv, rfl, rfl⟩
    simp [hu, hzv]

/-- Composition polynomial-time certificate for `pbsKeyValid`. -/
@[fun_prop] theorem computableInPolyTime_pbsKeyValid {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk z : α → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk : ComputableInPolyTime pk encIn encBits)
    (hz : ComputableInPolyTime z encIn encBits) :
    ComputableInPolyTime (fun p => F.pbsKeyValid (d p) (pk p) (z p)) encIn encBool := by
  realize_ppt [pbsKeyValid]

/-- Word-level signer transcript check: validates canonical non-identity subgroup membership
`F.pbsKeyValid d pk z`, canonical `< F.order d` response scalars `F.pbsRespCanonical d resp`,
non-identity real-branch commitment `!(cm.a == F.encode d 0)`, and the three Abe-Okamoto
transcript equations (`a = r•g + c•pk`, `b = s•g + d•z`, `c + d ≡ e mod q`). -/
@[expose] def pbsViewValidWord (d : F.Desc) (pk z : List Bool) (cm : PbsCommitPairWord)
    (e : List Bool) (resp : PbsSignerRespWord) : Bool :=
  let g := F.encode d (F.generator d)
  let q := F.order d
  F.pbsKeyValid d pk z &&
    F.pbsRespCanonical d resp &&
    !(cm.a == F.encode d 0) &&
    (cm.a == F.add (d, F.smul (d, ofBits resp.r, g), F.smul (d, ofBits resp.c, pk))) &&
    (cm.b == F.add (d, F.smul (d, ofBits resp.s, g), F.smul (d, ofBits resp.d, z))) &&
    ((ofBits resp.c + ofBits resp.d) % q == ofBits e % q)

/-- `pbsViewValidWord` on encoded group elements holds iff `u ≠ 0`, `zv ≠ 0`, `resp` has canonical
`< F.order d` scalars, `cm.a ≠ 0`, and `PartiallyBlindSig.ViewValid` holds. -/
theorem pbsViewValidWord_eq_true_iff (d : F.Desc) (u zv : F.Carrier d)
    (cm : CommitPair (F.Carrier d)) (e : List Bool) (resp : PbsSignerRespWord) :
    F.pbsViewValidWord d (F.encode d u) (F.encode d zv) (F.toPbsCommitPairWord d cm) e resp =
        true ↔
      u ≠ 0 ∧ zv ≠ 0 ∧ F.pbsRespCanonical d resp = true ∧ cm.a ≠ 0 ∧
        ViewValid (F.generator d) u zv cm (ofBits e) (F.decodePbsSignerResp d resp) := by
  simp only [pbsViewValidWord, F.pbsKeyValid_encode, toPbsCommitPairWord, decodePbsSignerResp,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq,
    F.smul_encode, F.add_encode, (F.encode_injective d).ne_iff, (F.encode_injective d).eq_iff,
    ← ZMod.natCast_eq_natCast_iff' (c := F.order d), Nat.cast_add]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨hu, hzv⟩, hcan⟩, hca⟩, ha⟩, hb⟩, hc⟩ => ⟨hu, hzv, hcan, hca, ⟨ha, hb, hc⟩⟩,
    fun ⟨hu, hzv, hcan, hca, ⟨ha, hb, hc⟩⟩ => ⟨⟨⟨⟨⟨⟨hu, hzv⟩, hcan⟩, hca⟩, ha⟩, hb⟩, hc⟩⟩

/-- Composition polynomial-time certificate for `pbsViewValidWord`. -/
@[fun_prop] theorem computableInPolyTime_pbsViewValidWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {pk z e : α → List Bool} {cm : α → PbsCommitPairWord}
    {resp : α → PbsSignerRespWord}
    (hd : ComputableInPolyTime d encIn F.encDesc) (hpk : ComputableInPolyTime pk encIn encBits)
    (hz : ComputableInPolyTime z encIn encBits)
    (hcm : ComputableInPolyTime cm encIn encPbsCommitPairWord)
    (he : ComputableInPolyTime e encIn encBits)
    (hresp : ComputableInPolyTime resp encIn encPbsSignerRespWord) :
    ComputableInPolyTime (fun p => F.pbsViewValidWord (d p) (pk p) (z p) (cm p) (e p) (resp p))
      encIn encBool := by
  realize_ppt [pbsViewValidWord]

/-- Honest word-level signer commitment and response satisfy `pbsViewValidWord` for any challenge
word `e` whenever `u ≠ 0`, `zv ≠ 0`, `(ofBits sk : ZMod q) • g = u`, and
`(ofBits sc.u : ZMod q) ≠ 0`. -/
theorem pbsViewValidWord_honest (d : F.Desc) (sk : List Bool) (u zv : F.Carrier d)
    (hu : u ≠ 0) (hzv : zv ≠ 0)
    (hsk : (ofBits sk : ZMod (F.order d)) • F.generator d = u) (sc : PbsSignerCoinsWord)
    (hu0 : (ofBits sc.u : ZMod (F.order d)) ≠ 0) (e : List Bool) :
    F.pbsViewValidWord d (F.encode d u) (F.encode d zv)
      (F.pbsSignerCommitWord d (F.encode d zv) sc) e (F.pbsSignerRespondWord d sk e sc) = true := by
  subst hsk
  rw [F.pbsSignerCommitWord_encode, F.pbsViewValidWord_eq_true_iff,
    F.decodePbsSignerResp_pbsSignerRespondWord]
  exact ⟨hu, hzv, F.pbsRespCanonical_pbsSignerRespondWord d sk e sc,
    smul_ne_zero hu0 (F.generator_ne_zero d),
    viewValid_honest (F.generator d) zv (ofBits sk : ZMod (F.order d))
      (F.decodePbsSignerCoins d sc) (ofBits e)⟩

/-- Native strict oracle-PPT four-move Abe-Okamoto signing session in the word ROM. Validates
`F.pbsKeyValid d pk z`, `F.pbsSecretKeyValid d sk`, and
`F.smul (d, ofBits sk, F.encode d (F.generator d)) == pk`, shifts `bc.t₁` by `+ 1 mod q` via
`pbsShiftBlindingCoinsWord` if the blinded real-branch commitment hits `F.encode d 0`, queries the
hash oracle once on `(cm', z, msg)`, and returns `none` if key/secret-key validation or
`pbsViewValidWord` fails. -/
@[expose] noncomputable def pbsSignSessionHonest (n : ℕ) (d : F.Desc) (m : ℕ)
    (pk sk z msg : List Bool) : FunctionOracleComp Unit (Option PbsSignatureWord) :=
  if F.pbsKeyValid d pk z && F.pbsSecretKeyValid d sk &&
      (F.smul (d, ofBits sk, F.encode d (F.generator d)) == pk) then do
    let sc ← ProbOracleComp.sample (F.pbsSampleSignerCoins n d)
    let bcRaw ← ProbOracleComp.sample (F.pbsSampleBlindingCoins n d)
    let cm := F.pbsSignerCommitWord d z sc
    let bc := F.pbsShiftBlindingCoinsWord d pk cm bcRaw
    let cm' := F.pbsBlindCommitWord d pk z cm bc
    let eps ← List.take m <$> ProbOracleComp.query ((), encPbsHashInput (cm', z, msg))
    let e := F.pbsBlindChallengeWord d eps bc
    let resp := F.pbsSignerRespondWord d sk e sc
    if F.pbsViewValidWord d pk z cm e resp then
      return some (F.pbsUnblindWord d resp bc)
    else
      return none
  else
    return none

/-- `pbsSignSessionHonest` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_pbsSignSessionHonest :
    IsOraclePPTOn (encPbsSessionInput F) (encSilentOption encPbsSignatureWord)
      (fun p => F.pbsSignSessionHonest p.secParam p.desc p.width p.pk p.sk p.tag p.msg) := by
  have hs1 := F.isPPTOn_pbsSampleSignerCoins
  have hs2 := F.isPPTOn_pbsSampleBlindingCoins
  realize_ppt [pbsSignSessionHonest]

/-- Native word-ROM verification of a `PbsSignatureWord` against public key `pk`, tag `z`,
message `msg`, and `m`-bit hash oracle. Validates canonical non-identity subgroup membership
`F.pbsKeyValid d pk z`, canonical `< F.order d` binary scalar encodings (`pbsSigCanonical`), and
non-identity reconstructed real-branch commitment before accepting. -/
@[expose] def pbsROMVerify (d : F.Desc) (m : ℕ) (pk z msg : List Bool)
    (sig : PbsSignatureWord) : FunctionOracleComp Unit Bool :=
  if F.pbsKeyValid d pk z && F.pbsSigCanonical d sig then do
    let cm' := F.pbsReconCommitWord d pk z sig
    let eps ← List.take m <$> ProbOracleComp.query ((), encPbsHashInput (cm', z, msg))
    return F.pbsVerifyWord d pk sig eps
  else
    return false

/-- `pbsROMVerify` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_pbsROMVerify :
    IsOraclePPTOn (encPbsVerifyInput F) encBool
      (fun p => F.pbsROMVerify p.desc p.width p.pk p.tag p.msg p.sig) := by
  realize_ppt [pbsROMVerify]

/-- Exact completeness of the native four-move signing session followed by `pbsROMVerify` against
any shared lazy uniform `m`-bit random oracle under canonical nonzero secret scalar `sk` matching
`u` and nonzero canonical tag `zv ≠ 0`. -/
theorem pbsSignSessionHonest_complete (n : ℕ) (d : F.Desc) (m : ℕ) (sk : List Bool)
    (u zv : F.Carrier d) (hskCan : F.pbsSecretKeyValid d sk = true) (hzv : zv ≠ 0)
    (hsk : (ofBits sk : ZMod (F.order d)) • F.generator d = u)
    (msg : List Bool) (cache : List (List Bool × BitString m)) :
    (ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st =>
        ((ROMSignature.oracle (BitString m) q.2 st).map (Prod.map List.ofFn id)))
      (do
        match ← F.pbsSignSessionHonest n d m (F.encode d u) sk (F.encode d zv) msg with
        | none => return false
        | some sig => F.pbsROMVerify d m (F.encode d u) (F.encode d zv) msg sig)
      cache).map Prod.fst = PMF.pure true := by
  obtain ⟨x, hx, hskEq⟩ := (F.pbsSecretKeyValid_eq_true_iff d sk).mp hskCan
  have hskCast : (ofBits sk : ZMod (F.order d)) = x := by
    rw [hskEq]
    simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
      ZMod.natCast_zmod_val]
  have hu : u ≠ 0 := hsk ▸ hskCast ▸ smul_ne_zero hx (F.generator_ne_zero d)
  simp only [pbsSignSessionHonest, F.pbsKeyValid_encode, hu, hzv, ne_eq, not_false_eq_true,
    decide_true, hskCan, F.smul_encode, hsk, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    runWith_norm, pmf_norm]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun sc hsc => ?_).trans
    (PMF.bind_const _ _)
  have hu0 := F.ofBits_u_ne_zero_of_mem_pbsSampleSignerCoins n d hsc
  drop_uniform with bcRaw
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun ⟨c₀, st₀⟩ hc₀ => ?_).trans
    (PMF.bind_const _ _)
  have ha : (blindCommit (F.generator d) u zv
      (signerCommit (F.generator d) zv (F.decodePbsSignerCoins d sc))
      (F.decodePbsBlindingCoins d (F.pbsShiftBlindingCoinsWord d (F.encode d u)
        (F.pbsSignerCommitWord d (F.encode d zv) sc) bcRaw))).a ≠ 0 := by
    rw [F.pbsSignerCommitWord_encode, F.decodePbsBlindingCoins_pbsShiftBlindingCoinsWord]
    exact F.blindCommit_a_pbsShiftBlindingCoins_ne_zero d u zv _ _
  obtain ⟨hrec, hver⟩ := F.pbsVerifyWord_unblind_honest d sk u zv hsk sc _ (List.ofFn c₀) ha
  obtain ⟨-, hcan, -⟩ := (F.pbsVerifyWord_eq_true_iff d _ _ (List.ofFn c₀)).mp hver
  have hor := ROMSignature.run_oracle_of_lookup_eq_some
    (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hc₀).1
  dsimp only [StateT.run] at hor
  simp only [List.take_of_length_le (by rw [List.length_ofFn] : (List.ofFn c₀).length ≤ m),
    F.pbsViewValidWord_honest d sk u zv hu hzv hsk sc hu0 _, ↓reduceIte, pbsROMVerify,
    F.pbsKeyValid_encode, hu, hzv, ne_eq, not_false_eq_true, decide_true, hcan, Bool.and_self,
    runWith_norm, pmf_norm, hrec, hor, hver]

/-- Full honest-support completeness of the native four-move signing session followed by
`pbsROMVerify` for every key pair in `(ProbComp.eval (F.pbsStaticInfoKeyGen n d)).support`. -/
theorem pbsSignSessionHonest_complete_of_mem_support (n : ℕ) (d : F.Desc) (m : ℕ)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (F.pbsStaticInfoKeyGen n d)).support)
    (msg : List Bool) (cache : List (List Bool × BitString m)) :
    let (pk, z) := (Decoder.bits.pair Decoder.bits).decode keys.1
    let (sk, _) := (Decoder.bits.pair Decoder.bits).decode keys.2
    (ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st =>
        ((ROMSignature.oracle (BitString m) q.2 st).map (Prod.map List.ofFn id)))
      (do
        match ← F.pbsSignSessionHonest n d m pk sk z msg with
        | none => return false
        | some sig => F.pbsROMVerify d m pk z msg sig)
      cache).map Prod.fst = PMF.pure true := by
  obtain ⟨x, α, hx, -, -, hαg, rfl⟩ := F.exists_of_mem_support_pbsStaticInfoKeyGen n d hkeys
  dsimp only
  simp only [Decoder.decode_enc]
  refine F.pbsSignSessionHonest_complete n d m (F.encScalar d x) _ _ ?_ hαg ?_ msg cache
  · simp only [F.pbsSecretKeyValid_encScalar, ne_eq, hx, not_false_eq_true, decide_true]
  · simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
      ZMod.natCast_zmod_val]

/-- Concrete word-interface static-info scheme with explicit key and signer-coin laws.
Signing validates canonical key-pair framing, canonical nonzero `F.pbsSecretKeyValid d sk`, and
non-identity subgroup tag `z`; verification validates canonical key-pair and signature wire framing,
non-identity subgroup membership `F.pbsKeyValid d pk z`, canonical `< F.order d` binary scalar
encodings (`pbsSigCanonical`), and non-identity reconstructed real-branch commitment. -/
@[expose] noncomputable def pbsStaticInfoEncodedROMScheme (d : F.Desc) (m : ℕ)
    (keyLaw : PMF (List Bool × List Bool))
    (coinsLaw : PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))) :
    ROMSignature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString m) where
  keyGen := keyLaw
  SignCoins := ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)
  signCoins _ _ := coinsLaw
  sign skz msg := fun (u, s, dv) =>
    let (sk, z) := (Decoder.bits.pair Decoder.bits).decode skz
    if (encPbsKeyPairWord (sk, z) == skz) && F.pbsSecretKeyValid d sk &&
        F.isElem (d, z) && !(z == F.encode d 0) then
      let scW := F.toPbsSignerCoinsWord d ⟨u, s, dv⟩
      let cmW := F.pbsSignerCommitWord d z scW
      (fun eps =>
        let resp := F.pbsSignerRespondWord d sk (List.ofFn eps) scW
        encPbsSignatureWord ⟨resp.r, resp.c, resp.s, resp.d⟩) <$>
        OracleComp.query (encPbsHashInput (cmW, z, msg))
    else
      pure []
  verify pkz msg sigWord :=
    let (pk, z) := (Decoder.bits.pair Decoder.bits).decode pkz
    let sigW := decoderPbsSignatureWord.decode sigWord
    if (encPbsKeyPairWord (pk, z) == pkz) && (encPbsSignatureWord sigW == sigWord) &&
        F.pbsKeyValid d pk z && F.pbsSigCanonical d sigW then
      let cmW := F.pbsReconCommitWord d pk z sigW
      (fun eps => F.pbsVerifyWord d pk sigW (List.ofFn eps)) <$>
        OracleComp.query (encPbsHashInput (cmW, z, msg))
    else
      pure false

/-- **The Abe-Okamoto static-info signature scheme in the ROM** with native `sampleNonzeroExp`
keygen, public tag generation, and real-branch commitment nonces (`pbsSampleSignerCoins`). -/
@[expose] noncomputable def pbsStaticInfoNativeROMScheme (n : ℕ) (d : F.Desc) (m : ℕ) :
    ROMSignature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (BitString m) :=
  F.pbsStaticInfoEncodedROMScheme d m (ProbComp.eval (F.pbsStaticInfoKeyGen n d))
    ((ProbComp.eval (F.pbsSampleSignerCoins n d)).map fun sc =>
      (ofBits sc.u, ofBits sc.s, ofBits sc.d))

/-- Full honest-support correctness of `pbsStaticInfoNativeROMScheme`: every signature generated
from any key pair in `pbsStaticInfoKeyGen.support` verifies in the shared random oracle. -/
theorem pbsStaticInfoNativeROMScheme_correct (n : ℕ) (d : F.Desc) (m : ℕ) :
    (F.pbsStaticInfoNativeROMScheme n d m).Correct := by
  intro keys hkeys msg coins hcoins cache sig hsigned cache₁ hverified
  obtain ⟨x, α, hx, -, hxg, hαg, rfl⟩ := F.exists_of_mem_support_pbsStaticInfoKeyGen n d hkeys
  rcases coins with ⟨u, s, dv⟩
  dsimp only [pbsStaticInfoNativeROMScheme, pbsStaticInfoEncodedROMScheme] at hsigned hverified
  obtain ⟨scRaw, hscRaw, hscEq⟩ := (PMF.mem_support_map_iff _ _ (u, s, dv)).mp hcoins
  have hu0 : u ≠ 0 := by
    have := F.ofBits_u_ne_zero_of_mem_pbsSampleSignerCoins n d hscRaw
    rwa [(Prod.mk.inj hscEq).1] at this
  simp only [Decoder.decode_enc, beq_self_eq_true, F.pbsSecretKeyValid_encScalar, ne_eq, hx,
    not_false_eq_true, decide_true, F.isElem_encode,
    beq_eq_false_iff_ne.mpr ((F.encode_injective d).ne hαg),
    Bool.not_false, Bool.and_self, ↓reduceIte] at hsigned hverified
  supp_cases hsigned [OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map] with
    ⟨⟨eps, st₁⟩, hr, rfl⟩
  have hsk : (ofBits (F.encScalar d x) : ZMod (F.order d)) • F.generator d = x • F.generator d := by
    simp only [encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits,
      ZMod.natCast_zmod_val]
  set scW := F.toPbsSignerCoinsWord d ⟨u, s, dv⟩
  set resp := F.pbsSignerRespondWord d (F.encScalar d x) (List.ofFn eps) scW
  have hscWu : (ofBits scW.u : ZMod (F.order d)) ≠ 0 := by
    simpa only [scW, toPbsSignerCoinsWord, encScalar, Function.Embedding.coeFn_mk, encNat_apply,
      ofBits_bits, ZMod.natCast_zmod_val] using hu0
  obtain ⟨-, -, -, hcmA, hvv⟩ := (F.pbsViewValidWord_eq_true_iff d _ _ _ _ _).mp <| by
    simpa only [F.pbsSignerCommitWord_encode] using
      F.pbsViewValidWord_honest d (F.encScalar d x) (x • F.generator d) (α • F.generator d)
        hxg hαg hsk scW hscWu (List.ofFn eps)
  have hrec : F.pbsReconCommitWord d (F.encode d (x • F.generator d))
      (F.encode d (α • F.generator d)) ⟨resp.r, resp.c, resp.s, resp.d⟩ =
      F.pbsSignerCommitWord d (F.encode d (α • F.generator d)) scW := by
    rw [F.pbsReconCommitWord_encode, F.pbsSignerCommitWord_encode]
    exact congrArg (F.toPbsCommitPairWord d)
      (CommitPair.ext hvv.commitA_eq.symm hvv.commitB_eq.symm)
  have hcan : F.pbsSigCanonical d ⟨resp.r, resp.c, resp.s, resp.d⟩ = true :=
    F.pbsSigCanonical_pbsSignerRespondWord d (F.encScalar d x) (List.ofFn eps) scW
  have hver : F.pbsVerifyWord d (F.encode d (x • F.generator d))
      ⟨resp.r, resp.c, resp.s, resp.d⟩ (List.ofFn eps) = true :=
    (F.pbsVerifyWord_eq_true_iff d _ _ _).mpr ⟨by
      change (F.pbsReconCommitWord d (F.encode d (x • F.generator d))
        (F.encode d (α • F.generator d)) ⟨resp.r, resp.c, resp.s, resp.d⟩).a ≠ F.encode d 0
      rw [hrec, F.pbsSignerCommitWord_encode, toPbsCommitPairWord, (F.encode_injective d).ne_iff]
      exact hcmA, hcan, hvv.chal_eq⟩
  simp only [Decoder.decode_enc, beq_self_eq_true, F.pbsKeyValid_encode, hxg, hαg, ne_eq,
    not_false_eq_true, decide_true, hcan, Bool.and_self, ↓reduceIte, hrec,
    OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map] at hverified
  dsimp only [oracle, StateT.run] at hr
  have hor := ROMSignature.run_oracle_of_lookup_eq_some
    (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hr).1
  rw [hor] at hverified
  supp_cases hverified
  exact hver

private theorem pbsStaticInfoEncodedROMScheme_sign_eq {d : F.Desc} {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (keyLaw : PMF (List Bool × List Bool))
    (coinsLaw : PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))
    {x : ZMod (F.order d)} (hx : x ≠ 0) (pk : F.Carrier d) {zv : F.Carrier d} (hzv : zv ≠ 0)
    (msg : List Bool) (p : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) :
    (F.pbsStaticInfoEncodedROMScheme d m keyLaw coinsLaw).sign
        (encPbsKeyPairWord (F.encScalar d x, F.encode d zv)) msg p =
      (fun s : (F.Carrier d × CommitPair (F.Carrier d)) × PbsSignatureWord =>
          encPbsSignatureWord s.2) <$>
        (F.pbsWordROMScheme d hm).sign (.inl x, (pk, zv)) msg
          ((zv, signerCommit (F.generator d) zv ⟨p.1, p.2.1, p.2.2⟩), ⟨p.1, p.2.1, p.2.2⟩) := by
  rcases p with ⟨u, s, dv⟩
  have hz0 := beq_eq_false_iff_ne.mpr ((F.encode_injective d).ne hzv)
  simp only [pbsStaticInfoEncodedROMScheme, pbsWordROMScheme, fiatShamir, pbsWordSigma,
    pbsHashPointEmbedding, Decoder.decode_enc, beq_self_eq_true, F.pbsSecretKeyValid_encScalar,
    ne_eq, hx, not_false_eq_true, decide_true, F.isElem_encode, hz0, Bool.not_false, Bool.and_self,
    ↓reduceIte, pbsSignerCommitWord_encode, decodePbsSignerCoins_toWord, Functor.map_map]
  refine congrArg (· <$> _) (funext fun eps => congrArg encPbsSignatureWord ?_)
  ext <;> simp [pbsSignerRespondWord, toPbsSignerCoinsWord, toPbsSignatureWord, encScalar,
    encNat_apply, ofBits_bits, ← ZMod.val_natCast, Nat.cast_sub (ZMod.val_lt _).le, signerRespond,
    sub_eq_add_neg, show F.challengeEmbedding d hm eps = ofBits (List.ofFn eps) from rfl]

private theorem runWith_pbsStaticInfoEncodedROMScheme_verify_bind {d : F.Desc} {m : ℕ}
    (hm : 2 ^ m ≤ F.order d) (keyLaw : PMF (List Bool × List Bool))
    (coinsLaw : PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)))
    {pk zv : F.Carrier d} (hpk : pk ≠ 0) (hzv : zv ≠ 0) (msg rawSig : List Bool)
    (cache : List (List Bool × BitString m)) (cont : Bool → PMF Bool) :
    (runWith (oracle (BitString m))
      ((F.pbsStaticInfoEncodedROMScheme d m keyLaw coinsLaw).verify
        (encPbsKeyPairWord (F.encode d pk, F.encode d zv)) msg rawSig) cache).bind
        (fun v => cont v.1) =
      (runWith (oracle (BitString m))
        ((F.pbsWordROMScheme d hm).verify (pk, zv) msg
          ((zv, reconCommit (F.generator d) pk zv
              (F.decodePbsSignature d (decodeCanonicalPbsSignatureWord rawSig))),
            decodeCanonicalPbsSignatureWord rawSig)) cache).bind
        (fun v => cont v.1) := by
  have hcanEq := F.pbsSigCanonical_decodeCanonicalPbsSignatureWord d rawSig
  simp only [pbsStaticInfoEncodedROMScheme, pbsWordROMScheme, fiatShamir, pbsWordSigma,
    pbsHashPointEmbedding, Decoder.decode_enc, beq_self_eq_true, F.pbsKeyValid_encode, hpk, hzv,
    ne_eq, not_false_eq_true, decide_true, Bool.true_and, Bool.and_true]
  cases hok : (encPbsSignatureWord (decoderPbsSignatureWord.decode rawSig) == rawSig) &&
      F.pbsSigCanonical d (decoderPbsSignatureWord.decode rawSig)
  · simp [hcanEq.trans hok, runWith_norm, pmf_norm]
  · obtain ⟨hframe, hsig⟩ := Bool.and_eq_true_iff.mp hok
    simp only [↓reduceIte, decodeCanonicalPbsSignatureWord, hframe, F.pbsReconCommitWord_encode]
    refine congrArg (fun p => (runWith (oracle (BitString m)) p cache).bind fun v => cont v.1)
      (congrArg (· <$> _) (funext fun eps => Bool.eq_iff_iff.mpr ?_))
    simp [F.pbsVerifyWord_eq_true_iff, F.smul_encode, F.add_encode, (F.encode_injective d).ne_iff,
      reconCommit, decodePbsSignature, hsig,
      show F.challengeEmbedding d hm eps = ofBits (List.ofFn eps) from rfl]

private noncomputable def pbsIdealNonzeroCoins (d : F.Desc) :
    PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d)) :=
  (PMF.uniformOfFintype ((ZMod (F.order d))ˣ × ZMod (F.order d) × ZMod (F.order d))).map
    fun (u, s, dv) => ((u : ZMod (F.order d)), s, dv)

private theorem runWith_pbsDecodedForger (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (keyLaw : PMF (List Bool × List Bool))
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m))
    {x : ZMod (F.order d)} (hx : x ≠ 0) (pk : F.Carrier d) {zv : F.Carrier d} (hzv : zv ≠ 0)
    (pk₀ zv₀ : F.Carrier d) (coins : A.Coins)
    (state : List (List Bool × BitString m) × List (List Bool)) :
    runWith (handler (F.pbsWordROMScheme d hm) (.inl x, (pk, zv)))
      ((F.pbsDecodedForger d A).forge (pk₀, zv₀) coins) state =
      (runWith (handler (F.pbsStaticInfoEncodedROMScheme d m keyLaw (F.pbsIdealNonzeroCoins d))
        (encPbsKeyPairWord (F.encScalar d x, F.encode d zv)))
        (A.forge (encPbsKeyPairWord (F.encode d pk₀, F.encode d zv₀)) coins) state).map
          (Prod.map (Prod.map id (fun raw =>
            let sigW := decodeCanonicalPbsSignatureWord raw
            ((zv₀, reconCommit (F.generator d) pk₀ zv₀ (F.decodePbsSignature d sigW)), sigW)))
            id) := by
  simp only [pbsDecodedForger, runWith_map, ← OracleComp.substitute_eq_interpret]
  refine congrArg (PMF.map _) (by
    rw [OracleComp.runWith_substitute]
    refine congrArg (fun f => runWith f _ _) (funext fun q => ?_)
    cases q with
    | inl msg =>
      funext st
      simp only [sumHandler, handler, StateT.run, runWith_norm, pmf_norm]
      refine (PMF.bind_map ..).trans
        ((congrArg (PMF.bind _) (funext fun ⟨u, s, dv⟩ => ?_)).trans (PMF.bind_map ..).symm)
      dsimp only [Function.comp]
      rw [F.pbsStaticInfoEncodedROMScheme_sign_eq hm keyLaw (F.pbsIdealNonzeroCoins d) hx pk hzv
        msg ((u : ZMod (F.order d)), s, dv), OracleComp.interpret_map]
      simp only [Functor.map, StateT.map, pmf_norm]
      rfl
    | inr word => simp [sumHandler, handler])

/-- Adaptive signing pays `3 / 2 ^ n` sampler error per signing call, retaining cache and log. -/
private theorem closeTo_runWith_pbsStaticInfoEncodedROMScheme (n : ℕ) (d : F.Desc) (m : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (sk : List Bool) {α : Type}
    (program : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString m)) α)
    {Qs : ℕ} (h : IsCostBounded signingCost program Qs)
    (state : List (List Bool × BitString m) × List (List Bool)) :
    CloseTo
      (runWith (handler (F.pbsStaticInfoEncodedROMScheme d m keyLaw
        ((ProbComp.eval (F.pbsSampleSignerCoins n d)).map fun sc =>
          (ofBits sc.u, ofBits sc.s, ofBits sc.d))) sk) program state)
      (runWith (handler (F.pbsStaticInfoEncodedROMScheme d m keyLaw
        (F.pbsIdealNonzeroCoins d)) sk)
        program state)
      (Qs * (3 / 2 ^ n : ℝ≥0)) := by
  refine Cslib.OracleComp.IsCostBounded.closeTo_runWith h (fun q st => ?_) state
  rcases q with msg | word
  · have hcoins := (F.closeTo_pbsSampleSignerCoins_units n d).symm.map fun w : PbsSignerCoinsWord =>
      ((ofBits w.u : ZMod (F.order d)), (ofBits w.s : ZMod (F.order d)),
        (ofBits w.d : ZMod (F.order d)))
    simp only [PMF.map_comp, Function.comp_def, toPbsSignerCoinsWord, encScalar, encNat_apply,
      Function.Embedding.coeFn_mk, ofBits_bits, ZMod.natCast_zmod_val] at hcoins
    simpa [signingCost, handler, pbsStaticInfoEncodedROMScheme, pbsIdealNonzeroCoins, pmf_norm,
      OracleComp.runWith_eq_run_interpret] using
      hcoins.bind_left fun sc => (runWith (oracle (BitString m))
        ((F.pbsStaticInfoEncodedROMScheme d m keyLaw (F.pbsIdealNonzeroCoins d)).sign sk msg sc)
          st.1).bind fun signed => PMF.pure (signed.1, (signed.2, msg :: st.2))
  · simp [signingCost, handler]

/-- Statistical distance between `pbsStaticInfoNativeROMScheme` and canonical `pbsWordROMScheme`. -/
theorem closeTo_eufCmaGame_pbsStaticInfoNativeROMScheme (n : ℕ) (d : F.Desc) {m : ℕ}
    (hm : 2 ^ m ≤ F.order d)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    CloseTo (eufCmaGame (F.pbsStaticInfoNativeROMScheme n d m) A)
      (eufCmaGame (F.pbsWordROMScheme d hm) (F.pbsDecodedForger d A))
      ((3 * Qs + 2 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
  let S₀ := F.pbsStaticInfoEncodedROMScheme d m (F.pbsStaticInfoIdealKeyGen d)
    (F.pbsIdealNonzeroCoins d)
  have heq : eufCmaGame S₀ A = eufCmaGame (F.pbsWordROMScheme d hm) (F.pbsDecodedForger d A) := by
    simp only [eufCmaGame, pmf_norm, ← OracleComp.runWith_eq_run_interpret]
    rw [show S₀.keyGen = F.pbsStaticInfoIdealKeyGen d from rfl,
      show (F.pbsWordROMScheme d hm).keyGen = (F.pbsIdealWitnessKeyGen d).map fun k => (k.2, k) by
        simp only [pbsWordROMScheme, fiatShamir]]
    simp only [PrimeOrderGroupFamily.pbsStaticInfoIdealKeyGen, pbsIdealWitnessKeyGen, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun α =>
      congrArg (PMF.bind _) (funext fun coins => ?_)))
    have hαg := smul_ne_zero α.ne_zero (F.generator_ne_zero d)
    rw [F.runWith_pbsDecodedForger d hm _ A x.ne_zero _ hαg _ _ coins ([], []), PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨msg, rawSig⟩, cache, log⟩ => ?_)
    simpa only [Function.comp_def, Prod.map, id_eq] using
      F.runWith_pbsStaticInfoEncodedROMScheme_verify_bind hm _ _
        (smul_ne_zero x.ne_zero (F.generator_ne_zero d)) hαg msg rawSig cache
        (fun b => PMF.pure (b && !@List.contains (List Bool) instBEqOfDecidableEq log msg))
  rw [pbsStaticInfoNativeROMScheme, ← heq]
  simp only [S₀, eufCmaGame, pbsStaticInfoEncodedROMScheme, pmf_norm,
    ← OracleComp.runWith_eq_run_interpret]
  convert (F.toPrimeOrderGroupFamily.closeTo_pbsStaticInfoKeyGen n d).symm.bind
    (δ := Qs * (3 / 2 ^ n : ℝ≥0)) (fun keys _ => CloseTo.bind_right A.coins fun coins _ =>
      (F.closeTo_runWith_pbsStaticInfoEncodedROMScheme n d m (F.pbsStaticInfoIdealKeyGen d)
        keys.2 (A.forge keys.1 coins) (hA keys.1 coins).1 ([], [])).bind_left fun f =>
          (runWith (oracle (BitString m)) (S₀.verify keys.1 f.1.1 f.1.2) f.2.1).bind fun v =>
            PMF.pure (v.1 && !@List.contains _ instBEqOfDecidableEq f.2.2 f.1.1)) using 1
  · refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
      congrArg (PMF.bind · _) (congrArg (runWith · _ _) (funext fun q => by cases q <;> rfl))))
  · rfl
  · simp only [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by ring)

/-- Transport an oracle-PPT native word forger against `pbsStaticInfoNativeROMScheme` to a
parameter-only query budget and `pbsWordROMScheme`. -/
theorem exists_closeTo_wordEufCmaGame_pbsStaticInfoNativeROMScheme
    (description : ℕ → F.Desc)
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    (width : ℕ → ℕ) (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    {program : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprogram : IsOraclePPT (encProd encBits encBits) program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
      IsOraclePPTOn encReplayInput (encProd encBits encBits)
        (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word))
          c e keyC keyD) ∧
      ∀ n,
        let A := savedCoinForger machine (encBitString (width n)) c e keyC keyD n
        let budget := savedCoinBudget c e keyC keyD n
        A.CallBounded budget budget ∧
        CloseTo
          (wordEufCmaGame (encBitString (width n))
            (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) (program n))
          (eufCmaGame (F.pbsWordROMScheme (description n) (hwq n))
            (F.pbsDecodedForger (description n) A))
          ((3 * budget + 2 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
  obtain ⟨genC, genD, hgenLength⟩ := F.isPPTOn_pbsStaticInfoKeyGen.length_le
  obtain ⟨keyC, keyD, hinputBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n =>
        genC * ((encProd encUnary F.encDesc (n, description n)).length + 1) ^ genD by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      fun_prop)
  obtain ⟨k, Control, hfinite, machine, c, e, hefficient, hgame⟩ :=
    exists_eufCmaGame_savedCoinForger (gen := fun n => F.pbsStaticInfoKeyGen n (description n))
      (program := program) (fun n keys hkeys => (length_le_encProd_left encBits encBits keys).trans
        ((hgenLength (n, description n) keys hkeys).trans (hinputBound n))) hprogram
  exact ⟨k, Control, hfinite, machine, c, e, keyC, keyD, hefficient, fun n =>
    let ⟨hbudget, heq⟩ := hgame n (BitString (width n)) (encBitString (width n))
      (F.pbsStaticInfoNativeROMScheme n (description n) (width n)) rfl
    ⟨hbudget, heq ▸ F.closeTo_eufCmaGame_pbsStaticInfoNativeROMScheme n (description n)
      (hwq n) _ hbudget⟩⟩

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
