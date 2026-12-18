/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Protocols.Signcryption
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import Mathlib.Data.FinEnum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level Computational Zheng Signcryption (`SDSS1` and `SDSS2`)

This module realizes the word-level algorithms, wire encodings (`enc_structure`), uniform strict
(oracle-)PPT certificates, and bridges to the algebraic core `Cslib.Crypto.Protocols.Signcryption`
for Zheng's discrete-logarithm signcryption schemes `SDSS1` and `SDSS2` (Zheng, CRYPTO 1997;
neither paper nor locator is registered in `references.bib`) over a
`DecodablePrimeOrderGroupFamily` `F`.

Plaintext payloads are `msgLen n`-bit strings (`BitString (msgLen n)`) masked by bitwise XOR
(`Cslib.BitString.listXor`), matching addition in the `AddCommGroup` `BitString (msgLen n)`.
The two random oracles are routed on `SigncryptOp` (`kdf` on group-element words and `hash` on
framed `(keyElem, message)` words encoded via `encSigncryptHashQuery`).

## Main definitions

* `Cslib.Crypto.Signcryption.Variant`: selector between `SDSS1` (`s = k * (r + xA)⁻¹`) and `SDSS2`
  (`s = k * (1 + xA * r)⁻¹`).
* `Cslib.Crypto.Signcryption.SigncryptOp`: random-oracle channel tag (`kdf` or `hash`).
* `Cslib.Crypto.Signcryption.SigncryptPublicKeys`, `SigncryptHashQuery`, `SigncryptKeyPair`,
  `SigncryptCiphertext`: wire records with `enc_structure` encodings.
* `Cslib.Crypto.Signcryption.isHashQuery`, `decodeHashQuery`: canonical polynomial-time membership
  test and partial decoder for `hash` oracle words.
* `Cslib.Crypto.Signcryption.signcryptKeyGenProb`, `signcryptDen`, `signcryptScalar`,
  `signcryptOracleWithNonce`, `signcryptOracleProb`, `unsigncryptOracle`: fair-coin key
  generation, polynomial-time scalar inversion/signing, and word-level signcryption /
  unsigncryption oracle programs.
* `Cslib.Crypto.Signcryption.signcryptROAnswer`: deterministic oracle evaluator pairing typed
  `KDF : F.Carrier d → BitString m` and `H : F.Carrier d × List Bool → ZMod (F.order d)`.

## Main results

* `Cslib.Crypto.Signcryption.isPPTOn_signcryptKeyGenProb`,
  `Cslib.Crypto.Signcryption.computableInPolyTime_signcryptScalar`,
  `Cslib.Crypto.Signcryption.isOraclePPTOn_signcryptOracleProb`,
  `Cslib.Crypto.Signcryption.isOraclePPTOn_unsigncryptOracle`: uniform strict-(oracle-)PPT
  certificates.
* `Cslib.Crypto.Signcryption.run_signcryptOracleProb_eq`,
  `Cslib.Crypto.Signcryption.run_unsigncryptOracle_eq`: exact correspondence with
  `Cslib.Crypto.Protocols.Signcryption.{signcrypt1,signcrypt2,unsigncrypt1,unsigncrypt2}`.
* `Cslib.Crypto.Signcryption.run_unsigncryptOracle_signcryptOracleProb`,
  `Cslib.Crypto.Signcryption.run_unsigncryptOracle_reject`: support-level
  unsigncryption completeness and rejection boundaries (non-canonical group words,
  out-of-range scalars `q ≤ c.r` / `q ≤ c.s`, `c.s = 0`, `SDSS2` `c.r = 0`, and mismatched
  ciphertext length).

## References

* Yuliang Zheng, *Digital Signcryption or How to Achieve Cost(Signature & Encryption) ≪
  Cost(Signature) + Cost(Encryption)*, CRYPTO 1997.
-/

public section

namespace Cslib.Crypto.Signcryption

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Scheme variant, oracle channels, and `enc_structure` wire types -/

/-- Variant of Zheng's discrete-logarithm signcryption scheme (`SDSS1` or `SDSS2`). -/
inductive Variant where
  /-- `SDSS1`: signature scalar `s = k * (r + xA)⁻¹` and key recovery `(s * xB) • (yA + r • g)`. -/
  | sdss1
  /-- `SDSS2`: signature scalar `s = k * (1 + xA * r)⁻¹`, recovery `(s * xB) • (g + r • yA)`. -/
  | sdss2
  deriving DecidableEq

/-- Random-oracle channels queried by Zheng signcryption and its adversaries. -/
inductive SigncryptOp where
  /-- Key-derivation random oracle mapping an encoded group element to a mask word. -/
  | kdf
  /-- Hash random oracle mapping `(K, m)` to a scalar modulo `F.order d`. -/
  | hash
  deriving DecidableEq

instance : FinEnum SigncryptOp :=
  FinEnum.ofList [.kdf, .hash] (by intro x; cases x <;> simp)

instance : Finite SigncryptOp :=
  Finite.of_injective (fun | .kdf => false | .hash => true)
    (by rintro (_ | _) (_ | _) <;> simp)

/-- Challenge public parameters `(d, yA, yB)` given to the adversary. -/
structure SigncryptPublicKeys (F : PrimeOrderGroupFamily) where
  /-- Public group description selecting carrier, order, and generator. -/
  groupParameters : F.Desc
  /-- Encoded sender public key `yA = xA • g`. -/
  senderPublicKey : List Bool
  /-- Encoded receiver public key `yB = xB • g`. -/
  receiverPublicKey : List Bool

/-- Framed wire encoding of `SigncryptPublicKeys`: `groupParameters` (`F.encDesc`), followed by
`senderPublicKey` and `receiverPublicKey` (`encBits`, raw binary bitstrings). -/
enc_structure encSigncryptPublicKeys (F : PrimeOrderGroupFamily) : SigncryptPublicKeys F where
  groupParameters : F.encDesc, senderPublicKey : encBits, receiverPublicKey : encBits

/-- Structured query `(K, m)` to the `hash` random oracle. -/
structure SigncryptHashQuery where
  /-- Encoded shared group element `K`. -/
  keyElem : List Bool
  /-- Message payload word `m`. -/
  message : List Bool
  deriving DecidableEq

/-- Framed wire encoding of `SigncryptHashQuery`: `keyElem` (`encBits`, raw bitstring), followed by
`message` (`encBits`, raw bitstring). -/
enc_structure encSigncryptHashQuery : SigncryptHashQuery where
  keyElem : encBits, message : encBits

/-- Keypair produced by `signcryptKeyGenProb`. -/
structure SigncryptKeyPair where
  /-- Encoded public key `F.encode d ((secretKey : ZMod (F.order d)) • F.generator d)`. -/
  publicKey : List Bool
  /-- Secret exponent residue modulo `F.order d`. -/
  secretKey : ℕ
  deriving DecidableEq

/-- Framed wire encoding of `SigncryptKeyPair`: `publicKey` (`encBits`, raw bitstring), followed by
`secretKey` (`encNat`, binary natural encoding). -/
enc_structure encSigncryptKeyPair : SigncryptKeyPair where
  publicKey : encBits, secretKey : encNat

/-- Word-level signcryption ciphertext `(ct, r, s)`. -/
structure SigncryptCiphertext where
  /-- XOR-masked message `m ⊕ kdf(K)` of bit length `msgLen n`. -/
  ct : List Bool
  /-- Scalar hash commitment `r` modulo `F.order d`. -/
  r : ℕ
  /-- Signature scalar `s` modulo `F.order d`. -/
  s : ℕ
  deriving DecidableEq

/-- Framed wire encoding of `SigncryptCiphertext`: `ct` (`encBits`, raw bitstring), followed by
`r` and `s` (`encNat`, binary natural encodings). -/
enc_structure encSigncryptCiphertext : SigncryptCiphertext where
  ct : encBits, r : encNat, s : encNat

/-! ### 2. Hash-query decoding and polynomial-time group arithmetic -/

/-- Canonical test for `encSigncryptHashQuery` wire format with an in-group `keyElem`. -/
def isHashQuery (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (w : List Bool) : Bool :=
  (w == encSigncryptHashQuery ⟨undelimit w, dropDelimited w⟩) && F.isElem (d, undelimit w)

/-- Canonical partial decoder for `hash` oracle words into `F.Carrier d × List Bool`. -/
def decodeHashQuery (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (w : List Bool) :
    Option (F.Carrier d × List Bool) :=
  if w = encSigncryptHashQuery ⟨undelimit w, dropDelimited w⟩ then
    (F.decode d (undelimit w)).map (·, dropDelimited w)
  else
    none

theorem decodeHashQuery_eq_some_iff {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {w : List Bool} {K : F.Carrier d} {m : List Bool} :
    decodeHashQuery F d w = some (K, m) ↔ w = encSigncryptHashQuery ⟨F.encode d K, m⟩ := by
  constructor
  · intro h
    simp only [decodeHashQuery] at h
    split_ifs at h with hfmt
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨K', hdec, rfl, rfl⟩ := h
      rw [F.encode_eq_of_decode_eq_some hdec] at hfmt
      exact hfmt
  · rintro rfl
    have heq : encSigncryptHashQuery ⟨F.encode d K, m⟩ =
        encSigncryptHashQuery
          ⟨undelimit (encSigncryptHashQuery ⟨F.encode d K, m⟩),
            dropDelimited (encSigncryptHashQuery ⟨F.encode d K, m⟩)⟩ := by
      simp [encSigncryptHashQuery_apply]
    rw [decodeHashQuery, ite_eq_left heq]
    simp [encSigncryptHashQuery_apply, F.decode_encode]

theorem isHashQuery_eq_isSome_decode {F : DecodablePrimeOrderGroupFamily} (d : F.Desc)
    (w : List Bool) :
    isHashQuery F d w = (decodeHashQuery F d w).isSome := by
  simp only [isHashQuery, decodeHashQuery]
  by_cases hfmt : w = encSigncryptHashQuery ⟨undelimit w, dropDelimited w⟩
  · have hb : (w == encSigncryptHashQuery ⟨undelimit w, dropDelimited w⟩) = true :=
      beq_iff_eq.mpr hfmt
    rw [ite_eq_left hfmt, hb, Bool.true_and, Option.isSome_map]
    rfl
  · have hb : (w == encSigncryptHashQuery ⟨undelimit w, dropDelimited w⟩) = false :=
      Bool.eq_false_iff.mpr (by simpa [beq_iff_eq] using hfmt)
    rw [ite_eq_right hfmt, hb, Bool.false_and, Option.isSome_none]

@[fun_prop] theorem computableInPolyTime_isHashQuery {F : DecodablePrimeOrderGroupFamily}
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {w : α → List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => isHashQuery F (d a) (w a)) enc encBool := by
  unfold isHashQuery
  realize_ppt

/-! ### 3. Key generation, modular signature scalar, and word-level signcryption -/

/-- Fair-coin keypair generation for Zheng signcryption at group `d`. -/
@[expose] noncomputable def signcryptKeyGenProb (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp SigncryptKeyPair := do
  let x ← F.sampleExp n d
  return ⟨F.smul (d, x, F.encode d (F.generator d)), x⟩

/-- `signcryptKeyGenProb` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_signcryptKeyGenProb (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd encUnary F.encDesc) encSigncryptKeyPair
      (fun p => signcryptKeyGenProb F p.1 p.2) := by
  unfold signcryptKeyGenProb
  realize_ppt

/-- Denominator residue modulo `F.order d`: `(r + xA) % q` for `sdss1`, `(1 + xA * r) % q` for
`sdss2`. -/
def signcryptDen (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc) (r xA : ℕ) : ℕ :=
  match v with
  | .sdss1 => (r + xA) % F.order d
  | .sdss2 => (1 + xA * r) % F.order d

theorem signcryptDen_lt (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc) (r xA : ℕ) :
    signcryptDen F v d r xA < F.order d := by
  cases v <;> exact Nat.mod_lt _ (F.prime_order d).pos

theorem natCast_signcryptDen (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (r xA : ℕ) :
    (signcryptDen F v d r xA : ZMod (F.order d)) =
      match v with
      | .sdss1 => (r : ZMod (F.order d)) + xA
      | .sdss2 => 1 + (xA : ZMod (F.order d)) * r := by
  cases v <;> simp [signcryptDen]

@[fun_prop] theorem computableInPolyTime_signcryptDen (F : PrimeOrderGroupFamily)
    (v : Variant) {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {r xA : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hr : ComputableInPolyTime r enc encNat)
    (hxA : ComputableInPolyTime xA enc encNat) :
    ComputableInPolyTime (fun a => signcryptDen F v (d a) (r a) (xA a)) enc encNat := by
  cases v <;> unfold signcryptDen <;> realize_ppt

/-- Canonical `< F.order d` signature scalar `s = k * den⁻¹ mod q` (or `0` if `den = 0`). -/
def signcryptScalar (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc) (k r xA : ℕ) : ℕ :=
  let q := F.order d
  let den := signcryptDen F v d r xA
  if den = 0 then 0 else (k * BinaryGcd.modInv den q) % q

theorem signcryptScalar_lt (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (k r xA : ℕ) :
    signcryptScalar F v d k r xA < F.order d := by
  dsimp only [signcryptScalar]
  split_ifs
  · exact (F.prime_order d).pos
  · exact Nat.mod_lt _ (F.prime_order d).pos

theorem signcryptScalar_cast_eq (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (k r xA : ℕ) :
    (signcryptScalar F v d k r xA : ZMod (F.order d)) =
      match v with
      | .sdss1 => (k : ZMod (F.order d)) * ((r : ZMod (F.order d)) + xA)⁻¹
      | .sdss2 => (k : ZMod (F.order d)) * (1 + (xA : ZMod (F.order d)) * r)⁻¹ := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let den := signcryptDen F v d r xA
  have hdenCast := natCast_signcryptDen F v d r xA
  dsimp only [signcryptScalar]
  split_ifs with h0
  · cases v <;> simp only [← hdenCast, h0, Nat.cast_zero, inv_zero, mul_zero]
  · have hpos : 0 < den := Nat.pos_of_ne_zero h0
    have hlt : den < q := signcryptDen_lt F v d r xA
    rw [ZMod.natCast_mod, Nat.cast_mul,
      BinaryGcd.natCast_modInv_eq_inv_of_prime (F.prime_order d) hpos hlt, hdenCast]
    cases v <;> rfl

@[fun_prop] theorem computableInPolyTime_signcryptScalar (F : PrimeOrderGroupFamily)
    (v : Variant) {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {k r xA : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hk : ComputableInPolyTime k enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hxA : ComputableInPolyTime xA enc encNat) :
    ComputableInPolyTime (fun a => signcryptScalar F v (d a) (k a) (r a) (xA a)) enc encNat := by
  unfold signcryptScalar
  realize_ppt

/-- Deterministic ciphertext formation given ephemeral `k`, mask `pad`, and hash residue `r`. -/
@[expose] def signcryptWithCoinsDet (F : PrimeOrderGroupFamily) (v : Variant) (msgLen : ℕ)
    (d : F.Desc) (xA k : ℕ) (pad : List Bool) (r : ℕ) (m : List Bool) : SigncryptCiphertext :=
  ⟨BitString.listXor msgLen [m, pad], r % F.order d,
    signcryptScalar F v d k (r % F.order d) xA⟩

@[fun_prop] private theorem computableInPolyTime_signcryptWithCoinsDet (F : PrimeOrderGroupFamily)
    (v : Variant) {α : Type} {enc : α ↪ List Bool} {msgLen : α → ℕ} {d : α → F.Desc}
    {xA k r : α → ℕ} {pad m : α → List Bool}
    (hmLen : ComputableInPolyTime msgLen enc encUnary)
    (hd : ComputableInPolyTime d enc F.encDesc) (hxA : ComputableInPolyTime xA enc encNat)
    (hk : ComputableInPolyTime k enc encNat) (hpad : ComputableInPolyTime pad enc encBits)
    (hr : ComputableInPolyTime r enc encNat) (hm : ComputableInPolyTime m enc encBits) :
    ComputableInPolyTime
      (fun a => signcryptWithCoinsDet F v (msgLen a) (d a) (xA a) (k a) (pad a) (r a) (m a))
      enc encSigncryptCiphertext := by
  unfold signcryptWithCoinsDet
  realize_ppt

/-- Deterministic-nonce random-oracle stage of Zheng signcryption given ephemeral nonce `k`. -/
@[expose] noncomputable def signcryptOracleWithNonce (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (yBWord : List Bool) (xA : ℕ) (m : List Bool) (k : ℕ) :
    FunctionOracleComp SigncryptOp SigncryptCiphertext := do
  let shared := F.smul (d, k, yBWord)
  let pad ← List.take (msgLen n) <$> ProbOracleComp.query (.kdf, shared)
  let rWord ← List.take (encNat (F.order d)).length <$>
    ProbOracleComp.query (.hash, encSigncryptHashQuery ⟨shared, m⟩)
  return signcryptWithCoinsDet F v (msgLen n) d xA k pad (ofBits rWord) m

/-- Fair-coin word-level random-oracle signcryption algorithm. Truncates `.kdf` replies to
`msgLen n` and `.hash` replies to `(encNat (F.order d)).length`. -/
@[expose] noncomputable def signcryptOracleProb (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (yBWord : List Bool) (xA : ℕ) (m : List Bool) :
    FunctionOracleComp SigncryptOp SigncryptCiphertext := do
  let k ← ProbOracleComp.sample (F.sampleExp n d)
  signcryptOracleWithNonce F v msgLen n d yBWord xA m k

/-- Honest signcryption oracle `signcryptOracleProb` runs in uniform strict oracle PPT. -/
theorem isOraclePPTOn_signcryptOracleProb (F : PrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
    {yBWord m : γ → List Bool} {xA : γ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hyB : ComputableInPolyTime yBWord encIn encBits)
    (hxA : ComputableInPolyTime xA encIn encNat)
    (hm : ComputableInPolyTime m encIn encBits) :
    IsOraclePPTOn encIn encSigncryptCiphertext
      (fun a => signcryptOracleProb F v msgLen (n a) (d a) (yBWord a) (xA a) (m a)) := by
  unfold signcryptOracleProb signcryptOracleWithNonce
  realize_ppt

/-- Key recovery word computed by recipient `xB` on ciphertext scalars `(r, s)`. -/
private def recoverKeyWord (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (yAWord : List Bool) (xB r s : ℕ) : List Bool :=
  let base := match v with
    | .sdss1 => F.add (d, yAWord, F.smul (d, r, F.encode d (F.generator d)))
    | .sdss2 => F.add (d, F.encode d (F.generator d), F.smul (d, r, yAWord))
  F.smul (d, (s * xB) % F.order d, base)

@[fun_prop] private theorem computableInPolyTime_recoverKeyWord (F : PrimeOrderGroupFamily)
    (v : Variant) {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {yAWord : α → List Bool}
    {xB r s : α → ℕ} (hd : ComputableInPolyTime d enc F.encDesc)
    (hyA : ComputableInPolyTime yAWord enc encBits) (hxB : ComputableInPolyTime xB enc encNat)
    (hr : ComputableInPolyTime r enc encNat) (hs : ComputableInPolyTime s enc encNat) :
    ComputableInPolyTime (fun a => recoverKeyWord F v (d a) (yAWord a) (xB a) (r a) (s a))
      enc encBits := by
  unfold recoverKeyWord
  have hmul := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' hs hxB)
    (F.computableInPolyTime_order_comp hd)
  cases v <;> dsimp only
  · exact F.computableInPolyTime_smul_comp hd hmul
      (F.computableInPolyTime_add_comp hd hyA
        (F.computableInPolyTime_smul_comp hd hr (F.computableInPolyTime_encode_generator hd)))
  · exact F.computableInPolyTime_smul_comp hd hmul
      (F.computableInPolyTime_add_comp hd (F.computableInPolyTime_encode_generator hd)
        (F.computableInPolyTime_smul_comp hd hr hyA))

/-- Word-level random-oracle unsigncryption with canonical key validation and canonical scalar
guards (`c.r < F.order d`, `0 < c.s < F.order d`, and `c.r ≠ 0` for `SDSS2`). -/
def unsigncryptOracle (F : DecodablePrimeOrderGroupFamily) (v : Variant) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (yAWord : List Bool) (xB : ℕ) (c : SigncryptCiphertext) :
    FunctionOracleComp SigncryptOp (Option (List Bool)) :=
  if F.isElem (d, yAWord) && decide (c.r < F.order d) && decide (c.s < F.order d) &&
      (c.s != 0) && ((v == .sdss1) || (c.r != 0)) && (c.ct.length == msgLen n) then do
    let shared := recoverKeyWord F.toPrimeOrderGroupFamily v d yAWord xB c.r c.s
    let pad ← List.take (msgLen n) <$> ProbOracleComp.query (.kdf, shared)
    let m' := BitString.listXor (msgLen n) [c.ct, pad]
    let rWord ← List.take (encNat (F.order d)).length <$>
      ProbOracleComp.query (.hash, encSigncryptHashQuery ⟨shared, m'⟩)
    return if (ofBits rWord) % F.order d == c.r then some m' else none
  else
    return none

/-- Honest unsigncryption oracle `unsigncryptOracle` runs in uniform strict oracle PPT. -/
theorem isOraclePPTOn_unsigncryptOracle (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
    {yAWord : γ → List Bool} {xB : γ → ℕ} {c : γ → SigncryptCiphertext}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hyA : ComputableInPolyTime yAWord encIn encBits)
    (hxB : ComputableInPolyTime xB encIn encNat)
    (hc : ComputableInPolyTime c encIn encSigncryptCiphertext) :
    IsOraclePPTOn encIn (encOption encBits)
      (fun a => unsigncryptOracle F v msgLen (n a) (d a) (yAWord a) (xB a) (c a)) := by
  cases v <;> unfold unsigncryptOracle <;> realize_ppt

/-! ### 4. Deterministic oracle correspondence and algebraic core bridge -/

/-- Word-level random-oracle reply for fixed typed `KDF` and `H`. -/
def signcryptROAnswer (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (KDF : F.Carrier d → BitString m) (H : F.Carrier d × List Bool → ZMod (F.order d)) :
    SigncryptOp × List Bool → List Bool
  | (.kdf, w) =>
    match F.decode d w with
    | some K => List.ofFn (KDF K)
    | none => []
  | (.hash, w) =>
    match decodeHashQuery F d w with
    | some (K, msg) => encNat (H (K, msg)).val
    | none => []

/-- Running `signcryptOracleProb` against `signcryptROAnswer` on a canonical `yB` and `msgLen n`-bit
message produces the exact protocol ciphertext of
`Protocols.Signcryption.{signcrypt1,signcrypt2}`. -/
theorem run_signcryptOracleProb_eq (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (KDF : F.Carrier d → BitString (msgLen n)) (H : F.Carrier d × List Bool → ZMod (F.order d))
    (yB : F.Carrier d) (xA : ℕ) (msg : List Bool) (hmsg : msg.length = msgLen n) :
    (signcryptOracleProb F.toPrimeOrderGroupFamily v msgLen n d (F.encode d yB) xA msg).run
        (fun req => (pure (signcryptROAnswer F d KDF H req) : ProbComp (List Bool))) =
      (fun k : ℕ =>
        let c := match v with
          | .sdss1 => Protocols.Signcryption.signcrypt1
              (fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)) KDF yB
              (xA : ZMod (F.order d)) (k : ZMod (F.order d)) (BitString.ofList (msgLen n) msg)
          | .sdss2 => Protocols.Signcryption.signcrypt2
              (fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)) KDF yB
              (xA : ZMod (F.order d)) (k : ZMod (F.order d)) (BitString.ofList (msgLen n) msg)
        SigncryptCiphertext.mk (List.ofFn c.ct) c.r.val c.s.val) <$>
        F.toPrimeOrderGroupFamily.sampleExp n d := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [signcryptOracleProb, signcryptOracleWithNonce, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure,
    bind_pure_comp]
  refine congrArg (· <$> _) (funext fun k => ?_)
  have hdecHash : decodeHashQuery F d
      (encSigncryptHashQuery ⟨F.encode d ((k : ZMod (F.order d)) • yB), msg⟩) =
      some ((k : ZMod (F.order d)) • yB, msg) :=
    decodeHashQuery_eq_some_iff.mpr rfl
  have htakeR : List.take (encNat (F.order d)).length
      (encNat (H ((k : ZMod (F.order d)) • yB, msg)).val) =
      encNat (H ((k : ZMod (F.order d)) • yB, msg)).val :=
    List.take_of_length_le (length_encNat_mono (ZMod.val_lt _).le)
  simp only [F.smul_encode, signcryptROAnswer, F.decode_encode, hdecHash, htakeR,
    List.take_of_length_le (by simp : (List.ofFn (KDF _)).length ≤ msgLen n),
    signcryptWithCoinsDet, ofBits_encNat]
  have hmsgFn : List.ofFn (BitString.ofList (msgLen n) msg) = msg := BitString.ofFn_ofList hmsg
  have hct : BitString.listXor (msgLen n) [msg, List.ofFn (KDF ((k : ZMod (F.order d)) • yB))] =
      List.ofFn (BitString.ofList (msgLen n) msg + KDF ((k : ZMod (F.order d)) • yB)) := by
    rw [BitString.listXor_pair, BitString.ofList_ofFn]
  have hrlt : (H ((k : ZMod (F.order d)) • yB, msg)).val % F.order d =
      (H ((k : ZMod (F.order d)) • yB, msg)).val :=
    Nat.mod_eq_of_lt (ZMod.val_lt _)
  cases v
  · have hcast := signcryptScalar_cast_eq F.toPrimeOrderGroupFamily .sdss1 d k
      (H ((k : ZMod (F.order d)) • yB, msg)).val xA
    have hsEq : signcryptScalar F.toPrimeOrderGroupFamily .sdss1 d k
        (H ((k : ZMod (F.order d)) • yB, msg)).val xA =
        ((k : ZMod (F.order d)) *
          (H ((k : ZMod (F.order d)) • yB, msg) + (xA : ZMod (F.order d)))⁻¹).val := by
      have hv := congrArg ZMod.val hcast
      simpa only [ZMod.val_natCast_of_lt (signcryptScalar_lt _ _ _ _ _ _),
        ZMod.natCast_zmod_val] using hv
    simp only [Protocols.Signcryption.signcrypt1, hmsgFn, hct, hrlt, hsEq]
  · have hcast := signcryptScalar_cast_eq F.toPrimeOrderGroupFamily .sdss2 d k
      (H ((k : ZMod (F.order d)) • yB, msg)).val xA
    have hsEq : signcryptScalar F.toPrimeOrderGroupFamily .sdss2 d k
        (H ((k : ZMod (F.order d)) • yB, msg)).val xA =
        ((k : ZMod (F.order d)) *
          (1 + (xA : ZMod (F.order d)) * H ((k : ZMod (F.order d)) • yB, msg))⁻¹).val := by
      have hv := congrArg ZMod.val hcast
      simpa only [ZMod.val_natCast_of_lt (signcryptScalar_lt _ _ _ _ _ _),
        ZMod.natCast_zmod_val] using hv
    simp only [Protocols.Signcryption.signcrypt2, hmsgFn, hct, hrlt, hsEq]

/-- Unsigncryption unconditionally rejects ciphertexts with a non-canonical sender key
(`F.isElem (d, yAWord) = false`), `c.s = 0`, `c.r = 0` in `SDSS2`, mismatched ciphertext length
`c.ct.length ≠ msgLen n`, or non-canonical scalars (`F.order d ≤ c.r` or `F.order d ≤ c.s`). -/
theorem run_unsigncryptOracle_reject (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (oracle : SigncryptOp × List Bool → ProbComp (List Bool))
    (yAWord : List Bool) (xB : ℕ) (c : SigncryptCiphertext)
    (hrej : F.isElem (d, yAWord) = false ∨ c.s = 0 ∨
      (v = .sdss2 ∧ c.r = 0) ∨ c.ct.length ≠ msgLen n ∨
      F.order d ≤ c.r ∨ F.order d ≤ c.s) :
    (unsigncryptOracle F v msgLen n d yAWord xB c).run oracle = (pure none : ProbComp _) := by
  have hcond : (F.isElem (d, yAWord) && decide (c.r < F.order d) && decide (c.s < F.order d) &&
      (c.s != 0) && ((v == .sdss1) || (c.r != 0)) && (c.ct.length == msgLen n)) = false := by
    rcases hrej with hyA | hs | ⟨hv, hr⟩ | hlen | hrge | hsge
    · simp [hyA]
    · simp [hs]
    · subst hv; simp [hr]
    · simp [hlen]
    · simp [Nat.not_lt.mpr hrge]
    · simp [Nat.not_lt.mpr hsge]
  dsimp only [unsigncryptOracle]
  rw [ite_eq_right (by simpa [Bool.false_eq_true] using hcond)]
  rfl

/-- Running `unsigncryptOracle` against `signcryptROAnswer` on an encoded `yA` and a ciphertext
of length `msgLen n` with canonical scalars `c.r < F.order d` and `c.s < F.order d` agrees with
`Protocols.Signcryption.{unsigncrypt1,unsigncrypt2}`. -/
theorem run_unsigncryptOracle_eq (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (KDF : F.Carrier d → BitString (msgLen n)) (H : F.Carrier d × List Bool → ZMod (F.order d))
    (yA : F.Carrier d) (xB : ℕ) (c : SigncryptCiphertext) (hcl : c.ct.length = msgLen n)
    (hrlt : c.r < F.order d) (hslt : c.s < F.order d) :
    (unsigncryptOracle F v msgLen n d (F.encode d yA) xB c).run
        (fun req => (pure (signcryptROAnswer F d KDF H req) : ProbComp (List Bool))) =
      pure ((match v with
        | .sdss1 => Protocols.Signcryption.unsigncrypt1
            (fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)) KDF (F.generator d) yA
            (xB : ZMod (F.order d))
            ⟨BitString.ofList (msgLen n) c.ct, (c.r : ZMod (F.order d)), (c.s : ZMod (F.order d))⟩
        | .sdss2 => Protocols.Signcryption.unsigncrypt2
            (fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)) KDF (F.generator d) yA
            (xB : ZMod (F.order d))
            ⟨BitString.ofList (msgLen n) c.ct, (c.r : ZMod (F.order d)), (c.s : ZMod (F.order d))⟩
        ).map List.ofFn) := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  by_cases hs0 : c.s = 0
  · rw [run_unsigncryptOracle_reject F v msgLen n d _ _ xB c (Or.inr (Or.inl hs0))]
    cases v <;> simp [Protocols.Signcryption.unsigncrypt1_of_s_eq_zero,
      Protocols.Signcryption.unsigncrypt2_of_s_eq_zero, hs0]
  by_cases hr20 : v = .sdss2 ∧ c.r = 0
  · rw [run_unsigncryptOracle_reject F v msgLen n d _ _ xB c (Or.inr (Or.inr (Or.inl hr20)))]
    rcases hr20 with ⟨rfl, hr0⟩
    simp [Protocols.Signcryption.unsigncrypt2_of_r_eq_zero, hr0]
  have hr0 : v = .sdss1 ∨ c.r ≠ 0 := by cases v <;> simp_all
  have hguard : (F.isElem (d, F.encode d yA) && decide (c.r < F.order d) &&
      decide (c.s < F.order d) && (c.s != 0) && ((v == .sdss1) || (c.r != 0)) &&
      (c.ct.length == msgLen n)) = true := by
    cases v <;> simp_all [F.isElem_encode]
  have hsNe : (c.s : ZMod (F.order d)) ≠ 0 := fun h =>
    hs0 (by simpa [ZMod.val_natCast_of_lt hslt] using congrArg ZMod.val h)
  have hrNe : v = .sdss1 ∨ (c.r : ZMod (F.order d)) ≠ 0 := hr0.imp id fun h hz =>
    h (by simpa [ZMod.val_natCast_of_lt hrlt] using congrArg ZMod.val hz)
  let K' : F.Carrier d := match v with
    | .sdss1 => Protocols.Signcryption.recoverKey1 (F.generator d) yA (xB : ZMod (F.order d))
        (c.r : ZMod (F.order d)) (c.s : ZMod (F.order d))
    | .sdss2 => Protocols.Signcryption.recoverKey2 (F.generator d) yA (xB : ZMod (F.order d))
        (c.r : ZMod (F.order d)) (c.s : ZMod (F.order d))
  have hK' : recoverKeyWord F.toPrimeOrderGroupFamily v d (F.encode d yA) xB c.r c.s =
      F.encode d K' := by
    cases v <;> simp [recoverKeyWord, K', Protocols.Signcryption.recoverKey1,
      Protocols.Signcryption.recoverKey2, F.smul_encode, F.add_encode]
  let m' := BitString.ofList (msgLen n) c.ct - KDF K'
  have hm' : BitString.listXor (msgLen n) [c.ct, List.ofFn (KDF K')] = List.ofFn m' := by
    rw [← BitString.ofFn_ofList (BitString.length_listXor (msgLen n) _)]
    exact congrArg List.ofFn (by
      rw [BitString.ofList_listXor_pair, BitString.ofList_ofFn, ← BitString.sub_eq_add])
  dsimp only [unsigncryptOracle]
  rw [ite_eq_left hguard]
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_map, ProbOracleComp.run_query, hK',
    signcryptROAnswer, F.decode_encode,
    List.take_of_length_le (by simp : (List.ofFn (KDF K')).length ≤ msgLen n),
    bind_pure_comp, map_pure, hm', decodeHashQuery_eq_some_iff.mpr rfl,
    List.take_of_length_le (length_encNat_mono (ZMod.val_lt _).le), ofBits_encNat]
  have hmodEq : ((H (K', List.ofFn m')).val % F.order d == c.r) =
      decide (H (K', List.ofFn m') = (c.r : ZMod (F.order d))) := by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _), Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => by rw [← ZMod.natCast_zmod_val (H (K', List.ofFn m')), h],
      fun h => by rw [h, ZMod.val_natCast_of_lt hrlt]⟩
  cases v
  · simp only [Protocols.Signcryption.unsigncrypt1, K'] at hmodEq ⊢
    by_cases heq : H (K', List.ofFn m') = (c.r : ZMod (F.order d)) <;>
      simp [K', hsNe, heq, hmodEq, m', Nat.mod_eq_of_lt hrlt]
  · rcases hrNe with h | hrNe
    · cases h
    · simp only [Protocols.Signcryption.unsigncrypt2, K'] at hmodEq ⊢
      by_cases heq : H (K', List.ofFn m') = (c.r : ZMod (F.order d)) <;>
        simp [K', hsNe, hrNe, heq, hmodEq, m', Nat.mod_eq_of_lt hrlt]

/-- Support-level unsigncryption completeness: an honestly signcrypted `msgLen n`-bit message with
nonzero ephemeral scalar `k`, nonzero signature denominator, and (for `SDSS2`) nonzero hash `r`
unsigncrypts back to `some msg`. -/
theorem run_unsigncryptOracle_signcryptOracleProb (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (KDF : F.Carrier d → BitString (msgLen n)) (H : F.Carrier d × List Bool → ZMod (F.order d))
    (xA xB : ℕ) (msg : List Bool) (hmsg : msg.length = msgLen n)
    {c : SigncryptCiphertext}
    (hc : c ∈ (ProbComp.eval ((signcryptOracleProb F.toPrimeOrderGroupFamily v msgLen n d
      (F.encode d ((xB : ZMod (F.order d)) • F.generator d)) xA msg).run
      (fun req => (pure (signcryptROAnswer F d KDF H req) : ProbComp (List Bool))))).support)
    (hs0 : c.s ≠ 0) (hr0 : v = .sdss1 ∨ c.r ≠ 0) :
    (unsigncryptOracle F v msgLen n d (F.encode d ((xA : ZMod (F.order d)) • F.generator d))
      xB c).run (fun req => (pure (signcryptROAnswer F d KDF H req) : ProbComp (List Bool))) =
      pure (some msg) := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [run_signcryptOracleProb_eq F v msgLen n d KDF H _ xA msg hmsg, ProbComp.eval_map,
    PMF.mem_support_map_iff] at hc
  obtain ⟨k, _, rfl⟩ := hc
  have hmsgFn : List.ofFn (BitString.ofList (msgLen n) msg) = msg := BitString.ofFn_ofList hmsg
  have hprotEq : ∀ prot : Protocols.Signcryption.Ciphertext (BitString (msgLen n)) (F.order d),
      (⟨BitString.ofList (msgLen n) (List.ofFn prot.ct),
        ((prot.r.val : ℕ) : ZMod (F.order d)),
        ((prot.s.val : ℕ) : ZMod (F.order d))⟩ :
        Protocols.Signcryption.Ciphertext (BitString (msgLen n)) (F.order d)) = prot := by
    intro prot
    ext <;> simp [BitString.ofList_ofFn]
  set f := fun K (u : BitString (msgLen n)) => H (K, List.ofFn u)
  let protOf : Variant → Protocols.Signcryption.Ciphertext (BitString (msgLen n)) (F.order d)
    | .sdss1 => Protocols.Signcryption.signcrypt1 f KDF
        ((xB : ZMod (F.order d)) • F.generator d) (xA : ZMod (F.order d)) (k : ZMod (F.order d))
        (BitString.ofList (msgLen n) msg)
    | .sdss2 => Protocols.Signcryption.signcrypt2 f KDF
        ((xB : ZMod (F.order d)) • F.generator d) (xA : ZMod (F.order d)) (k : ZMod (F.order d))
        (BitString.ofList (msgLen n) msg)
  have hcl : (List.ofFn (protOf v).ct).length = msgLen n := List.length_ofFn
  have hrlt : (protOf v).r.val < F.order d := ZMod.val_lt _
  have hslt : (protOf v).s.val < F.order d := ZMod.val_lt _
  cases v
  · rw [run_unsigncryptOracle_eq F .sdss1 msgLen n d KDF H _ xB _ hcl hrlt hslt]
    have hsNe : (protOf .sdss1).s ≠ 0 := fun h => hs0 (by simp [protOf, h])
    have hkNe : (k : ZMod (F.order d)) ≠ 0 := fun hk => hsNe (by
      simp [protOf, Protocols.Signcryption.signcrypt1, hk])
    have hden : H ((k : ZMod (F.order d)) • ((xB : ZMod (F.order d)) • F.generator d), msg) +
        (xA : ZMod (F.order d)) ≠ 0 := fun hden => hsNe (by
      simp [protOf, Protocols.Signcryption.signcrypt1, f, hmsgFn, hden])
    have hcomp := Protocols.Signcryption.unsigncrypt1_signcrypt1
      f KDF (F.generator d) (xA : ZMod (F.order d)) (xB : ZMod (F.order d))
      (k : ZMod (F.order d)) (BitString.ofList (msgLen n) msg) hkNe
      (by simpa [f, hmsgFn] using hden)
    rw [hprotEq (protOf .sdss1), hcomp]
    simp [hmsgFn]
  · rw [run_unsigncryptOracle_eq F .sdss2 msgLen n d KDF H _ xB _ hcl hrlt hslt]
    have hsNe : (protOf .sdss2).s ≠ 0 := fun h => hs0 (by simp [protOf, h])
    have hrNe : (protOf .sdss2).r ≠ 0 := by
      rcases hr0 with h | hr0
      · cases h
      · exact fun h => hr0 (by simp [protOf, h])
    have hkNe : (k : ZMod (F.order d)) ≠ 0 := fun hk => hsNe (by
      simp [protOf, Protocols.Signcryption.signcrypt2, hk])
    have hden : 1 + (xA : ZMod (F.order d)) *
        H ((k : ZMod (F.order d)) • ((xB : ZMod (F.order d)) • F.generator d), msg) ≠ 0 :=
      fun hden => hsNe (by simp [protOf, Protocols.Signcryption.signcrypt2, f, hmsgFn, hden])
    have hcomp := Protocols.Signcryption.unsigncrypt2_signcrypt2
      f KDF (F.generator d) (xA : ZMod (F.order d)) (xB : ZMod (F.order d))
      (k : ZMod (F.order d)) (BitString.ofList (msgLen n) msg) hkNe
      (by simpa [protOf, Protocols.Signcryption.signcrypt2, f, hmsgFn] using hrNe)
      (by simpa [f, hmsgFn] using hden)
    rw [hprotEq (protOf .sdss2), hcomp]
    simp [hmsgFn]

end Cslib.Crypto.Signcryption
