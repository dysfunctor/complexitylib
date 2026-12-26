/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Concrete
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Efficiency
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontierTests.Crypto.Pairing
import Mathlib.Tactic.NormNum.Prime

/-!
# Non-vacuity and soundness witnesses for the Boneh-Boyen `BB₁` scheme

Concrete instances of the hypotheses, definitions, efficiency certificates, and boundary behaviors
of the `BB₁` development, over the symmetric pairings `ZMod 11 × ZMod 11 → ZMod 11` (`P11`),
`ZMod 2 × ZMod 2 → ZMod 2` (`P2`), and the cofactor-2 pairing on `ZMod 7` (`PCof2`), each equipped
with the strict polynomial-time descriptor decoder `PartialDecoder.unit`.

Witnesses cover:
* exact typed and word-level encryption/decryption;
* positive PPT instantiation of all scheme algorithms (`bb1Valid`, `setup`, `keyGen`, `encrypt`,
  `decrypt`) and `0`-query selective break without an external MPK decoder;
* negative malformed-framing and bad-descriptor rejection across `bb1Valid`, `keyGen`, `encrypt`,
  and `decrypt`;
* positive zero-error correctness at the punctured identity `ofBits w * a + δ ≡ 0 (mod q)` and at
  prime order `q = 2`;
* negative rejection of non-canonical identity words, cofactor-2 torsion/shifted words, and
  non-`G_T` words.

## References

* [D. Boneh, X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004][BonehBoyen2004].
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BonehBoyenIBE

open Cslib.Crypto.BonehBoyenIBE
open CslibFrontierTests.Crypto.Pairing

open Cslib Cslib.Crypto Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### Prime-order and cofactor-2 pairing fixtures with `PartialDecoder.unit` -/

private abbrev zmodPrimeGroup (q : ℕ) (hq : q.Prime) : PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnit
  order _ := q
  prime_order _ := hq
  Carrier _ := ZMod q
  addCommGroup _ := inferInstance
  module _ := inferInstance
  generator _ := 1
  card_carrier _ := Nat.card_zmod q
  generator_ne_zero _ := by
    have : Fact q.Prime := ⟨hq⟩
    exact one_ne_zero
  encode _ x := encNat x.val
  encode_injective _ x y h := by
    have : NeZero q := ⟨hq.ne_zero⟩
    exact ZMod.val_injective _ (encNat.injective h)
  add p := encNat ((ofBits p.2.1 + ofBits p.2.2) % q)
  add_encode _ x y := by
    have : NeZero q := ⟨hq.ne_zero⟩
    simp only [ofBits_encNat, ZMod.val_add]
  smul p := encNat (p.2.1 * ofBits p.2.2 % q)
  smul_encode _ a x := by
    have : NeZero q := ⟨hq.ne_zero⟩
    simp only [ofBits_encNat, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order := ComputableInPolyTime.const q
  computableInPolyTime_generator := ComputableInPolyTime.const _
  computableInPolyTime_add := by
    have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encUnit)
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_add'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (ComputableInPolyTime.const q)).encoding_comp
  computableInPolyTime_smul := by
    have hp := ComputableInPolyTime.id' (encIn := encProd encUnit (encProd encNat encBits))
    exact (ComputableInPolyTime.binary_mod'
      (ComputableInPolyTime.binary_mul' hp.snd'.fst'
        (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
      (ComputableInPolyTime.const q)).encoding_comp

private def decodeMod (q : ℕ) (_ : Unit) (w : List Bool) : Option (ZMod q) :=
  if isCanonicalIdWord q w then some (ofBits w : ZMod q) else none

private theorem decodeMod_encode (q : ℕ) [NeZero q] (x : ZMod q) :
    decodeMod q () (encNat x.val) = some x := by
  have h : isCanonicalIdWord q (encNat x.val) = true := isCanonicalIdWord_encNat_val x
  simp only [decodeMod, h, ↓reduceIte, ofBits_encNat, ZMod.natCast_zmod_val]

private theorem encodeMod_eq_of_decode_eq_some {q : ℕ} [NeZero q] {d : Unit} {w : List Bool}
    {x : ZMod q} (h : decodeMod q d w = some x) : w = encNat x.val := by
  dsimp only [decodeMod] at h
  split_ifs at h with hc
  · obtain ⟨he, hlt⟩ := isCanonicalIdWord_iff.1 hc
    obtain rfl := Option.some.inj h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, he]

private theorem computableInPolyTime_isElemMod (q : ℕ) :
    ComputableInPolyTime (fun p : Unit × List Bool => (decodeMod q p.1 p.2).isSome)
      (encProd encUnit encBits) encBool := by
  have hp := ComputableInPolyTime.id' (encIn := encProd encUnit encBits)
  refine (computableInPolyTime_isCanonicalIdWord.comp
    ((ComputableInPolyTime.const q).prod hp.snd')).of_enc_eq fun ⟨_, w⟩ => ?_
  dsimp only [decodeMod, Function.comp_def]
  cases isCanonicalIdWord q w <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Option.isSome_none, Option.isSome_some]

private abbrev zmodPrimePairing (q : ℕ) (hq : q.Prime) : BiDecodablePairingGroupFamily :=
  letI : NeZero q := ⟨hq.ne_zero⟩
  let G := zmodPrimeGroup q hq
  let P0 : PairingGroupFamily :=
    { G₀ := G
      G₁ := G.self
      GT := G.self
      pair _ := LinearMap.mul (ZMod q) (ZMod q)
      pair_generator _ := by simp [G, zmodPrimeGroup]
      pairEncoded p := encNat (ofBits p.2.1 * ofBits p.2.2 % q)
      pairEncoded_encode _ u v := by simp [G, zmodPrimeGroup, ZMod.val_mul]
      computableInPolyTime_pairEncoded := by
        have hp := ComputableInPolyTime.id' (encIn := encDescBitsPair encUnit)
        exact (ComputableInPolyTime.binary_mod'
          (ComputableInPolyTime.binary_mul'
            (Decoder.nat.computableInPolyTime.comp hp.snd'.fst')
            (Decoder.nat.computableInPolyTime.comp hp.snd'.snd'))
          (ComputableInPolyTime.const q)).encoding_comp }
  let Pdec : DecodablePairingGroupFamily :=
    { toPairingGroupFamily := P0
      decode₀ := decodeMod q
      decode₀_encode := fun _ => decodeMod_encode q
      encode_eq_of_decode₀_eq_some := encodeMod_eq_of_decode_eq_some
      computableInPolyTime_isElem₀ := computableInPolyTime_isElemMod q }
  BiDecodablePairingGroupFamily.ofDecodable Pdec (decodeMod q) (fun _ => decodeMod_encode q)
    encodeMod_eq_of_decode_eq_some (computableInPolyTime_isElemMod q)

/-- Symmetric pairing `(u, v) ↦ u * v` on `ZMod 11` with `encDesc = encUnit`. -/
private abbrev P11 : BiDecodablePairingGroupFamily := zmodPrimePairing 11 (by norm_num)

/-- Symmetric pairing `(u, v) ↦ u * v` on `ZMod 2` with `encDesc = encUnit`. -/
private abbrev P2 : BiDecodablePairingGroupFamily := zmodPrimePairing 2 Nat.prime_two

private abbrev dCof7 : Cofactor2OddPrime := ⟨7, by norm_num, by norm_num⟩

private abbrev cof2G0 (d : Cofactor2OddPrime) : DecodablePrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnit
  order _ := cofactor2Subgroup.order d
  prime_order _ := cofactor2Subgroup.prime_order d
  Carrier _ := cofactor2Subgroup.Carrier d
  addCommGroup _ := cofactor2Subgroup.addCommGroup d
  module _ := cofactor2Subgroup.module d
  generator _ := cofactor2Subgroup.generator d
  card_carrier _ := cofactor2Subgroup.card_carrier d
  generator_ne_zero _ := cofactor2Subgroup.generator_ne_zero d
  encode _ := cofactor2Subgroup.encode d
  encode_injective _ := cofactor2Subgroup.encode_injective d
  add p := cofactor2Subgroup.add (d, p.2)
  add_encode _ := cofactor2Subgroup.add_encode d
  smul p := cofactor2Subgroup.smul (d, p.2)
  smul_encode _ := cofactor2Subgroup.smul_encode d
  computableInPolyTime_order := ComputableInPolyTime.const _
  computableInPolyTime_generator := ComputableInPolyTime.const _
  computableInPolyTime_add :=
    cofactor2Subgroup.computableInPolyTime_add.comp
      ((ComputableInPolyTime.const d).prod (by fun_prop))
  computableInPolyTime_smul :=
    cofactor2Subgroup.computableInPolyTime_smul.comp
      ((ComputableInPolyTime.const d).prod (by fun_prop))
  decode _ := cofactor2Subgroup.decode d
  decode_encode _ := cofactor2Subgroup.decode_encode d
  encode_eq_of_decode_eq_some := cofactor2Subgroup.encode_eq_of_decode_eq_some
  computableInPolyTime_isElem :=
    cofactor2Subgroup.computableInPolyTime_isElem.comp
      ((ComputableInPolyTime.const d).prod (by fun_prop))

private abbrev cof2GT (d : Cofactor2OddPrime) : (cof2G0 d).toPrimeOrderGroupFamily.Companion where
  Carrier _ := cofactor2GT.Carrier d
  addCommGroup _ := cofactor2GT.addCommGroup d
  module _ := cofactor2GT.module d
  generator _ := cofactor2GT.generator d
  card_carrier _ := cofactor2GT.card_carrier d
  generator_ne_zero _ := cofactor2GT.generator_ne_zero d
  encode _ := cofactor2GT.encode d
  encode_injective _ := cofactor2GT.encode_injective d
  add p := cofactor2GT.add (d, p.2)
  add_encode _ := cofactor2GT.add_encode d
  smul p := cofactor2GT.smul (d, p.2)
  smul_encode _ := cofactor2GT.smul_encode d
  computableInPolyTime_generator := ComputableInPolyTime.const _
  computableInPolyTime_add :=
    cofactor2GT.computableInPolyTime_add.comp
      ((ComputableInPolyTime.const d).prod (by fun_prop))
  computableInPolyTime_smul :=
    cofactor2GT.computableInPolyTime_smul.comp
      ((ComputableInPolyTime.const d).prod (by fun_prop))

/-- Cofactor-2 bi-decodable pairing on `ZMod 7` with `encDesc = encUnit`. -/
private abbrev PCof2 : BiDecodablePairingGroupFamily :=
  let Pdec := DecodablePairingGroupFamily.ofDecodable (cof2G0 dCof7)
    (cof2G0 dCof7).toPrimeOrderGroupFamily.self (cof2GT dCof7)
    (fun _ => cofactor2PairingFamily.pair dCof7)
    (fun _ => cofactor2PairingFamily.pair_generator dCof7)
    (fun p => cofactor2PairingFamily.pairEncoded (dCof7, p.2))
    (fun _ => cofactor2PairingFamily.pairEncoded_encode dCof7)
    (cofactor2PairingFamily.computableInPolyTime_pairEncoded.comp
      ((ComputableInPolyTime.const dCof7).prod (by fun_prop)))
  BiDecodablePairingGroupFamily.ofDecodable Pdec
    (fun _ => cofactor2PairingFamily.decode₁ dCof7)
    (fun _ => cofactor2PairingFamily.decode₁_encode dCof7)
    cofactor2PairingFamily.encode₁_eq_of_decode₁_eq_some
    (cofactor2PairingFamily.computableInPolyTime_isElem₁.comp
      ((ComputableInPolyTime.const dCof7).prod (by fun_prop)))

private def isElemQ (q : ℕ) (p : Unit × List Bool) : Bool := isCanonicalIdWord q p.2

private theorem isElemQ_complete (q : ℕ) (hq : q.Prime) (d : Unit) (x : ZMod q) :
    isElemQ q (d, encNat x.val) = true := by
  have : NeZero q := ⟨hq.ne_zero⟩
  exact isCanonicalIdWord_encNat_val (q := q) x

private theorem isElemQ_polyTime (q : ℕ) :
    ComputableInPolyTime (isElemQ q) (encProd encUnit encBits) encBool :=
  computableInPolyTime_isCanonicalIdWord.comp
    ((ComputableInPolyTime.const q).prod ComputableInPolyTime.id'.snd')

private noncomputable def genUnit (_ : ℕ) : ProbComp Unit := pure ()

private theorem genUnit_isPPT : IsPPTOn encUnary encUnit genUnit :=
  (ComputableInPolyTime.const ()).isPPTOn

/-! ### Typed and word-level concrete checks on `P11` -/

/-- A concrete decryption, under the master secret key `(2, 5, 9)`, of the encryption of `7` to the
identity `3`, with key randomness `4` and encryption randomness `6`. -/
example :
    bb1Decrypt P11.toPairingGroupFamily
      (bb1SecretKey P11.toPairingGroupFamily (⟨2, 5, 9⟩ : BB1MSK P11.toPairingGroupFamily ()) 3 4)
      (bb1Ciphertext P11.toPairingGroupFamily
        (bb1MPKOf P11.toPairingGroupFamily (⟨2, 5, 9⟩ : BB1MSK P11.toPairingGroupFamily ()))
        3 6 7) = 7 := by
  decide

/-- The words of the master public key `(2 • g₁, 9 • g₁, 10 • g_T)` of `(α, β, δ) = (2, 5, 9)` and
of the key `(4 • g₀, 4 • g₀)` for the identity `3` with randomness `4`. -/
example :
    bb1MPKWord P11.toPairingGroupFamily () 2 5 9 =
        encBB1MPK P11.toPairingGroupFamily ((), encNat 2, encNat 9, encNat 10) ∧
      bb1SKWord P11.toPairingGroupFamily () 2 5 9 3 4 =
        encBB1SK P11.toPairingGroupFamily ((), encNat 4, encNat 4) := by
  decide

/-- Encrypting `7` to the identity `3` with randomness `6` under that public key gives
`some (6, 2, 1)`, and the key decrypts it to `some 7`, all with the encoded group operations. -/
example :
    bb1EncryptWord P11 (isElemQ 11) () (encNat 2) (encNat 9) (encNat 10) (encNat 3) (encNat 7) 6 =
        some (encBB1CT (encNat 6, encNat 2, encNat 1)) ∧
      bb1DecryptWord P11 (isElemQ 11) () (encNat 4) (encNat 4) (encNat 6) (encNat 2) (encNat 1) =
        some (encNat 7) := by
  decide

/-- Canonical identity word acceptance and rejection. -/
example :
    isCanonicalIdWord 11 (encNat 3) = true ∧
      isCanonicalIdWord 11 [true, false] = false ∧
      isCanonicalIdWord 11 (encNat 12) = false := by
  decide

/-- Admissible challenges and distinct-identity rejection under computable `bb1Valid`. -/
example (n a b δ : ℕ) :
    bb1Valid P11.toPairingGroupFamily PartialDecoder.unit (isElemQ 11) n
        (bb1MPKWord P11.toPairingGroupFamily () a b δ) (encNat 3, encNat 1) (encNat 3, encNat 2) =
        true ∧
      bb1Valid P11.toPairingGroupFamily PartialDecoder.unit (isElemQ 11) n
        (bb1MPKWord P11.toPairingGroupFamily () a b δ) (encNat 3, encNat 1) (encNat 4, encNat 1) =
        false := by
  simp only [bb1Valid, bb1MPKWord, PartialDecoder.decode_enc]
  decide

/-- The simulated key for `id = 4` with randomness `3`, on `u₀ = 2 • g₀`, `v₀ = 5 • g₀`, blinding
exponent `7` and target `3`, is the real key for `4` under `(2, 5, 7 - 3 * 2)` with randomness
`3 - 5 * (4 - 3)⁻¹ = 9`. -/
example :
    bb1SimKeyWord P11.toPairingGroupFamily ⟨0, (), encNat 2, encNat 5, 7, encNat 3⟩ (encNat 4) 3 =
      bb1SKWord P11.toPairingGroupFamily () 2 5 1 4 9 := by
  decide

/-! ### Positive PPT instantiation witness and `0`-query selective break -/

/-- **Positive PPT instantiation witness**: all five word-level scheme algorithms (`bb1Valid`,
`setup`, `keyGen`, `encrypt`, `decrypt`) are certified polynomial-time / uniform strict PPT on
`P11` with `PartialDecoder.unit`, and admissible distinct-message challenges exist for every
supported key pair. -/
example :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) =>
        bb1Valid P11.toPairingGroupFamily PartialDecoder.unit (isElemQ 11)
          p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encBits
        (encProd (encProd encBits encBits) (encProd encBits encBits)))) encBool ∧
    IsPPTOn encUnary (encProd encBits encBits)
      (fun n => (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).setup) ∧
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun p : ℕ × List Bool × List Bool =>
        (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit p.1).keyGen p.2.1 p.2.2) ∧
    IsPPTOn (encProd encUnary (encProd encBits (encProd encBits encBits))) encBits
      (fun p : ℕ × List Bool × List Bool × List Bool =>
        (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit p.1).encrypt
          p.2.1 p.2.2.1 p.2.2.2) ∧
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit p.1).decrypt p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) (encSilentOption encBits) ∧
    (∀ n, ∀ keys ∈ (ProbComp.eval
        ((bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).setup)).support,
      ∃ t m₀ m₁, m₀ ≠ m₁ ∧
        bb1Valid P11.toPairingGroupFamily PartialDecoder.unit (isElemQ 11) n
          keys.1 (t, m₀) (t, m₁) = true) := by
  refine ⟨computableInPolyTime_bb1Valid P11.toPairingGroupFamily PartialDecoder.unit
      (isElemQ_polyTime 11),
    isPPTOn_bb1WordIBE_setup P11 PartialDecoder.unit (isElemQ 11) genUnit_isPPT,
    isPPTOn_bb1WordIBE_keyGen P11 PartialDecoder.unit (isElemQ 11) genUnit,
    isPPTOn_bb1WordIBE_encrypt P11 PartialDecoder.unit (isElemQ_polyTime 11) genUnit,
    computableInPolyTime_bb1WordIBE_decrypt P11 PartialDecoder.unit (isElemQ_polyTime 11) genUnit,
    fun n keys hkeys => ⟨encNat 3, encNat 1, encNat 2, by decide, ?_⟩⟩
  obtain ⟨⟨⟩, a, b, δ, -, -, -, rfl, -⟩ :=
    bb1WordIBE_correct P11 PartialDecoder.unit (isElemQ 11) (isElemQ_complete 11 (by norm_num))
      genUnit n keys hkeys
  simp only [bb1Valid, bb1MPKWord, PartialDecoder.decode_enc]
  decide

/-- Concrete `< 1` dyadic sampling-slack check at `q₁ = q₂ = 1, n = 5`. -/
example : bb1ConcreteSlack 1 1 5 < 1 :=
  bb1ConcreteSlack_lt_one (by norm_num)

private theorem decodeG1Exp11_polyTime :
    ComputableInPolyTime (fun p : Unit × List Bool => ofBits p.2)
      (encProd P11.G₀.encDesc encBits) encNat := by
  have hp := ComputableInPolyTime.id' (encIn := encProd P11.G₀.encDesc encBits)
  exact (Decoder.nat.computableInPolyTime.comp hp.snd').of_enc_eq fun _ => by simp [Decoder.nat]

private noncomputable def bb1Break11 : Encryption.SelectiveIBEAdversaryOf (List Bool) :=
  bb1ZeroQueryDLogAdversary P11.toPairingGroupFamily PartialDecoder.unit
    (fun _ => encNat 0) (fun _ => encNat 1) (fun p => ofBits p.2)

private theorem bb1Break11_isPPT : bb1Break11.IsPPT encBits :=
  isPPT_bb1ZeroQueryDLogAdversary P11.toPairingGroupFamily PartialDecoder.unit
    (ComputableInPolyTime.const (encNat 0)) (ComputableInPolyTime.const (encNat 1))
    decodeG1Exp11_polyTime

/-- `0`-query uniform strict-PPT selective break over `P11` using `PartialDecoder.unit` directly
(no external `decodeMPK`): verifies `0`-query boundedness, exact advantage `1`, concrete
`IndistinguishableWithin` refutation at `ε = 9 / 16 < 1`, asymptotic `IBESelectiveOn` refutation,
and `exists_withinDBDHControl_bb1SelectiveToDBDH`. -/
example (n : ℕ) (st mpk ct : List Bool) :
    bb1Break11.IsPPT encBits ∧
      (bb1Break11.choose n st mpk).IsQueryBounded 0 ∧
      (bb1Break11.guess n st ct).IsQueryBounded 0 ∧
      Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn
          (bb1Valid P11.toPairingGroupFamily PartialDecoder.unit (isElemQ 11))
          (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit)
          bb1Break11.toAdaptive.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn
          (bb1Valid P11.toPairingGroupFamily PartialDecoder.unit (isElemQ 11))
          (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit)
          bb1Break11.toAdaptive.toPrivate true n)) = 1 ∧
      ¬ Game.IndistinguishableWithin
        (fun (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) k =>
          ProbComp.eval (Encryption.privateIBEGameOn
            (bb1Valid P11.toPairingGroupFamily PartialDecoder.unit (isElemQ 11))
            (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit)
            A.toAdaptive.toPrivate false k))
        (fun (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) k =>
          ProbComp.eval (Encryption.privateIBEGameOn
            (bb1Valid P11.toPairingGroupFamily PartialDecoder.unit (isElemQ 11))
            (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit)
            A.toAdaptive.toPrivate true k))
        (fun _ (_ : Unit) (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) =>
          A.IsPPT encBits)
        (fun _ (_ : Unit) => (9 / 16 : ℝ≥0)) ∧
      ¬ Encryption.IBESelectiveOn
        (bb1Valid P11.toPairingGroupFamily PartialDecoder.unit (isElemQ 11)) encBits
        (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit) ∧
      (∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
        ∀ k bit, PairingGroupFamily.WithinDBDHControl P11.toPairingGroupFamily k B
          (bb1SelectiveToDBDH P11.toPairingGroupFamily (isElemQ 11) bb1Break11 bit)) := by
  have hQ := isQueryBounded_bb1ZeroQueryDLogAdversary P11.toPairingGroupFamily PartialDecoder.unit
    (fun _ => encNat 0) (fun _ => encNat 1) (fun p => ofBits p.2) n st mpk ct
  have hExp : ∀ k, ∀ d ∈ (ProbComp.eval (genUnit k)).support, ∀ s : ZMod (P11.G₀.order d),
      (ofBits (d, P11.G₁.encode d (s • P11.G₁.generator d)).2 : ZMod (P11.G₀.order d)) = s := by
    intro _ d _ s
    change (ofBits (encNat (s • (1 : ZMod 11)).val) : ZMod 11) = s
    simp
  have hmG : ∀ k, ∀ d ∈ (ProbComp.eval (genUnit k)).support,
      ∃ x₀ x₁ : P11.GT.Carrier d, x₀ ≠ x₁ ∧
        encNat 0 = P11.GT.encode d x₀ ∧ encNat 1 = P11.GT.encode d x₁ :=
    fun _ _ _ => ⟨(0 : ZMod 11), (1 : ZMod 11), (by decide : (0 : ZMod 11) ≠ 1), rfl, rfl⟩
  have hTcomp := isElemQ_complete 11 (by norm_num)
  refine ⟨bb1Break11_isPPT, hQ.1, hQ.2,
    advantage_bb1ZeroQueryDLogAdversary_eq_one P11 PartialDecoder.unit genUnit
      hTcomp n (hExp n) (hmG n),
    not_bb1WordIBE_indistinguishableWithin_of_zeroQueryDLog P11 PartialDecoder.unit genUnit
      hTcomp (r := ()) bb1Break11_isPPT (hExp n) (hmG n) (by norm_num),
    not_ibeSelectiveOn_bb1WordIBE_of_zeroQueryDLog P11 PartialDecoder.unit genUnit
      hTcomp (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)
      decodeG1Exp11_polyTime hExp hmG,
    exists_withinDBDHControl_bb1SelectiveToDBDH P11.toPairingGroupFamily (isElemQ_polyTime 11)
      bb1Break11_isPPT⟩

/-! ### Negative malformed-framing and bad-descriptor rejection witness -/

/-- **Negative malformed-framing and bad-descriptor rejection witness**: `bb1Valid`, `keyGen`,
`encrypt`, and `decrypt` all reject both non-canonical descriptor prefixes (outside `Set.range
encUnit`, matching the undecodable-descriptor boundary) and truncated empty words `[]`. -/
example (n : ℕ) :
    let badMPK := encProd encBits (encProd encBits (encProd encBits encBits))
      ([true], encNat 2, encNat 9, encNat 10)
    let badMSK := encProd encBits (encProd encNat (encProd encNat encNat)) ([true], 2, 5, 9)
    let badSK := encProd encBits (encProd encBits encBits) ([true], encNat 4, encNat 4)
    let goodSK := bb1SKWord P11.toPairingGroupFamily () 2 5 9 3 4
    let goodCT := encBB1CT (encNat 6, encNat 2, encNat 1)
    bb1Valid P11.toPairingGroupFamily PartialDecoder.unit (isElemQ 11) n badMPK
        (encNat 3, encNat 1) (encNat 3, encNat 2) = false ∧
      bb1Valid P11.toPairingGroupFamily PartialDecoder.unit (isElemQ 11) n []
        (encNat 3, encNat 1) (encNat 3, encNat 2) = false ∧
      (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).keyGen badMSK (encNat 3) =
        pure [] ∧
      (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).keyGen [] (encNat 3) =
        pure [] ∧
      (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).encrypt badMPK (encNat 3)
        (encNat 7) = pure [] ∧
      (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).encrypt [] (encNat 3)
        (encNat 7) = pure [] ∧
      (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).decrypt badSK goodCT = none ∧
      (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).decrypt goodSK [] = none ∧
      (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).decrypt goodSK [true] = none := by
  have hmpkBad : (decBB1MPK P11.toPairingGroupFamily PartialDecoder.unit).decode
      (encProd encBits (encProd encBits (encProd encBits encBits))
        ([true], encNat 2, encNat 9, encNat 10)) = none := by decide
  have hmpkNil : (decBB1MPK P11.toPairingGroupFamily PartialDecoder.unit).decode [] = none := by
    decide
  have hmskBad : (decBB1MSK P11.toPairingGroupFamily PartialDecoder.unit).decode
      (encProd encBits (encProd encNat (encProd encNat encNat)) ([true], 2, 5, 9)) = none := by
    decide
  have hmskNil : (decBB1MSK P11.toPairingGroupFamily PartialDecoder.unit).decode [] = none := by
    decide
  refine ⟨by simp only [bb1Valid, hmpkBad], by simp only [bb1Valid, hmpkNil],
    by simp only [bb1WordIBE, hmskBad], by simp only [bb1WordIBE, hmskNil],
    by simp only [bb1WordIBE, hmpkBad], by simp only [bb1WordIBE, hmpkNil],
    by simp only [bb1WordIBE]; decide,
    by simp only [bb1WordIBE]; decide,
    by simp only [bb1WordIBE]; decide⟩

/-! ### Positive correctness witnesses at punctured identity and `q = 2` -/

/-- **Positive witness at the punctured identity `ofBits w * a + δ ≡ 0 (mod q)`**: on `P11` with
`(a, b, δ) = (2, 5, 9)` and canonical identity `w = encNat 1` (so `(1 * 2 + 9) % 11 = 0`), the
identity is `bb1Valid`-admissible, concrete encryption/decryption succeeds even at `r = 0, s = 0`,
and every supported `(keyGen, encrypt)` pair decrypts back to `some (encNat 7)`. -/
example (n : ℕ) :
    let mpk := bb1MPKWord P11.toPairingGroupFamily () 2 5 9
    let msk := encBB1MSK P11.toPairingGroupFamily ((), 2, 5, 9)
    let w := encNat 1
    let m := encNat 7
    (ofBits w * 2 + 9) % 11 = 0 ∧
      isCanonicalIdWord 11 w = true ∧
      bb1Valid P11.toPairingGroupFamily PartialDecoder.unit (isElemQ 11) n mpk
        (w, m) (w, encNat 8) = true ∧
      (bb1EncryptWord P11 (isElemQ 11) () (encNat 2) (encNat 9) (encNat 10) w m 0).bind
        (bb1WordDecrypt P11 PartialDecoder.unit (isElemQ 11)
          (bb1SKWord P11.toPairingGroupFamily () 2 5 9 1 0)) = some m ∧
      ∀ sk ∈ (ProbComp.eval
          ((bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).keyGen msk w)).support,
        ∀ c ∈ (ProbComp.eval
            ((bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).encrypt mpk w m)).support,
          (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).decrypt sk c = some m := by
  refine ⟨by decide, by decide, by simp only [bb1Valid]; decide, by decide, ?_⟩
  have hsetup : (bb1MPKWord P11.toPairingGroupFamily () 2 5 9,
      encBB1MSK P11.toPairingGroupFamily ((), 2, 5, 9)) ∈
      (ProbComp.eval
        ((bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).setup)).support := by
    simp only [bb1WordIBE, genUnit, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨2, P11.G₀.mem_support_sampleExp_of_lt n () (by decide),
      5, P11.G₀.mem_support_sampleExp_of_lt n () (by decide),
      9, P11.G₀.mem_support_sampleExp_of_lt n () (by decide), rfl⟩
  obtain ⟨⟨⟩, a, b, δ, -, -, -, hEq, hdec⟩ :=
    bb1WordIBE_correct P11 PartialDecoder.unit (isElemQ 11) (isElemQ_complete 11 (by norm_num))
      genUnit n _ hsetup
  have hmsk := (encBB1MSK P11.toPairingGroupFamily).injective (congrArg Prod.snd hEq)
  rcases Prod.mk.inj hmsk with ⟨-, hrest⟩
  rcases Prod.mk.inj hrest with ⟨rfl, hrest2⟩
  rcases Prod.mk.inj hrest2 with ⟨rfl, rfl⟩
  exact hdec (encNat 1) (7 : ZMod 11) (by decide)

/-- **Positive witness at prime order `q = 2`**: on `P2` (`order () = 2`), every supported master
key pair from `setup`, every canonical identity `id ∈ ZMod 2`, and every message `m ∈ ZMod 2`
decrypt with zero error, plus concrete `id = 0` and `id = 1` evaluations. -/
example (n : ℕ) :
    P2.G₀.order () = 2 ∧
      (bb1EncryptWord P2 (isElemQ 2) () (encNat 1) (encNat 1) (encNat 1)
          (encNat 0) (encNat 1) 1).bind
        (bb1WordDecrypt P2 PartialDecoder.unit (isElemQ 2)
          (bb1SKWord P2.toPairingGroupFamily () 1 1 1 0 1)) = some (encNat 1) ∧
      (bb1EncryptWord P2 (isElemQ 2) () (encNat 1) (encNat 1) (encNat 1)
          (encNat 1) (encNat 0) 1).bind
        (bb1WordDecrypt P2 PartialDecoder.unit (isElemQ 2)
          (bb1SKWord P2.toPairingGroupFamily () 1 1 1 1 0)) = some (encNat 0) ∧
      ∀ keys ∈ (ProbComp.eval
          ((bb1WordIBE P2 PartialDecoder.unit (isElemQ 2) genUnit n).setup)).support,
        ∀ (id m : ZMod 2),
          ∀ sk ∈ (ProbComp.eval ((bb1WordIBE P2 PartialDecoder.unit (isElemQ 2) genUnit n).keyGen
              keys.2 (encNat id.val))).support,
            ∀ c ∈ (ProbComp.eval ((bb1WordIBE P2 PartialDecoder.unit (isElemQ 2) genUnit n).encrypt
                keys.1 (encNat id.val) (P2.GT.encode () m))).support,
              (bb1WordIBE P2 PartialDecoder.unit (isElemQ 2) genUnit n).decrypt sk c =
                some (P2.GT.encode () m) := by
  refine ⟨rfl, by decide, by decide, fun keys hkeys id m => ?_⟩
  obtain ⟨⟨⟩, _, _, _, -, -, -, -, hdec⟩ :=
    bb1WordIBE_correct P2 PartialDecoder.unit (isElemQ 2) (isElemQ_complete 2 Nat.prime_two)
      genUnit n keys hkeys
  exact hdec (encNat id.val) m (isCanonicalIdWord_encNat_val (q := 2) id)

/-! ### Negative non-canonical identity, subgroup, and `G_T` rejection witnesses -/

/-- **Negative witness rejecting non-canonical identities**: shifted `(3 + 11).bits` and
zero-padded `3.bits ++ [false]` words fail `isCanonicalIdWord` and are rejected by `bb1Valid`,
`keyGen`, and `encrypt`, while canonical `3.bits` produces non-empty ciphertexts distinct in
distribution from `pure []`. -/
example (n : ℕ) :
    let mpk := bb1MPKWord P11.toPairingGroupFamily () 2 5 9
    let msk := encBB1MSK P11.toPairingGroupFamily ((), 2, 5, 9)
    let wCanon := (3 : ℕ).bits
    let wShift := (3 + 11 : ℕ).bits
    let wPad := wCanon ++ [false]
    wShift ≠ wCanon ∧ wPad ≠ wCanon ∧
      isCanonicalIdWord 11 wCanon = true ∧ isCanonicalIdWord 11 wShift = false ∧
      isCanonicalIdWord 11 wPad = false ∧
      bb1Valid P11.toPairingGroupFamily PartialDecoder.unit (isElemQ 11) n mpk
        (wShift, encNat 1) (wShift, encNat 2) = false ∧
      bb1Valid P11.toPairingGroupFamily PartialDecoder.unit (isElemQ 11) n mpk
        (wPad, encNat 1) (wPad, encNat 2) = false ∧
      (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).keyGen msk wShift = pure [] ∧
      (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).keyGen msk wPad = pure [] ∧
      (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).encrypt mpk wShift (encNat 7) =
        pure [] ∧
      (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).encrypt mpk wPad (encNat 7) =
        pure [] ∧
      ProbComp.eval ((bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).encrypt mpk wShift
        (encNat 7)) ≠
        ProbComp.eval ((bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).encrypt mpk
          wCanon (encNat 7)) := by
  have hEncShift : (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).encrypt
      (bb1MPKWord P11.toPairingGroupFamily () 2 5 9) (3 + 11 : ℕ).bits (encNat 7) = pure [] :=
    bb1WordIBE_encrypt_eq_pure_nil_of_invalid P11 PartialDecoder.unit (isElemQ 11) genUnit n ()
      _ _ _ _ _ (by decide)
  have hDistNe : ProbComp.eval (pure ([] : List Bool)) ≠
      ProbComp.eval ((bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).encrypt
        (bb1MPKWord P11.toPairingGroupFamily () 2 5 9) (3 : ℕ).bits (encNat 7)) := fun h => by
    have hmem : ([] : List Bool) ∈ (ProbComp.eval
        ((bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).encrypt
          (bb1MPKWord P11.toPairingGroupFamily () 2 5 9) (3 : ℕ).bits (encNat 7))).support :=
      h ▸ ProbComp.eval_pure ([] : List Bool) ▸ PMF.support_pure _ ▸ Set.mem_singleton _
    rw [eval_bb1WordIBE_encrypt P11 PartialDecoder.unit (isElemQ 11) genUnit n () 2 5 9
      (by decide) (by decide) (by decide), PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨_, -, hsEq⟩
    have hlen := congrArg List.length hsEq
    simp only [encBB1CT, encProd_apply, encBits_apply, List.length_append, List.length_nil,
      length_delimit] at hlen
    omega
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by simp only [bb1Valid]; decide, by simp only [bb1Valid]; decide,
    bb1WordIBE_keyGen_eq_pure_nil_of_invalid P11 PartialDecoder.unit (isElemQ 11) genUnit n ()
      2 5 9 _ (by decide),
    bb1WordIBE_keyGen_eq_pure_nil_of_invalid P11 PartialDecoder.unit (isElemQ 11) genUnit n ()
      2 5 9 _ (by decide),
    hEncShift,
    bb1WordIBE_encrypt_eq_pure_nil_of_invalid P11 PartialDecoder.unit (isElemQ 11) genUnit n ()
      _ _ _ _ _ (by decide),
    by rw [hEncShift]; exact hDistNe⟩

/-- **Cofactor-2 subgroup rejection witness on `PCof2` (with `PartialDecoder.unit`)**: order-2
torsion and coset-shifted non-subgroup words in `G₀` and `G₁` are rejected by `bb1DecryptWord`,
`bb1EncryptWord`, `(bb1WordIBE ...).decrypt`, and `(bb1WordIBE ...).encrypt`. -/
example (n : ℕ) (a b δ id r : ℕ) (sk₀ sk₁ c₀ c₁ : ZMod 7) (c₂ T w m : List Bool) (s : ℕ) :
    let torsion := cofactor2TorsionWord dCof7
    let shift0 := cofactor2ShiftedWord dCof7 c₀
    let shift1 := cofactor2ShiftedWord dCof7 c₁
    let skHonest := encBB1SK PCof2.toPairingGroupFamily
      ((), PCof2.G₀.encode () sk₀, PCof2.G₀.encode () sk₁)
    let skBad := encBB1SK PCof2.toPairingGroupFamily
      ((), cofactor2ShiftedWord dCof7 sk₀, PCof2.G₀.encode () sk₁)
    let ctHonest := encBB1CT (PCof2.G₁.encode () c₀, PCof2.G₁.encode () c₁, c₂)
    let ctTorsion := encBB1CT (torsion, torsion, PCof2.GT.encode () c₀)
    let ctBad := encBB1CT (shift0, shift1, c₂)
    let mpkBad := encBB1MPK PCof2.toPairingGroupFamily ((), shift0, PCof2.G₁.encode () c₁, T)
    PCof2.isElem₁ ((), torsion) = false ∧
      PCof2.isElem₁ ((), shift0) = false ∧
      bb1DecryptWord PCof2 (isElemQ 7) () (PCof2.G₀.encode () sk₀) (PCof2.G₀.encode () sk₁)
        torsion torsion (PCof2.GT.encode () c₀) = none ∧
      (bb1WordIBE PCof2 PartialDecoder.unit (isElemQ 7) genUnit n).decrypt
        (bb1SKWord PCof2.toPairingGroupFamily () a b δ id r) ctTorsion = none ∧
      (bb1WordIBE PCof2 PartialDecoder.unit (isElemQ 7) genUnit n).decrypt skHonest ctBad = none ∧
      (bb1WordIBE PCof2 PartialDecoder.unit (isElemQ 7) genUnit n).decrypt skBad ctHonest = none ∧
      bb1EncryptWord PCof2 (isElemQ 7) () shift0 (PCof2.G₁.encode () c₁) T w m s = none ∧
      (bb1WordIBE PCof2 PartialDecoder.unit (isElemQ 7) genUnit n).encrypt mpkBad w m =
        pure [] := by
  have htor : PCof2.isElem₁ ((), cofactor2TorsionWord dCof7) = false :=
    (cofactor2TorsionWord_spec dCof7).2
  have hsh0 : PCof2.isElem₁ ((), cofactor2ShiftedWord dCof7 c₀) = false :=
    (cofactor2ShiftedWord_spec dCof7 c₀).2
  have hskBad : PCof2.isElem₀ ((), cofactor2ShiftedWord dCof7 sk₀) = false :=
    (cofactor2ShiftedWord_spec dCof7 sk₀).2
  exact ⟨htor, hsh0,
    (bb1DecryptWord_eq_none_iff PCof2 (isElemQ 7) () _ _ _ _ _).mpr (by simp [htor]),
    (bb1WordIBE_decrypt_eq_none_iff PCof2 PartialDecoder.unit (isElemQ 7) genUnit n ()
      _ _ _ _ _).mpr (by simp [htor]),
    (bb1WordIBE_decrypt_eq_none_iff PCof2 PartialDecoder.unit (isElemQ 7) genUnit n ()
      _ _ _ _ _).mpr (by simp [hsh0]),
    (bb1WordIBE_decrypt_eq_none_iff PCof2 PartialDecoder.unit (isElemQ 7) genUnit n ()
      _ _ _ _ _).mpr (fun h => Bool.false_ne_true (hskBad ▸ h.1)),
    (bb1EncryptWord_eq_none_iff PCof2 (isElemQ 7) () _ _ T w m s).mpr (by simp [hsh0]),
    bb1WordIBE_encrypt_eq_pure_nil_of_invalid PCof2 PartialDecoder.unit (isElemQ 7) genUnit n ()
      _ _ T w m (by simp [hsh0])⟩

/-- **Non-`G_T` rejection witness on `P11`**: words outside `G_T` (`encNat 12` for `ZMod 11`) are
rejected as target `T`, message `m`, and ciphertext payload `c₂`. -/
example (n : ℕ) :
    let badGT := encNat 12
    let goodSK := bb1SKWord P11.toPairingGroupFamily () 2 5 9 3 4
    let mpkBadT := encBB1MPK P11.toPairingGroupFamily ((), encNat 2, encNat 9, badGT)
    let mpkGood := bb1MPKWord P11.toPairingGroupFamily () 2 5 9
    isElemQ 11 ((), badGT) = false ∧
      bb1EncryptWord P11 (isElemQ 11) () (encNat 2) (encNat 9) badGT (encNat 3) (encNat 7) 6 =
        none ∧
      bb1EncryptWord P11 (isElemQ 11) () (encNat 2) (encNat 9) (encNat 10) (encNat 3) badGT 6 =
        none ∧
      (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).encrypt mpkBadT (encNat 3)
        (encNat 7) = pure [] ∧
      (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).encrypt mpkGood (encNat 3)
        badGT = pure [] ∧
      bb1DecryptWord P11 (isElemQ 11) () (encNat 4) (encNat 4) (encNat 6) (encNat 2) badGT =
        none ∧
      (bb1WordIBE P11 PartialDecoder.unit (isElemQ 11) genUnit n).decrypt goodSK
        (encBB1CT (encNat 6, encNat 2, badGT)) = none := by
  refine ⟨by decide, by decide, by decide,
    bb1WordIBE_encrypt_eq_pure_nil_of_invalid P11 PartialDecoder.unit (isElemQ 11) genUnit n ()
      _ _ _ _ _ (by decide),
    bb1WordIBE_encrypt_eq_pure_nil_of_invalid P11 PartialDecoder.unit (isElemQ 11) genUnit n ()
      _ _ _ _ _ (by decide),
    by decide, by simp only [bb1WordIBE]; decide⟩

end CslibFrontierTests.Crypto.BonehBoyenIBE
