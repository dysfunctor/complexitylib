/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Computational.MsgVector
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Crypto.Computational.PointchevalSandersSig
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure -- shake: keep
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-Level Pointcheval–Sanders Signatures and Strict PPT Certificates

This module wraps the fixed-group algebraic scheme in
`CslibFrontier.Crypto.Computational.PointchevalSandersSig` at the bit-string word level:

* Signatures live in `P.G₀.Carrier d` (with canonical bit decoding `P.decode₀` and membership check
  `P.isElem₀`), and public keys live in `P.G₁.Carrier d`. Over a `BiDecodablePairingGroupFamily`,
  `psVectorVerify` validates canonical `G₁` subgroup membership (`P.isElem₁`) and non-identity
  (`!= P.G₁.encode d 0`) on `xWord` and every entry of `yWords` in addition to validating
  signatures and canonical message vectors.
* `psVectorKeyGen` (sampling nonzero exponents via `sampleNonzeroExp`), `psVectorSign`,
  `psVectorVerify`, and `psVectorRerand` operate on canonical `encList encNat` message vectors
  encoding `Fin r → ZMod q`. As word-level hardening guards beyond the abstract Pointcheval and
  Sanders presentation, `psVectorSign` enforces canonical `skPayloadDecoder` framing and reduced
  nonzero secret-key scalar bounds (`0 < xNat < q` and `0 < y < q` for every `y ∈ yNats`, matching
  `psVectorKeyGen` and `psVectorVerify`) in addition to canonical `r`-message vector checks, and
  `psVectorRerand` enforces canonical `bitsPairDecoder` framing, `G₀` subgroup membership
  (`P.isElem₀`), and non-identity (`s1Word != P.G₀.encode d 0`), failing closed with `pure []` on
  invalid inputs.
* `psVectorVerify_sign` establishes verification completeness and `psVectorVerify_rerand` proves
  that rerandomization preserves verification.

## Main definitions

* `Cslib.Crypto.PointchevalSandersSig.toPSParams`: pairing adapter to `Params`.
* `Cslib.Crypto.PointchevalSandersSig.bitsPairDecoder`,
  `Cslib.Crypto.PointchevalSandersSig.encPKPayload`,
  `Cslib.Crypto.PointchevalSandersSig.skPayloadDecoder`,
  `Cslib.Crypto.PointchevalSandersSig.scalarModDecoder`: canonical word codecs and partial decoders.
* `Cslib.Crypto.PointchevalSandersSig.psVectorKeyGen`, `.psVectorSign`, `.psVectorVerify`,
  `.psVectorRerand`: word-level algorithms with strict-PPT and polynomial-time certificates.

## Main results

* `Cslib.Crypto.PointchevalSandersSig.scalarModDecoder_encNat`: canonical scalar decoding
  round-trip.
* `Cslib.Crypto.PointchevalSandersSig.isPPTOn_psVectorKeyGen`, `.isPPTOn_psVectorSign`,
  `.computableInPolyTime_psVectorVerify`, `.isPPTOn_psVectorRerand`: efficiency certificates.
* `Cslib.Crypto.PointchevalSandersSig.psVectorVerify_encode_iff`,
  `.psVectorVerify_eq_false_of_invalid_pk`, `.psVectorSign_eq_pure_nil_of_invalid_sk`,
  `.psVectorRerand_eq_pure_nil_of_invalid_sig`, `.psVectorVerify_unpack`, `.psVectorVerify_sign`,
  `.psVectorVerify_rerand`: verification characterization, invalid-key and invalid-signature
  rejection, signature unpacking, completeness, and rerandomization invariance.
-/

public section

namespace Cslib.Crypto.PointchevalSandersSig

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Pairing adapter and algebraic helpers -/

/-- View a `PairingGroupFamily` at group parameters `d` as `PointchevalSandersSig.Params`, with
signatures in `P.G₀.Carrier d` and public keys in `P.G₁.Carrier d`. -/
@[expose] def toPSParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) where
  g₂ := P.G₁.generator d
  pair := P.pair d

/-! ### Canonical word encodings and partial decoders -/

/-- Canonical strict partial decoder for pairs of raw bit strings (`encProd encBits encBits`). -/
@[expose] def bitsPairDecoder : PartialDecoder (encProd encBits encBits) :=
  PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
    (PartialDecoder.ofDecoder Decoder.bits)

/-- Canonical framed-pair / framed-list encoding (`encProd encBits (encList encBits)`) for a
Pointcheval–Sanders public-key payload `(XWord, YWords)`. -/
abbrev encPKPayload : List Bool × List (List Bool) ↪ List Bool :=
  encProd encBits (encList encBits)

/-- Canonical strict partial decoder for public-key payloads `(XWord, YWords)`. -/
private def pkPayloadDecoder : PartialDecoder encPKPayload :=
  PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
    (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.bits))

/-- Canonical strict partial decoder for secret-key payloads `(xNat, yNats)`. -/
@[expose] def skPayloadDecoder : PartialDecoder (encProd encNat (encList encNat)) :=
  PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.nat) natListDecoder

/-- Canonical strict partial decoder for a scalar residue modulo `q` encoded via `encNat`. -/
@[expose] def scalarModDecoder (q : ℕ) (w : List Bool) : Option (ZMod q) :=
  if w == encNat (ofBits w % q) then some (ofBits w : ZMod q) else none

/-- Decoding a canonically encoded residue modulo `q` recovers the scalar. -/
theorem scalarModDecoder_encNat {q : ℕ} [NeZero q] (s : ZMod q) :
    scalarModDecoder q (encNat s.val) = some s := by
  have hs : s.val < q := ZMod.val_lt s
  simp only [scalarModDecoder, ofBits_encNat, Nat.mod_eq_of_lt hs, beq_self_eq_true, ↓reduceIte,
    ZMod.natCast_zmod_val]

-- Shared message-vector codec (`natListDecoder`, `encodeMsgVector`, `isMsgVector`,
-- `decodeMsgVector`, and lemmas) and fixed-arity `PrimeOrderGroupFamily.addScaledList`
-- are imported from `CslibFrontier.Crypto.Computational.MsgVector` and
-- `CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic`.

/-! ### Word-level PS key generation, signing, verification, and rerandomization -/

/-- Sample nonzero secret-key exponents `(x, ys)` in `{1, ..., q - 1}` via `sampleNonzeroExp` at
security parameter `n` and group parameters `d`, then encode the public and secret key payloads. -/
@[expose] noncomputable def psVectorKeyGen (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n : ℕ) : ProbComp (List Bool × List Bool) := do
  let x ← P.G₀.sampleNonzeroExp n d
  let ys ← OracleComp.replicateFin r (P.G₀.sampleNonzeroExp n d)
  let q := P.G₀.order d
  let xMod : ZMod q := x
  let yMods : Fin r → ZMod q := fun i => ys i
  let xWord := P.G₁.encode d (xMod • P.G₁.generator d)
  let yWords := List.ofFn fun i => P.G₁.encode d (yMods i • P.G₁.generator d)
  let pkWord := encPKPayload (xWord, yWords)
  let skWord := encProd encNat (encList encNat) (x % q, List.ofFn fun i => ys i % q)
  return (pkWord, skWord)

private def mkYWordsFromNat (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (ys : Fin r → ℕ) : List (List Bool) :=
  List.ofFn fun i => P.G₁.smul (d, ys i, P.G₁.encode d (P.G₁.generator d))

@[local fun_prop]
private theorem computableInPolyTime_mkYWordsFromNat (P : PairingGroupFamily)
    {r : ℕ} {α : Type} {enc : α ↪ List Bool} {d : α → P.G₀.Desc} {ys : α → Fin r → ℕ}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hys : ComputableInPolyTime ys enc (encFinFn r encNat)) :
    ComputableInPolyTime (fun x => mkYWordsFromNat P (d x) r (ys x)) enc (encList encBits) := by
  have hmap : ComputableInPolyTime
      (fun x => (List.ofFn (ys x)).map fun n =>
        P.G₁.smul (d x, n, P.G₁.encode (d x) (P.G₁.generator (d x)))) enc (encList encBits) := by
    realize_ppt
  exact hmap.of_enc_eq fun x => by
    simp only [mkYWordsFromNat, List.map_ofFn]
    rfl

private structure KeyGenPost (P : PairingGroupFamily) (r : ℕ) where
  secParam : ℕ
  desc : P.G₀.Desc
  xExp : ℕ
  yExps : Fin r → ℕ

private enc_structure encKeyGenPost (P : PairingGroupFamily) (r : ℕ) : KeyGenPost P r where
  secParam : encUnary,
  desc : (P.G₀.encDesc),
  xExp : encNat,
  yExps : (encFinFn r encNat)

/-- Word-level Pointcheval–Sanders key generation is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_psVectorKeyGen (P : DecodablePairingGroupFamily)
    (r : ℕ) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits encBits)
      (fun p : ℕ × P.G₀.Desc => psVectorKeyGen P p.2 r p.1) := by
  let encStep := encProd (encProd encUnary P.G₀.encDesc) encNat
  let K := encKeyGenPost P.toPairingGroupFamily r
  have hx : IsPPTOn (encProd encUnary P.G₀.encDesc) encNat
      fun p : ℕ × P.G₀.Desc => P.G₀.sampleNonzeroExp p.1 p.2 :=
    P.G₀.isPPTOn_sampleNonzeroExp (by fun_prop) (by fun_prop)
  have hys : IsPPTOn encStep (encFinFn r encNat)
      fun p : (ℕ × P.G₀.Desc) × ℕ =>
        OracleComp.replicateFin r (P.G₀.sampleNonzeroExp p.1.1 p.1.2) :=
    IsPPTOn.replicateFin (P.G₀.isPPTOn_sampleNonzeroExp (by fun_prop) (by fun_prop)) r
  let finish (k : KeyGenPost P.toPairingGroupFamily r) : List Bool × List Bool :=
    let q := P.G₀.order k.desc
    let xWord := P.G₁.smul (k.desc, k.xExp, P.G₁.encode k.desc (P.G₁.generator k.desc))
    let yWords := mkYWordsFromNat P.toPairingGroupFamily k.desc r k.yExps
    (encPKPayload (xWord, yWords),
      encProd encNat (encList encNat) (k.xExp % q, (List.ofFn k.yExps).map (· % q)))
  have hfinish : ComputableInPolyTime finish K (encProd encBits encBits) := by
    realize_ppt [finish]
  have hwrap : ComputableInPolyTime
      (fun p : ((ℕ × P.G₀.Desc) × ℕ) × (Fin r → ℕ) => finish ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩)
      (encProd encStep (encFinFn r encNat)) (encProd encBits encBits) :=
    hfinish.comp (encKeyGenPost_mk_polyTime P.toPairingGroupFamily r
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have hcomp : IsPPTOn (encProd encUnary P.G₀.encDesc) (encProd encBits encBits) fun p => do
      let x ← P.G₀.sampleNonzeroExp p.1 p.2
      let ys ← OracleComp.replicateFin r (P.G₀.sampleNonzeroExp p.1 p.2)
      return finish ⟨p.1, p.2, x, ys⟩ :=
    hx.bind_with (hys.bind_with hwrap.isPPTOn)
  refine hcomp.congr fun p => ?_
  dsimp only [psVectorKeyGen, finish, mkYWordsFromNat]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1 with x
  congr 1 with ys
  simp only [P.G₁.smul_encode, List.map_ofFn]
  rfl

/-- Word-level randomized PS signing on canonical `r`-message vectors. As a word-level hardening
guard beyond the abstract Pointcheval and Sanders presentation, validates canonical
`skPayloadDecoder` framing, reduced nonzero secret-key scalar bounds `0 < xNat < q` and
`0 < y < q` for every `y ∈ yNats` (aligning with `psVectorKeyGen` and `psVectorVerify`), and
canonical `r`-message vector framing with `m < q` for every `m ∈ mNats`. Fails closed with
`pure []` on malformed, zero, or out-of-range keys or message vectors. -/
@[expose] noncomputable def psVectorSign (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (skWord msgWord : List Bool) : ProbComp (List Bool) :=
  match skPayloadDecoder.decode skWord, natListDecoder.decode msgWord with
  | some (xNat, yNats), some mNats =>
    let q := P.G₀.order d
    if decide (0 < xNat) && decide (xNat < q) && yNats.length == r &&
        yNats.all (fun y => decide (0 < y) && decide (y < q)) &&
        mNats.length == r && mNats.all (· < q) then do
      let unz ← P.G₀.sampleNonzeroExp n d
      let exp := (xNat + PrimeOrderGroupFamily.dotProductNat q mNats yNats) % q
      let hWord := P.G₀.smul (d, unz, P.G₀.encode d (P.G₀.generator d))
      let s2Word := P.G₀.smul (d, exp, hWord)
      return encProd encBits encBits (hWord, s2Word)
    else pure []
  | _, _ => pure []

/-- Word-level Pointcheval–Sanders signing is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_psVectorSign (P : DecodablePairingGroupFamily) (r : ℕ) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc (encProd encBits encBits))) encBits
      (fun p : ℕ × P.G₀.Desc × List Bool × List Bool =>
        psVectorSign P p.1 p.2.1 r p.2.2.1 p.2.2.2) := by
  have _ := skPayloadDecoder.computable
  have _ := natListDecoder.computable
  realize_ppt [psVectorSign]

/-- Deterministic word-level PS signature verification on canonical `r`-message vectors over a
`BiDecodablePairingGroupFamily`. Validates canonical `G₁` subgroup membership (`P.isElem₁`) and
non-identity (`!= P.G₁.encode d 0`) on `xWord` and every entry of `yWords`, canonical message
vector framing and `< q` bounds, and canonical `G₀` membership and non-identity `s1Word`. -/
def psVectorVerify (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (pkWord msgWord sigWord : List Bool) : Bool :=
  match pkPayloadDecoder.decode pkWord, natListDecoder.decode msgWord,
      bitsPairDecoder.decode sigWord with
  | some (xWord, yWords), some mNats, some (s1Word, s2Word) =>
    let q := P.G₀.order d
    let zero₀ := P.G₀.encode d 0
    let zero₁ := P.G₁.encode d 0
    if yWords.length == r && mNats.length == r && mNats.all (· < q) &&
        P.isElem₁ (d, xWord) && (xWord != zero₁) &&
        yWords.all (fun y => P.isElem₁ (d, y) && (y != zero₁)) &&
        P.isElem₀ (d, s1Word) && P.isElem₀ (d, s2Word) && (s1Word != zero₀) then
      let aggPK := P.G₁.toFamily.addScaledList d r xWord mNats yWords
      let g₁Word := P.G₁.encode d (P.G₁.generator d)
      P.pairEncoded (d, s1Word, aggPK) == P.pairEncoded (d, s2Word, g₁Word)
    else false
  | _, _, _ => false

attribute [local fun_prop] PairingGroupFamily.computableInPolyTime_pairEncoded

/-- Word-level Pointcheval–Sanders verification runs in polynomial time. -/
@[program_certificate, fun_prop] theorem computableInPolyTime_psVectorVerify
    (P : BiDecodablePairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × List Bool =>
        psVectorVerify P p.1 r p.2.1 p.2.2.1 p.2.2.2)
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))) encBool := by
  have _ := pkPayloadDecoder.computable
  have _ := natListDecoder.computable
  have _ := bitsPairDecoder.computable
  realize_ppt [psVectorVerify]

/-- Word-level signature rerandomization: as a word-level hardening guard beyond the abstract
Pointcheval and Sanders presentation, validates canonical `bitsPairDecoder` framing, canonical
`G₀` subgroup membership (`P.isElem₀`) on both components, and non-identity
(`s1Word != P.G₀.encode d 0`), failing closed with `pure []` on malformed, non-subgroup, or
identity signatures, and otherwise scaling both `G₀` components by a random nonzero scalar
sampled via `sampleNonzeroExp`. -/
noncomputable def psVectorRerand (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (sigWord : List Bool) : ProbComp (List Bool) :=
  match bitsPairDecoder.decode sigWord with
  | none => pure []
  | some (s1Word, s2Word) =>
    if P.isElem₀ (d, s1Word) && P.isElem₀ (d, s2Word) && (s1Word != P.G₀.encode d 0) then do
      let tnz ← P.G₀.sampleNonzeroExp n d
      return encProd encBits encBits (P.G₀.smul (d, tnz, s1Word), P.G₀.smul (d, tnz, s2Word))
    else pure []

/-- Word-level Pointcheval–Sanders signature rerandomization is uniform strict PPT. -/
@[program_certificate] theorem isPPTOn_psVectorRerand (P : DecodablePairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd P.G₀.encDesc encBits)) encBits
      (fun p : ℕ × P.G₀.Desc × List Bool => psVectorRerand P p.1 p.2.1 p.2.2) := by
  have _ := bitsPairDecoder.computable
  realize_ppt [psVectorRerand]

/-! ### Completeness and rerandomization invariance -/

/-- On canonically encoded public keys, message vectors, and signatures, `psVectorVerify` holds
iff `pk.X ≠ 0`, every `pk.Y i ≠ 0`, and algebraic `Params.Verify` holds. -/
theorem psVectorVerify_encode_iff (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (pk : PublicKey (P.G₁.Carrier d) r) (m : Fin r → ZMod (P.G₀.order d))
    (s : Sig (P.G₀.Carrier d)) :
    let pkWord := encPKPayload
      (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i))
    let sigWord := encProd encBits encBits (P.G₀.encode d s.σ₁, P.G₀.encode d s.σ₂)
    psVectorVerify P d r pkWord (encodeMsgVector m) sigWord = true ↔
      pk.X ≠ 0 ∧ (∀ i, pk.Y i ≠ 0) ∧ (toPSParams P.toPairingGroupFamily d).Verify pk m s := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro pkWord sigWord
  have hpkDec : pkPayloadDecoder.decode pkWord =
      some (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i)) :=
    pkPayloadDecoder.decode_enc _
  have hmDec : natListDecoder.decode (encodeMsgVector m) =
      some (List.ofFn fun i => (m i).val) :=
    natListDecoder.decode_enc _
  have hsigDec : bitsPairDecoder.decode sigWord =
      some (P.G₀.encode d s.σ₁, P.G₀.encode d s.σ₂) :=
    bitsPairDecoder.decode_enc _
  have hall := list_ofFn_zmodVal_all_lt m
  have hagg : P.G₁.toFamily.addScaledList d r (P.G₁.encode d pk.X)
      (List.ofFn fun i => (m i).val) (List.ofFn fun i => P.G₁.encode d (pk.Y i)) =
      P.G₁.encode d (pk.X + ∑ i : Fin r, m i • pk.Y i) :=
    P.G₁.toFamily.addScaledList_ofFn d r pk.X m pk.Y
  have heX : P.isElem₁ (d, P.G₁.encode d pk.X) = true := P.G₁Dec.isElem_encode d pk.X
  have hallY :
      ((List.ofFn fun i : Fin r => P.G₁.encode d (pk.Y i)).all
        fun y => P.isElem₁ (d, y) && (y != P.G₁.encode d 0)) = decide (∀ i, pk.Y i ≠ 0) :=
    P.G₁Dec.list_ofFn_isNonzeroElem_all d pk.Y
  have he1 : P.isElem₀ (d, P.G₀.encode d s.σ₁) = true := P.toDecodableG₀.isElem_encode d s.σ₁
  have he2 : P.isElem₀ (d, P.G₀.encode d s.σ₂) = true := P.toDecodableG₀.isElem_encode d s.σ₂
  simp only [psVectorVerify, hpkDec, hmDec, hsigDec, List.length_ofFn, beq_self_eq_true, hall,
    heX, hallY, he1, he2, P.G₁.toFamily.bne_encode_zero, P.G₀.bne_encode_zero,
    Bool.true_and, Bool.and_true, ite_eq_iff, Bool.false_eq_true, and_false, or_false,
    Bool.and_eq_true, decide_eq_true_eq, hagg, P.pairEncoded_encode, beq_iff_eq,
    (P.GT.encode_injective d).eq_iff]
  exact ⟨fun ⟨⟨⟨hX, hY⟩, hσ₁⟩, hp⟩ => ⟨hX, hY, hσ₁, hp⟩,
    fun ⟨hX, hY, hσ₁, hp⟩ => ⟨⟨⟨hX, hY⟩, hσ₁⟩, hp⟩⟩

/-- `psVectorVerify` rejects any encoded public-key payload `(xWord, yWords)` whose `X` component
or any `Y` component fails canonical `G₁` subgroup membership (`P.isElem₁`) or equals the `G₁`
identity `P.G₁.encode d 0`. -/
theorem psVectorVerify_eq_false_of_invalid_pk (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (xWord : List Bool) (yWords : List (List Bool))
    (msgWord sigWord : List Bool)
    (hbad : P.isElem₁ (d, xWord) = false ∨ xWord = P.G₁.encode d 0 ∨
      ∃ y ∈ yWords, P.isElem₁ (d, y) = false ∨ y = P.G₁.encode d 0) :
    psVectorVerify P d r (encPKPayload (xWord, yWords)) msgWord sigWord = false := by
  have hpkDec : pkPayloadDecoder.decode (encPKPayload (xWord, yWords)) = some (xWord, yWords) :=
    pkPayloadDecoder.decode_enc _
  dsimp only [psVectorVerify]
  rw [hpkDec]
  cases natListDecoder.decode msgWord with
  | none => rfl
  | some mNats =>
    cases bitsPairDecoder.decode sigWord with
    | none => rfl
    | some sig =>
      rcases sig with ⟨s1Word, s2Word⟩
      rcases hbad with hx | hx | ⟨y, hy, hybad⟩
      · simp [hx]
      · simp [hx]
      · have hallF : yWords.all (fun w => P.isElem₁ (d, w) && (w != P.G₁.encode d 0)) = false := by
          rw [Bool.eq_false_iff]
          intro hall
          have hmem := List.all_eq_true.mp hall y hy
          rcases hybad with hy1 | hy0
          · simp [hy1] at hmem
          · simp [hy0] at hmem
        simp [hallF]

/-- `psVectorSign` fails closed with `pure []` on any secret-key word `skWord` that fails
canonical `skPayloadDecoder` framing or decodes to `(xNat, yNats)` with `xNat ∉ {1, ..., q - 1}`,
`yNats.length ≠ r`, or some `y ∈ yNats` outside `{1, ..., q - 1}`. -/
theorem psVectorSign_eq_pure_nil_of_invalid_sk (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r : ℕ) (skWord msgWord : List Bool)
    (hbad : ∀ xNat yNats, skPayloadDecoder.decode skWord = some (xNat, yNats) →
      xNat = 0 ∨ P.G₀.order d ≤ xNat ∨ yNats.length ≠ r ∨
        ∃ y ∈ yNats, y = 0 ∨ P.G₀.order d ≤ y) :
    psVectorSign P n d r skWord msgWord = pure [] := by
  dsimp only [psVectorSign]
  cases hsk : skPayloadDecoder.decode skWord with
  | none => rfl
  | some sk =>
    rcases sk with ⟨xNat, yNats⟩
    cases natListDecoder.decode msgWord with
    | none => rfl
    | some mNats =>
      rcases hbad xNat yNats hsk with hx0 | hxq | hlen | ⟨y, hy, hybad⟩
      · simp [hx0]
      · have hxf : decide (xNat < P.G₀.order d) = false := decide_eq_false (Nat.not_lt.mpr hxq)
        simp [hxf]
      · simp [beq_eq_false_iff_ne.mpr hlen]
      · have hallF : yNats.all (fun w => decide (0 < w) && decide (w < P.G₀.order d)) = false := by
          rw [Bool.eq_false_iff]
          intro hall
          have hmem := List.all_eq_true.mp hall y hy
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
          omega
        simp [hallF]

/-- `psVectorRerand` fails closed with `pure []` on any signature word `sigWord` that fails
canonical `bitsPairDecoder` framing or decodes to `(s1Word, s2Word)` where either component
fails canonical `G₀` subgroup membership (`P.isElem₀`) or `s1Word = P.G₀.encode d 0`. -/
theorem psVectorRerand_eq_pure_nil_of_invalid_sig (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (sigWord : List Bool)
    (hbad : ∀ s1Word s2Word, bitsPairDecoder.decode sigWord = some (s1Word, s2Word) →
      P.isElem₀ (d, s1Word) = false ∨ P.isElem₀ (d, s2Word) = false ∨
        s1Word = P.G₀.encode d 0) :
    psVectorRerand P n d sigWord = pure [] := by
  dsimp only [psVectorRerand]
  cases hsig : bitsPairDecoder.decode sigWord with
  | none => rfl
  | some sig =>
    rcases sig with ⟨s1Word, s2Word⟩
    rcases hbad s1Word s2Word hsig with h1 | h2 | h0
    · simp [h1]
    · simp [h2]
    · simp [h0]

/-- Unpack an accepted word-level signature `sigWord` on canonical message vector `mWord` (decoding
to `m`) into canonical `G₀` group elements `(σ₁, σ₂)` satisfying algebraic `Verify`. -/
theorem psVectorVerify_unpack (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (pk : PublicKey (P.G₁.Carrier d) r) {m : Fin r → ZMod (P.G₀.order d)}
    {mWord sigWord : List Bool} (hm : decodeMsgVector (P.G₀.order d) r mWord = some m)
    (hver : psVectorVerify P d r
      (encPKPayload (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i)))
      mWord sigWord = true) :
    ∃ σ₁ σ₂ : P.G₀.Carrier d,
      sigWord = encProd encBits encBits (P.G₀.encode d σ₁, P.G₀.encode d σ₂) ∧
      (toPSParams P.toPairingGroupFamily d).Verify pk m ⟨σ₁, σ₂⟩ := by
  have hpkDec : pkPayloadDecoder.decode (encPKPayload
      (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i))) =
      some (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i)) :=
    pkPayloadDecoder.decode_enc _
  have hmDec := natListDecoder_decode_of_decodeMsgVector_eq_some hm
  dsimp only [psVectorVerify] at hver
  rw [hpkDec, hmDec] at hver
  rcases hsig : bitsPairDecoder.decode sigWord with _ | ⟨s1Word, s2Word⟩
  · simp [hsig] at hver
  · rw [hsig] at hver
    dsimp only at hver
    split_ifs at hver with hcond
    have hcond' := hcond
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond'
    obtain ⟨⟨⟨_, he1⟩, he2⟩, _⟩ := hcond'
    obtain ⟨(σ₁ : P.G₀.Carrier d), _, hs1eq⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem he1
    obtain ⟨(σ₂ : P.G₀.Carrier d), _, hs2eq⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem he2
    have hsigEq : sigWord = encProd encBits encBits (P.G₀.encode d σ₁, P.G₀.encode d σ₂) := by
      rw [← hs1eq, ← hs2eq] at hsig
      exact ((bitsPairDecoder.decode_eq_some_iff sigWord _).mp hsig).symm
    have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    have hver' : psVectorVerify P d r (encPKPayload
        (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i)))
        (encodeMsgVector m) (encProd encBits encBits (P.G₀.encode d σ₁, P.G₀.encode d σ₂)) =
        true := by
      dsimp only [psVectorVerify]
      rw [← encodeMsgVector_eq_of_decode_eq_some hm, ← hsigEq, hpkDec, hmDec, hsig]
      simpa only [hcond, ↓reduceIte] using hver
    exact ⟨σ₁, σ₂, hsigEq, ((psVectorVerify_encode_iff P d r pk m ⟨σ₁, σ₂⟩).mp hver').2.2⟩

/-- Completeness of word-level Pointcheval–Sanders signing with respect to `psVectorVerify`. -/
theorem psVectorVerify_sign (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (r : ℕ)
    {pkWord skWord : List Bool}
    (hkeys : (pkWord, skWord) ∈
      (ProbComp.eval (psVectorKeyGen P.toDecodablePairingGroupFamily d r n)).support)
    (m : Fin r → ZMod (P.G₀.order d)) {sigWord : List Bool}
    (hsig : sigWord ∈ (ProbComp.eval
      (psVectorSign P.toDecodablePairingGroupFamily n d r skWord (encodeMsgVector m))).support) :
    psVectorVerify P d r pkWord (encodeMsgVector m) sigWord = true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  supp_cases hkeys [psVectorKeyGen] with ⟨x, hx, ys, hys, rfl, rfl⟩
  let sk : SecretKey (P.G₀.order d) r := ⟨x, fun i => ys i⟩
  let pk := (toPSParams P.toPairingGroupFamily d).publicKey sk
  have hX_ne : pk.X ≠ 0 :=
    smul_ne_zero (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hx) (P.G₁.generator_ne_zero d)
  have hY_ne : ∀ i : Fin r, pk.Y i ≠ 0 := fun i =>
    smul_ne_zero (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d
      ((ProbComp.mem_support_replicateFin_iff r _ _).mp hys i)) (P.G₁.generator_ne_zero d)
  have ⟨hx1, hxlt⟩ := P.G₀.mem_support_sampleNonzeroExp n d hx
  have hx_pos : decide (0 < x % P.G₀.order d) = true :=
    decide_eq_true ((Nat.mod_eq_of_lt hxlt).symm ▸ Nat.lt_of_lt_of_le Nat.zero_lt_one hx1)
  have hx_lt : decide (x % P.G₀.order d < P.G₀.order d) = true :=
    decide_eq_true (Nat.mod_lt x hprime.out.pos)
  have hallY : (List.ofFn fun i : Fin r => ys i % P.G₀.order d).all
      (fun y => decide (0 < y) && decide (y < P.G₀.order d)) = true := by
    simp only [List.all_eq_true, List.mem_ofFn, Bool.and_eq_true, decide_eq_true_eq]
    rintro _ ⟨i, rfl⟩
    have ⟨h1, hlt⟩ := P.G₀.mem_support_sampleNonzeroExp n d
      ((ProbComp.mem_support_replicateFin_iff r _ _).mp hys i)
    rw [Nat.mod_eq_of_lt hlt]
    exact ⟨by omega, hlt⟩
  have hskDec : skPayloadDecoder.decode (encProd encNat (encList encNat)
      (x % P.G₀.order d, List.ofFn fun i => ys i % P.G₀.order d)) =
      some (x % P.G₀.order d, List.ofFn fun i => ys i % P.G₀.order d) :=
    skPayloadDecoder.decode_enc _
  have hmDec : natListDecoder.decode (encodeMsgVector m) =
      some (List.ofFn fun i => (m i).val) :=
    natListDecoder.decode_enc _
  have hall := list_ofFn_zmodVal_all_lt m
  have hexp : (x % P.G₀.order d + PrimeOrderGroupFamily.dotProductNat (P.G₀.order d)
      (List.ofFn fun i => (m i).val) (List.ofFn fun i => ys i % P.G₀.order d)) %
      P.G₀.order d = (sk.exponent m).val := by
    have hmod_x : x % P.G₀.order d = sk.x.val := by simp [sk, ZMod.val_natCast]
    have hys_val : (List.ofFn fun i : Fin r => ys i % P.G₀.order d) =
        List.ofFn fun i => (sk.y i).val :=
      congrArg List.ofFn (funext fun i => by simp [sk, ZMod.val_natCast])
    rw [hmod_x, hys_val, PrimeOrderGroupFamily.dotProductNat_ofFn_val, ← ZMod.val_add]
    congr 1
    simp only [SecretKey.exponent, dotProduct]
    exact congrArg (sk.x + ·) (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  simp only [psVectorSign, hskDec, hmDec, List.length_ofFn, beq_self_eq_true, hx_pos, hx_lt,
    hallY, hall, Bool.and_self, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsig
  obtain ⟨u, hu, rfl⟩ := hsig
  let unz : ZMod (P.G₀.order d) := u
  have hunz_ne : unz ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hu
  have hs_ver := (toPSParams P.toPairingGroupFamily d).verify_sign sk m
    (smul_ne_zero hunz_ne (P.G₀.generator_ne_zero d))
  have hiff := (psVectorVerify_encode_iff P d r pk m
    (sign sk m (unz • P.G₀.generator d))).mpr ⟨hX_ne, hY_ne, hs_ver⟩
  simpa only [P.G₀.smul_encode, hexp, ZMod.natCast_zmod_val, pk, Params.publicKey, toPSParams,
    sk, sign] using hiff

/-- Rerandomizing an accepted word-level signature via `psVectorRerand` preserves acceptance. -/
theorem psVectorVerify_rerand (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (r : ℕ)
    (pk : PublicKey (P.G₁.Carrier d) r) (m : Fin r → ZMod (P.G₀.order d))
    {sigWord rerandWord : List Bool}
    (hver : psVectorVerify P d r
      (encPKPayload
        (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i)))
      (encodeMsgVector m) sigWord = true)
    (hrerand : rerandWord ∈
      (ProbComp.eval (psVectorRerand P.toDecodablePairingGroupFamily n d sigWord)).support) :
    psVectorVerify P d r
      (encPKPayload
        (P.G₁.encode d pk.X, List.ofFn fun i => P.G₁.encode d (pk.Y i)))
      (encodeMsgVector m) rerandWord = true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hnz : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  have hm : decodeMsgVector (P.G₀.order d) r (encodeMsgVector m) = some m :=
    decodeMsgVector_encode m
  obtain ⟨σ₁, σ₂, hsigEq, hV⟩ := psVectorVerify_unpack P d r pk hm hver
  subst hsigEq
  obtain ⟨hX_ne, hY_ne, _⟩ := (psVectorVerify_encode_iff P d r pk m ⟨σ₁, σ₂⟩).mp hver
  have hsig : bitsPairDecoder.decode
      (encProd encBits encBits (P.G₀.encode d σ₁, P.G₀.encode d σ₂)) =
      some (P.G₀.encode d σ₁, P.G₀.encode d σ₂) :=
    bitsPairDecoder.decode_enc _
  have he1 : P.isElem₀ (d, P.G₀.encode d σ₁) = true := P.toDecodableG₀.isElem_encode d σ₁
  have he2 : P.isElem₀ (d, P.G₀.encode d σ₂) = true := P.toDecodableG₀.isElem_encode d σ₂
  have hne0 : (P.G₀.encode d σ₁ != P.G₀.encode d 0) = true :=
    bne_iff_ne.mpr ((P.G₀.encode_injective d).ne hV.1)
  supp_cases hrerand [psVectorRerand, hsig, he1, he2, hne0, Bool.and_self, ↓reduceIte] with
    ⟨t, ht, rfl⟩
  let tnz : ZMod (P.G₀.order d) := t
  have htnz : tnz ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d ht
  have h1 : P.G₀.smul (d, t, P.G₀.encode d σ₁) = P.G₀.encode d (tnz • σ₁) := by
    rw [P.G₀.smul_encode]
  have h2 : P.G₀.smul (d, t, P.G₀.encode d σ₂) = P.G₀.encode d (tnz • σ₂) := by
    rw [P.G₀.smul_encode]
  rw [h1, h2]
  exact (psVectorVerify_encode_iff P d r pk m (rerand tnz ⟨σ₁, σ₂⟩)).mpr
    ⟨hX_ne, hY_ne,
      (((toPSParams P.toPairingGroupFamily d).verify_rerand_iff htnz pk m ⟨σ₁, σ₂⟩).mpr hV)⟩

end Cslib.Crypto.PointchevalSandersSig
