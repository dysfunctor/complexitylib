/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.Signcryption.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.UniformNat.ModIndex
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.RandomOracle.AnswerList
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.UniformNat.LowerBound
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.StatisticalDistance.UniformBijOn
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Outsider one-time ROM IND-CPA security of Zheng signcryption

This module formalizes outsider one-time (single-challenge) chosen-plaintext security
(`SigncryptROMOneTimeINDCPA`) for the word-level Zheng signcryption schemes `SDSS1` and `SDSS2`
(`CslibFrontier/Crypto/Computational/Signcryption/Scheme.lean`) in the random oracle model, and
proves security under the standard Computational Diffie–Hellman assumption
(`PrimeOrderGroupFamily.CDH`), with an immediate corollary under `DDH`.

The adversary (`WordSigncryptAdversary`) only queries the random oracles (`SigncryptOp.kdf` and
`SigncryptOp.hash`) and receives a single challenge ciphertext (`signcryptOracleProb`); neither a
signcryption oracle nor an unsigncryption oracle is exposed. Outsider security gives the adversary
`(d, yA, yB)` while keeping both `xA` and `xB` secret; insider confidentiality (exposing `xA`) is
false for `SDSS1`/`SDSS2` because `xA` recovers `k` and `K = k • yB` directly from `(r, s)`.

The reduction follows the algebraic key-simulation technique for Schnorr-like signcryption: given a
CDH challenge `(u = a • g, yB = b • g)`, it samples random `s*, r*, ct*`, sets
`yA := s*⁻¹ • u - r* • g` (`SDSS1`) or `yA := r*⁻¹ • (s*⁻¹ • u - g)` (`SDSS2`), answers `.kdf`
and `.hash` queries consistently using a lazy list cache (`memoize`), and selects a uniform
candidate `K` from the recorded query list using `sampleModIndex`.

Note that these theorems formalize steps toward the full ROM security of Zheng signcryption
(modeled after Zheng, CRYPTO 1997, and Baek–Steinfeld–Zheng, PKC 2002; neither paper nor its
locators are verified or registered in `references.bib`), specifically outsider one-time ROM
confidentiality (without signcryption or unsigncryption oracles) under CDH in our fair-coin
word-level model; multi-challenge IND-CPA (with a signcryption oracle), IND-CCA2 (with
signcryption and unsigncryption oracles), and ROM EUF-CMA unforgeability are left for future work
(tracked in `#5293`).

## Main definitions

* `Cslib.Crypto.Signcryption.SigncryptChoice`, `Cslib.Crypto.Signcryption.SigncryptGuessInput`:
  two-stage one-time ROM IND-CPA challenge and guess records with framed wire encodings.
* `Cslib.Crypto.Signcryption.WordSigncryptAdversary`: two-stage ROM adversary (`choose`, `guess`)
  with random-oracle access only (`SigncryptOp.kdf`, `SigncryptOp.hash`) and its uniform strict
  oracle-PPT predicate `WordSigncryptAdversary.IsPPT`.
* `Cslib.Crypto.Signcryption.signcryptROMGame`,
  `Cslib.Crypto.Signcryption.SigncryptROMOneTimeINDCPA`: outsider one-time ROM IND-CPA experiment
  (single challenge ciphertext, no signcryption/unsigncryption oracle) and asymptotic
  indistinguishability definition.
* `Cslib.Crypto.Signcryption.signcryptChooseInputLen`,
  `Cslib.Crypto.Signcryption.signcryptGuessInputLen`: explicit stage-1/stage-2 input-length
  envelopes for `WordSigncryptAdversary`.
* `Cslib.Crypto.Signcryption.signcryptToWordCDHAdversary`,
  `Cslib.Crypto.Signcryption.signcryptToCDHAdversary`: explicit word-level and typed PPT CDH
  reductions for both `SDSS1` and `SDSS2`.

## Main results

* `Cslib.Crypto.Signcryption.isPPT_signcryptToWordCDHAdversary`,
  `Cslib.Crypto.Signcryption.isPPT_signcryptToCDHAdversary`: uniform strict-PPT certificates for
  `signcryptToWordCDHAdversary` and `signcryptToCDHAdversary`.
* `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_cdhWord_le`,
  `Cslib.Crypto.Signcryption.advantage_signcryptROMGame_le`: concrete finite-`n` word-CDH and
  typed-CDH advantage bounds.
* `Cslib.Crypto.Signcryption.exists_signcryptQueryBounds_of_isPPT`: stage query envelope
  certificate for uniform strict-PPT `WordSigncryptAdversary` instances.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.CDH.signcryptROMOneTimeINDCPA`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.signcryptROMOneTimeINDCPA`: outsider one-time
  ROM IND-CPA security of `SDSS1` and `SDSS2` under `CDH` and `DDH` over a
  `DecodablePrimeOrderGroupFamily`.
-/

public section

namespace Cslib.Crypto.Signcryption

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### 1. Two-stage one-time ROM IND-CPA adversary and security experiment -/

/-- Challenge-selection output of a two-stage one-time ROM IND-CPA signcryption adversary. -/
structure SigncryptChoice where
  /-- First challenge message word. -/
  leftMessage : List Bool
  /-- Second challenge message word. -/
  rightMessage : List Bool
  /-- Adversary state passed from `choose` to `guess`. -/
  state : List Bool
  deriving DecidableEq

/-- Framed wire encoding of `SigncryptChoice`: `leftMessage` (`encBits`, raw bitstring),
`rightMessage` (`encBits`, raw bitstring), followed by `state` (`encBits`, raw bitstring). -/
enc_structure encSigncryptChoice : SigncryptChoice where
  leftMessage : encBits, rightMessage : encBits, state : encBits

/-- Input passed to the second stage `guess` of a two-stage one-time ROM IND-CPA signcryption
adversary. -/
structure SigncryptGuessInput (F : PrimeOrderGroupFamily) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Public group description and `(yA, yB)`. -/
  publicKeys : SigncryptPublicKeys F
  /-- Challenge signcryption ciphertext `(ct*, r*, s*)`. -/
  ciphertext : SigncryptCiphertext
  /-- State returned by `choose`. -/
  state : List Bool

/-- Framed wire encoding of `SigncryptGuessInput`: `secParam` (`encUnary`, unary natural),
`publicKeys` (`encSigncryptPublicKeys F`), `ciphertext` (`encSigncryptCiphertext`), followed by
`state` (`encBits`, raw bitstring). -/
enc_structure encSigncryptGuessInput (F : PrimeOrderGroupFamily) : SigncryptGuessInput F where
  secParam : encUnary,
  publicKeys : (encSigncryptPublicKeys F),
  ciphertext : encSigncryptCiphertext,
  state : encBits

/-- A two-stage word-level ROM adversary for outsider one-time signcryption confidentiality
(accesses only the random oracles `.kdf` and `.hash`, with no signcryption or unsigncryption
oracle). -/
structure WordSigncryptAdversary (F : PrimeOrderGroupFamily) where
  /-- Choose two equal-length challenge messages `(m₀, m₁)` and state using RO queries. -/
  choose : ℕ → SigncryptPublicKeys F → FunctionOracleComp SigncryptOp SigncryptChoice
  /-- Distinguish `m₀` from `m₁` given `(n, pks, c*, st)` using RO queries. -/
  guess : SigncryptGuessInput F → FunctionOracleComp SigncryptOp Bool

/-- Both stages of `WordSigncryptAdversary` are uniform strict oracle PPT. -/
@[expose] def WordSigncryptAdversary.IsPPT {F : PrimeOrderGroupFamily}
    (A : WordSigncryptAdversary F) : Prop :=
  IsOraclePPTOn (encProd encUnary (encSigncryptPublicKeys F)) encSigncryptChoice
    (fun x => A.choose x.1 x.2) ∧
  IsOraclePPTOn (encSigncryptGuessInput F) encBool A.guess

/-- Mathematical random-oracle distribution for `.kdf` (`msgLen n`-bit masks) and `.hash`
(uniform residues in `ZMod (F.order d)` encoded with `encNat`). -/
@[expose] noncomputable def romDist (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) : SigncryptOp × List Bool → PMF (List Bool)
  | (.kdf, _) => ProbComp.eval (BitString.sampleList (msgLen n))
  | (.hash, _) => (PMF.uniformOfFintype (ZMod (F.order d))).map fun r => encNat r.val

/-- Outsider one-time (single-challenge) ROM IND-CPA experiment for Zheng signcryption (`SDSS1` or
`SDSS2`): honest sender and receiver keypairs are generated with `signcryptKeyGenProb`, and the
single challenge ciphertext is encrypted via `signcryptOracleProb` under a shared lazy random
oracle (`RandomOracle.answer`), with no signcryption or unsigncryption oracle exposed to `A`. -/
@[expose] noncomputable def signcryptROMGame (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F)
    (bit : Bool) (n : ℕ) : Game :=
  (setup n).bind fun d => do
    let kpA ← ProbComp.eval (signcryptKeyGenProb F n d)
    let kpB ← ProbComp.eval (signcryptKeyGenProb F n d)
    let pks : SigncryptPublicKeys F := ⟨d, kpA.publicKey, kpB.publicKey⟩
    let dist := romDist F msgLen n d
    let (choice, cache₁) ←
      ProbOracleComp.runWith (RandomOracle.answer dist) (A.choose n pks) (fun _ => none)
    if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
      let mBit := if bit then choice.rightMessage else choice.leftMessage
      let (cStar, cache₂) ←
        ProbOracleComp.runWith (RandomOracle.answer dist)
          (signcryptOracleProb F v msgLen n d kpB.publicKey kpA.secretKey mBit) cache₁
      let (guessBit, _) ←
        ProbOracleComp.runWith (RandomOracle.answer dist)
          (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂
      return guessBit
    else
      PMF.pure false

/-- Outsider one-time (single-challenge, no signcryption/unsigncryption oracle) IND-CPA security of
Zheng signcryption in the random oracle model. -/
@[expose] def SigncryptROMOneTimeINDCPA (F : PrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ) : Prop :=
  ∀ A : WordSigncryptAdversary F, A.IsPPT →
    Negligible fun n =>
      Game.advantage (signcryptROMGame F v setup msgLen A false n)
        (signcryptROMGame F v setup msgLen A true n)

/-! ### 2. Explicit CDH reduction and uniform strict-PPT certificate -/

/-- Fair-coin oracle reply sampler used inside the PPT reduction: `.kdf` returns `msgLen n`
fair bits, and `.hash` returns `encNat <$> F.sampleExp n d`. -/
private noncomputable def simWordReply (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (req : SigncryptOp × List Bool) : ProbComp (List Bool) :=
  match req.1 with
  | .kdf => BitString.sampleList (msgLen n)
  | .hash => encNat <$> F.sampleExp n d

/-- Word-level simulated sender public key `yA` from CDH left element word `uWord` and scalars
`(s*, r*)`: `s*⁻¹ • u - r* • g` for `SDSS1` and `r*⁻¹ • (s*⁻¹ • u - g)` for `SDSS2`. -/
private def simPubKeyWord (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (uWord : List Bool) (sStar rStar : ℕ) : List Bool :=
  let q := F.order d
  let gWord := F.encode d (F.generator d)
  let sInvU := F.smul (d, BinaryGcd.modInv (sStar % q) q, uWord)
  match v with
  | .sdss1 => F.wordSub d sInvU (F.smul (d, rStar % q, gWord))
  | .sdss2 => F.smul (d, BinaryGcd.modInv (rStar % q) q, F.wordSub d sInvU gWord)

@[fun_prop] private theorem computableInPolyTime_simPubKeyWord (F : PrimeOrderGroupFamily)
    (v : Variant) {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {uWord : α → List Bool}
    {sStar rStar : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hu : ComputableInPolyTime uWord enc encBits)
    (hs : ComputableInPolyTime sStar enc encNat)
    (hr : ComputableInPolyTime rStar enc encNat) :
    ComputableInPolyTime (fun a => simPubKeyWord F v (d a) (uWord a) (sStar a) (rStar a))
      enc encBits := by
  cases v <;> unfold simPubKeyWord <;> realize_ppt

/-- Candidate shared group-element bit-string extracted directly from a recorded `.kdf` or `.hash`
cache entry (falling back to `F.encode d 0` on malformed words) without requiring a polynomial-time
decoder. -/
private def candidateWordOfEntry (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) :
    (SigncryptOp × List Bool) × List Bool → List Bool
  | ((.kdf, w), _) => if F.isElem (d, w) then w else F.encode d 0
  | ((.hash, w), _) => if isHashQuery F d w then undelimit w else F.encode d 0

@[fun_prop] private theorem computableInPolyTime_candidateWordOfEntry
    (F : DecodablePrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {entry : α → (SigncryptOp × List Bool) × List Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (he : ComputableInPolyTime entry enc
      (encProd (encProd (encFinEnum SigncryptOp) encBits) encBits)) :
    ComputableInPolyTime (fun a => candidateWordOfEntry F (d a) (entry a)) enc encBits := by
  have hop : ComputableInPolyTime (fun a => (entry a).1.1) enc (encFinEnum SigncryptOp) := by
    fun_prop
  have hw : ComputableInPolyTime (fun a => (entry a).1.2) enc encBits := by fun_prop
  have hisKdf : ComputableInPolyTime (fun a => (entry a).1.1 == .kdf) enc encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum SigncryptOp) (encOut := encBool)
      fun op : SigncryptOp => op == .kdf).comp hop
  have hkdfBranch : ComputableInPolyTime
      (fun a => if F.isElem (d a, (entry a).1.2) then (entry a).1.2 else F.encode (d a) 0)
      enc encBits :=
    (F.computableInPolyTime_isElem_app hd hw).ite hw
      (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd)
  have hhashBranch : ComputableInPolyTime
      (fun a => if isHashQuery F (d a) (entry a).1.2 then undelimit (entry a).1.2
        else F.encode (d a) 0) enc encBits :=
    (computableInPolyTime_isHashQuery hd hw).ite (ComputableInPolyTime.undelimit.comp hw)
      (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd)
  exact (hisKdf.ite hkdfBranch hhashBranch).of_enc_eq fun a => by
    rcases entry a with ⟨⟨op, w⟩, _⟩
    cases op <;> simp [candidateWordOfEntry]

/-- Run both stages of `A` against lazy fair-coin `memoize (simWordReply F msgLen n d)` on a
simulated public key and challenge ciphertext `(ct*, r*, s*)`, returning the final query cache. -/
private noncomputable def signcryptTwoStageSim (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (uWord yBWord : List Bool) (sStar rStar : ℕ) (ctStar : List Bool) :
    ProbComp (List ((SigncryptOp × List Bool) × List Bool)) := do
  let bc ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (memoize (simWordReply F msgLen n d)))
    (A.choose n ⟨d, simPubKeyWord F v d uWord sStar rStar, yBWord⟩)).run []
  Prod.snd <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (memoize (simWordReply F msgLen n d)))
    (A.guess ⟨n, ⟨d, simPubKeyWord F v d uWord sStar rStar, yBWord⟩,
      ⟨ctStar, rStar, sStar⟩, bc.1.state⟩)).run bc.2

/-- Explicit word-level CDH adversary reducing from outsider one-time ROM IND-CPA of Zheng
signcryption (`SDSS1` or `SDSS2`) over a `DecodablePrimeOrderGroupFamily`. -/
noncomputable def signcryptToWordCDHAdversary (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (n : ℕ) : F.Desc × List Bool × List Bool → ProbComp (List Bool)
  | (d, uWord, yBWord) => do
    let sStar ← F.toPrimeOrderGroupFamily.sampleExp n d
    let rStar ← F.toPrimeOrderGroupFamily.sampleExp n d
    let ctStar ← BitString.sampleList (msgLen n)
    let cache₂ ← signcryptTwoStageSim F.toPrimeOrderGroupFamily v msgLen A n d uWord yBWord
      sStar rStar ctStar
    let idx ← ProbComp.sampleModIndex (n + cache₂.length) cache₂.length
    return candidateWordOfEntry F d (cache₂.getD idx ((SigncryptOp.kdf, []), []))

/-- Typed CDH adversary wrapper obtained via `F.wordToTypedCDHAdversary`. -/
noncomputable def signcryptToCDHAdversary (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) :
    F.toPrimeOrderGroupFamily.CDHAdversary :=
  F.wordToTypedCDHAdversary (signcryptToWordCDHAdversary F v msgLen A)

/-! #### Modular strict-PPT certificates for `signcryptToCDHAdversary` -/

private abbrev SimCache : Type := List ((SigncryptOp × List Bool) × List Bool)

private abbrev encSimOp : SigncryptOp × List Bool ↪ List Bool :=
  encProd (encFinEnum SigncryptOp) encBits

private abbrev encSimCache : SimCache ↪ List Bool :=
  encMemoCache encSimOp encBits

private theorem isPPTOn_simWordReply (F : PrimeOrderGroupFamily) {msgLen : ℕ → ℕ}
    {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
    {req : γ → SigncryptOp × List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hreq : ComputableInPolyTime req enc encSimOp) :
    IsPPTOn enc encBits (fun a => simWordReply F msgLen (n a) (d a) (req a)) := by
  have hkdfTag : ComputableInPolyTime (fun a => (req a).1 == .kdf) enc encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum SigncryptOp) (encOut := encBool)
      fun op : SigncryptOp => op == .kdf).comp (by realize_ppt)
  have hcond : IsPPTOn enc encBits
      (fun a => if (req a).1 == .kdf then BitString.sampleList (msgLen (n a))
        else encNat <$> F.sampleExp (n a) (d a)) := by
    realize_ppt
  exact hcond.congr fun a => by cases h : (req a).1 <;> simp [simWordReply, h]

private theorem simWordReply_length_le (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (req : SigncryptOp × List Bool)
    {w : List Bool} (hw : w ∈ (ProbComp.eval (simWordReply F msgLen n d req)).support) :
    w.length ≤ msgLen n + (encNat (F.order d)).length := by
  cases h : req.1
  · simp only [simWordReply, h, BitString.eval_sampleList] at hw
    rw [BitString.length_of_mem_support_uniformList hw]
    exact Nat.le_add_right _ _
  · simp only [simWordReply, h, ProbComp.eval_map, PMF.mem_support_map_iff] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    exact (length_encNat_mono (F.lt_order_of_mem_support_sampleExp hr).le).trans
      (Nat.le_add_left _ _)

private theorem isPPTOn_simCacheHandler (F : PrimeOrderGroupFamily) {msgLen : ℕ → ℕ}
    {Caller : Type} {encC : Caller ↪ List Bool} {n : Caller → ℕ} {d : Caller → F.Desc}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n encC encUnary) (hd : ComputableInPolyTime d encC F.encDesc) :
    IsPPTOn (encHandlerCall encC (encFinEnum SigncryptOp) encSimCache)
      (encProd encBits encSimCache)
      (fun ⟨c, req, cache⟩ => memoize (simWordReply F msgLen (n c) (d c)) req cache) := by
  let E := encHandlerCall encC (encFinEnum SigncryptOp) encSimCache
  have hn' : ComputableInPolyTime (fun x : Caller × (SigncryptOp × List Bool) × SimCache => n x.1)
      E encUnary := by realize_ppt
  have hd' : ComputableInPolyTime (fun x : Caller × (SigncryptOp × List Bool) × SimCache => d x.1)
      E F.encDesc := by realize_ppt
  have hq' : ComputableInPolyTime
      (fun x : Caller × (SigncryptOp × List Bool) × SimCache => x.2.1) E encSimOp := by
    realize_ppt
  have hc' : ComputableInPolyTime
      (fun x : Caller × (SigncryptOp × List Bool) × SimCache => x.2.2) E encSimCache := by
    realize_ppt
  exact IsPPTOn.memoize (compute := fun x _ => simWordReply F msgLen (n x.1) (d x.1) x.2.1)
    (isPPTOn_simWordReply F hmsgLen hn' hd' hq') hq' hc'

private theorem simCache_preserve (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    {Caller : Type} {encC : Caller ↪ List Bool} (n : Caller → ℕ) (d : Caller → F.Desc)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hn : ComputableInPolyTime n encC encUnary) (hd : ComputableInPolyTime d encC F.encDesc) :
    ∃ (growth : Caller → List Bool → ℕ),
      PolyBounded (fun p : Caller × List Bool => (encProd encC encBits p).length)
        (fun p => growth p.1 p.2) ∧
      ∀ c req cache,
        (∀ e ∈ cache, e.2.length ≤ msgLen (n c) + (encNat (F.order (d c))).length) →
        ∀ res ∈ (ProbComp.eval (memoize (simWordReply F msgLen (n c) (d c)) req cache)).support,
          (∀ e ∈ res.2, e.2.length ≤ msgLen (n c) + (encNat (F.order (d c))).length) ∧
          (encSimCache res.2).length ≤ (encSimCache cache).length + growth c req.2 := by
  let growth (c : Caller) (w : List Bool) : ℕ :=
    4 * (2 * 8 + w.length + 1) + 2 * (msgLen (n c) + (encNat (F.order (d c))).length) + 3
  have hg : PolyBounded (fun p : Caller × List Bool => (encProd encC encBits p).length)
      (fun p => growth p.1 p.2) := by
    have hmPoly : PolyBounded (fun p : Caller × List Bool => (encProd encC encBits p).length)
        (fun p => msgLen (n p.1)) :=
      (by realize_ppt : ComputableInPolyTime (fun p : Caller × List Bool => msgLen (n p.1))
        (encProd encC encBits) encUnary).polyBounded
    have hordPoly : PolyBounded (fun p : Caller × List Bool => (encProd encC encBits p).length)
        (fun p => (encNat (F.order (d p.1))).length) :=
      (by realize_ppt : ComputableInPolyTime
        (fun p : Caller × List Bool => (encNat (F.order (d p.1))).length)
        (encProd encC encBits) encUnary).polyBounded
    growth_poly
  refine ⟨growth, hg, fun c req cache hinv res hres => ?_⟩
  have hcall := memoize_call_size_le encSimOp encBits
    (fun r => ProbComp.eval (simWordReply F msgLen (n c) (d c) r)) req cache
    (msgLen (n c) + (encNat (F.order (d c))).length) hinv
    (fun _ hw => simWordReply_length_le F msgLen (n c) (d c) req hw)
    res (by simpa only [ProbComp.eval_memoize] using hres)
  have hopLen : (encFinEnum SigncryptOp req.1).length ≤ 8 := by
    cases req.1 <;> decide
  have hreqLen : (encSimOp req).length ≤ 2 * 8 + req.2.length + 1 := by
    enc_len [encSimOp]
  refine ⟨hcall.2.1, hcall.2.2.trans ?_⟩
  dsimp only [growth, encSimCache]
  omega

private theorem isPPTOn_chooseStage (F : PrimeOrderGroupFamily) {msgLen : ℕ → ℕ}
    {A : WordSigncryptAdversary F}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hchoose : IsOraclePPTOn (encProd encUnary (encSigncryptPublicKeys F)) encSigncryptChoice
      (fun x => A.choose x.1 x.2)) :
    IsPPTOn (encProd encUnary (encSigncryptPublicKeys F)) (encProd encSigncryptChoice encSimCache)
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (memoize (simWordReply F msgLen a.1 a.2.groupParameters)))
        (A.choose a.1 a.2)).run []) := by
  have hn : ComputableInPolyTime (fun a : ℕ × SigncryptPublicKeys F => a.1)
      (encProd encUnary (encSigncryptPublicKeys F)) encUnary := .fst _ _
  have hd : ComputableInPolyTime (fun a : ℕ × SigncryptPublicKeys F => a.2.groupParameters)
      (encProd encUnary (encSigncryptPublicKeys F)) F.encDesc := by fun_prop
  obtain ⟨growth, hg, hpres⟩ := simCache_preserve F msgLen
    (fun a : ℕ × SigncryptPublicKeys F => a.1) (fun a => a.2.groupParameters) hmsgLen hn hd
  refine (hchoose.run_interpret_preprocess_of_bounded_growth
    (prepare := id) (handler := fun a => memoize (simWordReply F msgLen a.1 a.2.groupParameters))
    (operationEncoding := encFinEnum SigncryptOp) (stateEncoding := encSimCache)
    .id' (isPPTOn_simCacheHandler F (n := fun a : ℕ × SigncryptPublicKeys F => a.1)
      (d := fun a => a.2.groupParameters) hmsgLen hn hd)
    (ComputableInPolyTime.const ([] : SimCache))
    (fun a cache => ∀ e ∈ cache,
      e.2.length ≤ msgLen a.1 + (encNat (F.order a.2.groupParameters)).length)
    (fun _ _ h => absurd h List.not_mem_nil) hg hpres).congr fun a => rfl

private theorem isPPTOn_guessStage (F : PrimeOrderGroupFamily) {msgLen : ℕ → ℕ}
    {A : WordSigncryptAdversary F}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hguess : IsOraclePPTOn (encSigncryptGuessInput F) encBool A.guess) :
    IsPPTOn (encProd (encSigncryptGuessInput F) encSimCache) (encProd encBool encSimCache)
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (memoize (simWordReply F msgLen a.1.secParam a.1.publicKeys.groupParameters)))
        (A.guess a.1)).run (a.2.filter fun e => decide (e.2.length ≤
          msgLen a.1.secParam + (encNat (F.order a.1.publicKeys.groupParameters)).length))) := by
  have hn : ComputableInPolyTime (fun a : SigncryptGuessInput F × SimCache => a.1.secParam)
      (encProd (encSigncryptGuessInput F) encSimCache) encUnary := by fun_prop
  have hd : ComputableInPolyTime
      (fun a : SigncryptGuessInput F × SimCache => a.1.publicKeys.groupParameters)
      (encProd (encSigncryptGuessInput F) encSimCache) F.encDesc := by fun_prop
  have hinit : ComputableInPolyTime
      (fun a : SigncryptGuessInput F × SimCache => a.2.filter fun e => decide (e.2.length ≤
        msgLen a.1.secParam + (encNat (F.order a.1.publicKeys.groupParameters)).length))
      (encProd (encSigncryptGuessInput F) encSimCache) encSimCache := by
    realize_ppt
  obtain ⟨growth, hg, hpres⟩ := simCache_preserve F msgLen
    (fun a : SigncryptGuessInput F × SimCache => a.1.secParam)
    (fun a => a.1.publicKeys.groupParameters) hmsgLen hn hd
  refine (hguess.run_interpret_preprocess_of_bounded_growth
    (prepare := Prod.fst) (handler := fun a =>
      memoize (simWordReply F msgLen a.1.secParam a.1.publicKeys.groupParameters))
    (operationEncoding := encFinEnum SigncryptOp) (stateEncoding := encSimCache)
    (.fst _ _) (isPPTOn_simCacheHandler F
      (n := fun a : SigncryptGuessInput F × SimCache => a.1.secParam)
      (d := fun a => a.1.publicKeys.groupParameters) hmsgLen hn hd) hinit
    (fun a cache => ∀ e ∈ cache, e.2.length ≤
      msgLen a.1.secParam + (encNat (F.order a.1.publicKeys.groupParameters)).length)
    (fun a e he => by
      simpa only [List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp he).2)
    hg hpres).congr fun a => rfl

private theorem mem_support_memoize_invariant_len {Key : Type} [BEq Key] [LawfulBEq Key]
    {α : Type} (dist : Key → PMF (List Bool)) (M : ℕ)
    (hdist : ∀ q, ∀ w ∈ (dist q).support, w.length ≤ M)
    (program : ProbOracleComp (fun _ : Key => List Bool) α) (cache : List (Key × List Bool))
    (hinit : ∀ e ∈ cache, e.2.length ≤ M) {res : α × List (Key × List Bool)}
    (hres : res ∈ (ProbOracleComp.runWith (memoize dist) program cache).support) :
    ∀ e ∈ res.2, e.2.length ≤ M := by
  rw [ProbOracleComp.runWith_eq_run_interpret] at hres
  rcases res with ⟨res₁, res₂⟩
  refine OracleComp.run_interpret_invariant _ (fun c => ∀ e ∈ c, e.2.length ≤ M)
    (fun q c hc a c' ha => ?_) program cache hinit res₁ res₂ hres
  cases q with
  | inl n =>
    dsimp only [OracleComp.sumHandler, StateT.lift] at ha
    supp_cases ha
    exact hc
  | inr req =>
    exact (RandomOracle.memoize_invariant _ (fun _ w => w.length ≤ M) req c hc (hdist req) _ ha).2

private abbrev SimCoins : Type := ℕ × ℕ × List Bool

private abbrev encSimCoins : SimCoins ↪ List Bool :=
  encProd encNat (encProd encNat encBits)

private noncomputable def twoStageChooseStep (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F)
    (p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins) :
    ProbComp (SigncryptChoice × SimCache) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (memoize (simWordReply F msgLen p.1.1 p.1.2.1)))
    (A.choose p.1.1 ⟨p.1.2.1, simPubKeyWord F v p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1,
      p.1.2.2.2⟩)).run []

private noncomputable def twoStageGuessRaw (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F)
    (p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins)
    (st : List Bool) (cache : SimCache) : ProbComp SimCache :=
  Prod.snd <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (memoize (simWordReply F msgLen p.1.1 p.1.2.1)))
    (A.guess ⟨p.1.1, ⟨p.1.2.1, simPubKeyWord F v p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1,
      p.1.2.2.2⟩, ⟨p.2.2.2, p.2.2.1, p.2.1⟩, st⟩)).run cache

private noncomputable def twoStageGuessStep (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F)
    (p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins) (bc : SigncryptChoice × SimCache) :
    ProbComp SimCache :=
  twoStageGuessRaw F v msgLen A p bc.1.state
    (bc.2.filter fun e => decide (e.2.length ≤ msgLen p.1.1 + (encNat (F.order p.1.2.1)).length))

private theorem eval_twoStageStep_eq (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F)
    (p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins) :
    ProbComp.eval (twoStageChooseStep F v msgLen A p >>= twoStageGuessStep F v msgLen A p) =
      ProbComp.eval (signcryptTwoStageSim F v msgLen A p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
        p.2.1 p.2.2.1 p.2.2.2) := by
  rw [twoStageChooseStep, signcryptTwoStageSim, ProbComp.eval_bind, ProbComp.eval_bind]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨choice, cache₁⟩ hmem => ?_
  have hrun : (choice, cache₁) ∈ (ProbOracleComp.runWith
      (memoize fun r => ProbComp.eval (simWordReply F msgLen p.1.1 p.1.2.1 r))
      (A.choose p.1.1 ⟨p.1.2.1, simPubKeyWord F v p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1,
        p.1.2.2.2⟩) []).support := by
    simpa only [ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_memoize] using hmem
  have hlen : ∀ e ∈ cache₁,
      e.2.length ≤ msgLen p.1.1 + (encNat (F.order p.1.2.1)).length :=
    mem_support_memoize_invariant_len _ _ (fun _ _ hw => simWordReply_length_le _ _ _ _ _ hw) _ _
      (fun _ h => absurd h List.not_mem_nil) hrun
  have hfilt : cache₁.filter (fun e =>
      decide (e.2.length ≤ msgLen p.1.1 + (encNat (F.order p.1.2.1)).length)) = cache₁ :=
    List.filter_eq_self.mpr fun e he => decide_eq_true (hlen e he)
  change ProbComp.eval (twoStageGuessRaw F v msgLen A p choice.state _) =
    ProbComp.eval (twoStageGuessRaw F v msgLen A p choice.state cache₁)
  exact congrArg (fun c => ProbComp.eval (twoStageGuessRaw F v msgLen A p choice.state c)) hfilt

private theorem isPPTOn_signcryptTwoStageSim (F : PrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} {A : WordSigncryptAdversary F}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) (hA : A.IsPPT) :
    IsPPTOn (encProd F.encWordCDHInput encSimCoins) encSimCache
      (fun p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins =>
        signcryptTwoStageSim F v msgLen A p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
          p.2.1 p.2.2.1 p.2.2.2) := by
  have h1 : IsPPTOn (encProd F.encWordCDHInput encSimCoins)
      (encProd encSigncryptChoice encSimCache) (twoStageChooseStep F v msgLen A) :=
    ((isPPTOn_chooseStage F hmsgLen hA.1).preprocess
      (input := encProd F.encWordCDHInput encSimCoins)
      (prepare := fun p : (ℕ × F.Desc × List Bool × List Bool) × SimCoins =>
        (p.1.1, (⟨p.1.2.1, simPubKeyWord F v p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1, p.1.2.2.2⟩ :
          SigncryptPublicKeys F))) (by realize_ppt)).congr fun _ => rfl
  have h2 : IsPPTOn
      (encProd (encProd F.encWordCDHInput encSimCoins) (encProd encSigncryptChoice encSimCache))
      encSimCache (fun q => twoStageGuessStep F v msgLen A q.1 q.2) :=
    (((isPPTOn_guessStage F hmsgLen hA.2).preprocess
      (input := encProd (encProd F.encWordCDHInput encSimCoins)
        (encProd encSigncryptChoice encSimCache))
      (prepare := fun q : ((ℕ × F.Desc × List Bool × List Bool) × SimCoins) ×
          (SigncryptChoice × SimCache) =>
        (⟨q.1.1.1, ⟨q.1.1.2.1, simPubKeyWord F v q.1.1.2.1 q.1.1.2.2.1 q.1.2.1 q.1.2.2.1,
            q.1.1.2.2.2⟩,
          ⟨q.1.2.2.2, q.1.2.2.1, q.1.2.1⟩, q.2.1.state⟩, q.2.2))
      (by realize_ppt)).map
      (ComputableInPolyTime.snd _ _)).congr fun _ => rfl
  exact (h1.bind_with h2).congr (eval_twoStageStep_eq F v msgLen A)

/-- `signcryptToWordCDHAdversary` is a uniform strict-PPT word-level CDH adversary whenever
`msgLen` is computable in unary polynomial time and `A` is uniform strict oracle PPT. -/
theorem isPPT_signcryptToWordCDHAdversary (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {A : WordSigncryptAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun x => signcryptToWordCDHAdversary F v msgLen A x.1 x.2) := by
  have htwo := isPPTOn_signcryptTwoStageSim F.toPrimeOrderGroupFamily v hmsgLen hA
  unfold signcryptToWordCDHAdversary
  realize_ppt

/-- `signcryptToCDHAdversary` is a uniform strict-PPT CDH adversary whenever `msgLen` is computable
in unary polynomial time and `A` is uniform strict oracle PPT. -/
theorem isPPT_signcryptToCDHAdversary (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    {msgLen : ℕ → ℕ} (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {A : WordSigncryptAdversary F.toPrimeOrderGroupFamily} (hA : A.IsPPT) :
    PrimeOrderGroupFamily.CDHAdversary.IsPPT (signcryptToCDHAdversary F v msgLen A) :=
  F.isPPT_wordToTypedCDHAdversary (isPPT_signcryptToWordCDHAdversary F v hmsgLen hA)

/-! ### 3. Algebraic key simulation and concrete CDH reduction bound -/

private def signcryptScalarZMod (v : Variant) {q : ℕ} (k r xA : ZMod q) : ZMod q :=
  match v with
  | .sdss1 => k * (r + xA)⁻¹
  | .sdss2 => k * (1 + xA * r)⁻¹

private theorem signcryptScalar_eq_zmod_val (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) (k r xA : ℕ) :
    signcryptScalar F v d k r xA =
      (signcryptScalarZMod v (k : ZMod (F.order d)) (r : ZMod (F.order d))
        (xA : ZMod (F.order d))).val := by
  have hcast := congrArg ZMod.val (signcryptScalar_cast_eq F v d k r xA)
  rw [ZMod.val_natCast_of_lt (signcryptScalar_lt F v d k r xA)] at hcast
  exact hcast

private def simZModSecret (v : Variant) {q : ℕ} (a s r : ZMod q) : ZMod q :=
  match v with
  | .sdss1 => s⁻¹ * a - r
  | .sdss2 => r⁻¹ * (s⁻¹ * a - 1)

private theorem simPubKeyWord_encode (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (a s r : ZMod (F.order d)) (hs : s ≠ 0) (hr : v = .sdss1 ∨ r ≠ 0) :
    simPubKeyWord F v d (F.encode d (a • F.generator d)) s.val r.val =
      F.encode d (simZModSecret v a s r • F.generator d) := by
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let invOf : ∀ x : ZMod (F.order d), x ≠ 0 →
      ((BinaryGcd.modInv x.val (F.order d) : ℕ) : ZMod (F.order d)) = x⁻¹ := fun x hx => by
    have hxPos : 1 ≤ x.val := Nat.pos_of_ne_zero fun h =>
      hx (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])
    simpa [ZMod.natCast_zmod_val] using
      BinaryGcd.natCast_modInv_eq_inv_of_prime hPrime.out hxPos (ZMod.val_lt x)
  have hsInv := invOf s hs
  cases v
  · simp only [simPubKeyWord, Nat.mod_eq_of_lt (ZMod.val_lt s),
      Nat.mod_eq_of_lt (ZMod.val_lt r), F.smul_encode, hsInv, ZMod.natCast_zmod_val,
      F.wordSub_encode, simZModSecret, smul_smul, sub_smul]
  · have hrInv := invOf r (hr.resolve_left (by decide))
    simp only [simPubKeyWord, Nat.mod_eq_of_lt (ZMod.val_lt s),
      Nat.mod_eq_of_lt (ZMod.val_lt r), F.smul_encode, hsInv, hrInv, F.wordSub_encode,
      simZModSecret]
    rw [smul_smul]
    congr 1
    calc r⁻¹ • ((s⁻¹ * a) • F.generator d - F.generator d)
        = r⁻¹ • ((s⁻¹ * a) • F.generator d - (1 : ZMod (F.order d)) • F.generator d) := by
            rw [one_smul]
      _ = r⁻¹ • ((s⁻¹ * a - 1) • F.generator d) := by rw [← sub_smul]
      _ = (r⁻¹ * (s⁻¹ * a - 1)) • F.generator d := by rw [smul_smul]

private theorem exists_simPubKeyWord_encode (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (u : F.Carrier d) (sStar rStar : ℕ) :
    ∃ yA : F.Carrier d, simPubKeyWord F v d (F.encode d u) sStar rStar = F.encode d yA := by
  cases v
  · exact ⟨_, by simp only [simPubKeyWord, F.smul_encode, F.wordSub_encode]; rfl⟩
  · exact ⟨_, by simp only [simPubKeyWord, F.smul_encode, F.wordSub_encode]; rfl⟩

private def RealGood (v : Variant) {q : ℕ} (t : ZMod q × ZMod q × ZMod q) : Prop :=
  t.2.1 ≠ 0 ∧ match v with
  | .sdss1 => t.2.2 + t.1 ≠ 0
  | .sdss2 => 1 + t.1 * t.2.2 ≠ 0 ∧ t.2.2 ≠ 0

private def realToSim (v : Variant) {q : ℕ} (t : ZMod q × ZMod q × ZMod q) :
    ZMod q × ZMod q × ZMod q :=
  (t.2.1, signcryptScalarZMod v t.2.1 t.2.2 t.1, t.2.2)

private def simToReal (v : Variant) {q : ℕ} (t : ZMod q × ZMod q × ZMod q) :
    ZMod q × ZMod q × ZMod q :=
  (simZModSecret v t.1 t.2.1 t.2.2, t.1, t.2.2)

private theorem simToReal_realToSim (v : Variant) {q : ℕ} [Fact q.Prime]
    {t : ZMod q × ZMod q × ZMod q} (ht : RealGood v t) : simToReal v (realToSim v t) = t := by
  rcases t with ⟨α, κ, r⟩
  rcases ht with ⟨hκ, hden⟩
  cases v <;> simp only [realToSim, simToReal, signcryptScalarZMod, simZModSecret]
  · have hinv : (κ * (r + α)⁻¹)⁻¹ * κ = r + α := by
      rw [mul_inv, inv_inv, mul_assoc, mul_comm _ κ, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
    rw [hinv]
    ext <;> ring_nf
  · have hinv : (κ * (1 + α * r)⁻¹)⁻¹ * κ = 1 + α * r := by
      rw [mul_inv, inv_inv, mul_assoc, mul_comm _ κ, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]
    rw [hinv]
    have hr' : r ≠ 0 := hden.2
    ext <;> try rfl
    calc r⁻¹ * (1 + α * r - 1) = r⁻¹ * (r * α) := by ring_nf
      _ = (r⁻¹ * r) * α := by rw [← mul_assoc]
      _ = α := by rw [inv_mul_cancel₀ hr', one_mul]

private theorem card_filter_triple_le_sq (q : ℕ) [NeZero q] (P : ZMod q × ZMod q × ZMod q → Prop)
    [DecidablePred P] (f : ZMod q × ZMod q → ZMod q × ZMod q × ZMod q)
    (hsub : ∀ t, P t → ∃ p, f p = t) :
    (Finset.univ.filter P).card ≤ q ^ 2 := by
  have hinj : Finset.univ.filter P ⊆ Finset.image f Finset.univ := fun t ht => by
    obtain ⟨p, hp⟩ := hsub t (Finset.mem_filter.mp ht).2
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩
  exact (Finset.card_le_card hinj).trans (Finset.card_image_le.trans (by
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card]; nlinarith))

private instance instDecidablePredRealGood (v : Variant) (q : ℕ) :
    DecidablePred (RealGood v (q := q)) := fun t => by
  cases v <;> unfold RealGood <;> infer_instance

private theorem card_not_realGood_le (v : Variant) (q : ℕ) [Fact q.Prime] :
    (Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q => ¬ RealGood v t).card ≤ 3 * q ^ 2 := by
  classical
  let S1 : Finset (ZMod q × ZMod q × ZMod q) := Finset.univ.filter fun t => t.2.1 = 0
  let S2 : Finset (ZMod q × ZMod q × ZMod q) := match v with
    | .sdss1 => Finset.univ.filter fun t => t.2.2 + t.1 = 0
    | .sdss2 => Finset.univ.filter fun t => 1 + t.1 * t.2.2 = 0 ∨ t.2.2 = 0
  have hsub : Finset.univ.filter (fun t : ZMod q × ZMod q × ZMod q => ¬ RealGood v t) ⊆
      S1 ∪ S2 := by
    intro t ht
    cases v <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and, RealGood, not_and,
      not_ne_iff, Finset.mem_union, S1, S2] at ht ⊢
    · exact or_iff_not_imp_left.mpr ht
    · by_cases hκ : t.2.1 = 0
      · exact Or.inl hκ
      · by_cases h1 : 1 + t.1 * t.2.2 = 0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (ht hκ h1))
  have hS1 : S1.card ≤ q ^ 2 :=
    card_filter_triple_le_sq q _ (fun p => (p.1, 0, p.2)) fun t ht =>
      ⟨(t.1, t.2.2), by ext <;> simp [ht.symm]⟩
  have hS2 : S2.card ≤ 2 * q ^ 2 := by
    cases v
    · refine (card_filter_triple_le_sq q _ (fun p => (p.1, p.2, -p.1)) fun t ht =>
        ⟨(t.1, t.2.1), by ext <;> simp [eq_neg_of_add_eq_zero_left ht]⟩).trans ?_
      omega
    · refine (Finset.card_le_card (show S2 ⊆
          (Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q => 1 + t.1 * t.2.2 = 0) ∪
          (Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q => t.2.2 = 0) from fun t ht => by
        simpa only [S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] using
          ht)).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
        (card_filter_triple_le_sq q _ (fun p => (-p.2⁻¹, p.1, p.2)) fun t ht => by
          have hmul : t.1 * t.2.2 = -1 := eq_neg_of_add_eq_zero_right ht
          have ht2 : t.2.2 ≠ 0 := fun h0 => by
            rw [h0, mul_zero] at hmul
            simp at hmul
          have ht1 : t.1 = -t.2.2⁻¹ := by
            calc t.1 = t.1 * (t.2.2 * t.2.2⁻¹) := by rw [mul_inv_cancel₀ ht2, mul_one]
              _ = (t.1 * t.2.2) * t.2.2⁻¹ := by rw [← mul_assoc]
              _ = -t.2.2⁻¹ := by
                rw [hmul]
                ring
          exact ⟨(t.2.1, t.2.2), by ext <;> simp [ht1]⟩)
        (card_filter_triple_le_sq q _ (fun p => (p.1, p.2, 0)) fun t ht =>
          ⟨(t.1, t.2.1), by ext <;> simp [ht]⟩))) |>.trans (by omega)
  calc _ ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
    _ ≤ S1.card + S2.card := Finset.card_union_le _ _
    _ ≤ q ^ 2 + 2 * q ^ 2 := Nat.add_le_add hS1 hS2
    _ = 3 * q ^ 2 := by ring

private theorem uniform_not_realGood_le (v : Variant) (q : ℕ) [Fact q.Prime] :
    (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q)).toOuterMeasure {t | ¬ RealGood v t} ≤
      (3 : ℝ≥0∞) / q := by
  have hqPos : 0 < q := (Fact.out : q.Prime).pos
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  have hsum : (∑ t : ZMod q × ZMod q × ZMod q,
      {t | ¬ RealGood v t}.indicator (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q)) t) =
      ((Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q => ¬ RealGood v t).card : ℝ≥0∞) /
        (q : ℝ≥0∞) ^ 3 := by
    simp only [Set.indicator, Set.mem_ofPred_eq, PMF.uniformOfFintype_apply, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, Fintype.card_prod, ZMod.card, Nat.cast_mul, ← div_eq_mul_inv]
    congr 1
    ring
  rw [hsum]
  have hle : ((Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q =>
      ¬ RealGood v t).card : ℝ≥0∞) ≤ (3 : ℝ≥0∞) * (q : ℝ≥0∞) ^ 2 := by
    exact_mod_cast card_not_realGood_le v q
  calc ((Finset.univ.filter fun t : ZMod q × ZMod q × ZMod q =>
        ¬ RealGood v t).card : ℝ≥0∞) / (q : ℝ≥0∞) ^ 3
      ≤ ((3 : ℝ≥0∞) * (q : ℝ≥0∞) ^ 2) / (q : ℝ≥0∞) ^ 3 := ENNReal.div_le_div_right hle _
    _ = (3 : ℝ≥0∞) / q := by
        have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hqPos.ne'
        have hqTop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
        rw [show (q : ℝ≥0∞) ^ 3 = q * q ^ 2 by ring,
          ENNReal.mul_div_mul_right _ _ (pow_ne_zero 2 hq0) (ENNReal.pow_ne_top hqTop)]

private def realTupleOfZMod (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (t : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))
    (β : ZMod (F.order d)) :
    F.Carrier d × F.Carrier d × F.Carrier d × ℕ × ℕ :=
  (t.1 • F.generator d, β • F.generator d, (t.2.1 * β) • F.generator d,
    (signcryptScalarZMod v t.2.1 t.2.2 t.1).val, t.2.2.val)

private def simTupleOfZMod (F : PrimeOrderGroupFamily) (v : Variant) (d : F.Desc)
    (t : ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))
    (β : ZMod (F.order d)) :
    F.Carrier d × F.Carrier d × F.Carrier d × ℕ × ℕ :=
  (simZModSecret v t.1 t.2.1 t.2.2 • F.generator d, β • F.generator d,
    (t.1 * β) • F.generator d, t.2.1.val, t.2.2.val)

private theorem closeTo_realTuple_simTuple (F : PrimeOrderGroupFamily) (v : Variant)
    (d : F.Desc) (β : ZMod (F.order d)) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        (fun t => realTupleOfZMod F v d t β))
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).map
        (fun t => simTupleOfZMod F v d t β))
      ((3 : ℝ≥0∞) / F.order d) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine (closeTo_map_uniform_of_bijOn_good (RealGood v) (realToSim v)
    (fun t => realTupleOfZMod F v d t β) (fun t => simTupleOfZMod F v d t β)
    (fun t₁ ht₁ t₂ ht₂ heq => by
      simpa [simToReal_realToSim v ht₁, simToReal_realToSim v ht₂] using
        congrArg (simToReal v) heq)
    fun t ht => ?_).mono
      (uniform_not_realGood_le v (F.order d))
  rcases t with ⟨α, κ, r⟩
  have hleft : simZModSecret v κ (signcryptScalarZMod v κ r α) r = α := by
    have h := congrArg Prod.fst (simToReal_realToSim v ht)
    simpa [realToSim, simToReal] using h
  simp only [realTupleOfZMod, simTupleOfZMod, realToSim, hleft]

/-! #### Lazy ROM closeness and `IdenticalUntilBad` cache-hit reduction -/

private abbrev ROCache : Type :=
  RandomOracle.Cache (fun _ : SigncryptOp × List Bool => List Bool)

private def CacheHitK (F : PrimeOrderGroupFamily) (d : F.Desc) (K : F.Carrier d)
    (c : ROCache) : Prop :=
  (c (.kdf, F.encode d K)).isSome ∨
    ∃ m, (c (.hash, encSigncryptHashQuery ⟨F.encode d K, m⟩)).isSome

private theorem cacheHitK_update_mono (F : PrimeOrderGroupFamily) (d : F.Desc) (K : F.Carrier d)
    (c : ROCache) (req : SigncryptOp × List Bool) (v : List Bool) (hc : CacheHitK F d K c) :
    CacheHitK F d K (Function.update c req (some v)) := by
  rcases hc with hk | ⟨m, hm⟩
  · left
    by_cases hreq : (.kdf, F.encode d K) = req
    · rw [← hreq, Function.update_self]; rfl
    · rw [Function.update_of_ne hreq]; exact hk
  · right
    refine ⟨m, ?_⟩
    by_cases hreq : (.hash, encSigncryptHashQuery ⟨F.encode d K, m⟩) = req
    · rw [← hreq, Function.update_self]; rfl
    · rw [Function.update_of_ne hreq]; exact hm

private theorem cacheHitK_of_mem_support_answer (F : PrimeOrderGroupFamily) (d : F.Desc)
    (K : F.Carrier d) (dist : SigncryptOp × List Bool → PMF (List Bool))
    (req : SigncryptOp × List Bool) (c c' : ROCache) (res : List Bool)
    (hres : (res, c') ∈ (RandomOracle.answer dist req c).support) (hc : CacheHitK F d K c) :
    CacheHitK F d K c' := by
  cases hcur : c req with
  | none =>
    rw [RandomOracle.answer_of_none _ _ _ hcur, PMF.mem_support_map_iff] at hres
    rcases hres with ⟨val, _, h⟩
    cases h
    exact cacheHitK_update_mono F d K c req res hc
  | some v =>
    rw [RandomOracle.answer_of_some _ _ _ _ hcur, PMF.mem_support_pure_iff] at hres
    cases hres
    exact hc

private theorem cacheHitK_runWith_answer_mono (F : PrimeOrderGroupFamily) (d : F.Desc)
    (K : F.Carrier d) (dist : SigncryptOp × List Bool → PMF (List Bool)) {α : Type}
    (prog : FunctionOracleComp SigncryptOp α) (c c' : ROCache) (a : α)
    (hmem : (a, c') ∈ (ProbOracleComp.runWith (RandomOracle.answer dist) prog c).support)
    (hc : CacheHitK F d K c) :
    CacheHitK F d K c' := by
  rw [ProbOracleComp.runWith_eq_run_interpret] at hmem
  refine OracleComp.run_interpret_invariant _ (CacheHitK F d K) (fun q s hs x s' hq => ?_)
    prog c hc a c' hmem
  cases q with
  | inl m =>
    dsimp only [OracleComp.sumHandler, StateT.lift] at hq
    supp_cases hq
    exact hs
  | inr req =>
    exact cacheHitK_of_mem_support_answer F d K dist req s s' x hq hs

private theorem closeTo_simWordReply_romDist (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (req : SigncryptOp × List Bool) :
    CloseTo (ProbComp.eval (simWordReply F msgLen n d req)) (romDist F msgLen n d req)
      (1 / 2 ^ n) := by
  rcases req with ⟨_ | _, word⟩
  · simp only [simWordReply, BitString.eval_sampleList, romDist]
    exact (CloseTo.refl _).mono zero_le
  · simp only [simWordReply, ProbComp.eval_map, romDist]
    have hEq : (ProbComp.eval (F.sampleExp n d)).map encNat =
        ((ProbComp.eval (F.sampleExp n d)).map (fun k : ℕ => (k : ZMod (F.order d)))).map
          (fun r : ZMod (F.order d) => encNat r.val) := by
      rw [PMF.map_comp]
      refine PMF.map_congr_on_support _ _ _ fun k hk => ?_
      simp [ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hk)]
    rw [hEq]
    exact ((F.closeTo_uniform_sampleExp n d).symm.map _).mono (by simp)

private theorem closeTo_answer_simWordReply_romDist (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (req : SigncryptOp × List Bool) (c : ROCache) :
    CloseTo (RandomOracle.answer (fun r => ProbComp.eval (simWordReply F msgLen n d r)) req c)
      (RandomOracle.answer (romDist F msgLen n d) req c) (1 / 2 ^ n) := by
  cases hc : c req with
  | some v =>
    rw [RandomOracle.answer_of_some _ _ _ _ hc, RandomOracle.answer_of_some _ _ _ _ hc]
    exact (CloseTo.refl _).mono zero_le
  | none =>
    rw [RandomOracle.answer_of_none _ _ _ hc, RandomOracle.answer_of_none _ _ _ hc]
    exact (closeTo_simWordReply_romDist F msgLen n d req).map _

private noncomputable def seedCache (kKey hKey : SigncryptOp × List Bool)
    (pad rEnc : List Bool) (c : ROCache) : ROCache :=
  Function.update (Function.update c kKey (some pad)) hKey (some rEnc)

private noncomputable def seededAnswer (kKey hKey : SigncryptOp × List Bool)
    (pad rEnc : List Bool) (dist : SigncryptOp × List Bool → PMF (List Bool))
    (req : SigncryptOp × List Bool) : StateT ROCache PMF (List Bool) := fun c =>
  if req = kKey then
    match c req with
    | some v => PMF.pure (v, c)
    | none => PMF.pure (pad, Function.update c req (some pad))
  else if req = hKey then
    match c req with
    | some v => PMF.pure (v, c)
    | none => PMF.pure (rEnc, Function.update c req (some rEnc))
  else
    RandomOracle.answer dist req c

private def seedCacheInv (kKey hKey : SigncryptOp × List Bool)
    (pad rEnc : List Bool) (s : ROCache) : Prop :=
  (s kKey = none ∨ s kKey = some pad) ∧ (s hKey = none ∨ s hKey = some rEnc)

private theorem seededAnswer_preserve (kKey hKey : SigncryptOp × List Bool)
    (hne : kKey ≠ hKey) (pad rEnc : List Bool)
    (dist : SigncryptOp × List Bool → PMF (List Bool)) (req : SigncryptOp × List Bool)
    (s : ROCache) (hs : seedCacheInv kKey hKey pad rEnc s) (a : List Bool) (s' : ROCache)
    (hres : (a, s') ∈ (seededAnswer kKey hKey pad rEnc dist req s).support) :
    seedCacheInv kKey hKey pad rEnc s' := by
  rcases hs with ⟨hsK, hsH⟩
  dsimp only [seededAnswer] at hres
  split_ifs at hres with hqk hqh
  · cases hsk : s req with
    | none =>
      rw [hqk] at hsk
      rw [hqk, hsk] at hres
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hres
      rw [hres.2]
      exact ⟨Or.inr (by simp), by simpa [Function.update, hqk, hne.symm] using hsH⟩
    | some v =>
      rw [hsk] at hres
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hres
      rw [hres.2]
      exact ⟨hsK, hsH⟩
  · cases hsh : s req with
    | none =>
      rw [hqh] at hsh
      rw [hqh, hsh] at hres
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hres
      rw [hres.2]
      exact ⟨by simpa [Function.update, hqh, hne] using hsK, Or.inr (by simp)⟩
    | some v =>
      rw [hsh] at hres
      simp only [PMF.mem_support_pure_iff, Prod.mk.injEq] at hres
      rw [hres.2]
      exact ⟨hsK, hsH⟩
  · cases hcur : s req
    · rw [RandomOracle.answer_of_none _ _ _ hcur, PMF.mem_support_map_iff] at hres
      rcases hres with ⟨_, _, h⟩
      rw [← (Prod.mk.injEq _ _ _ _).mp h |>.2]
      exact ⟨by simpa [Function.update, Ne.symm hqk] using hsK,
        by simpa [Function.update, Ne.symm hqh] using hsH⟩
    · rw [RandomOracle.answer_of_some _ _ _ _ hcur, PMF.mem_support_pure_iff,
        Prod.mk.injEq] at hres
      rw [hres.2]
      exact ⟨hsK, hsH⟩

private theorem seededAnswer_step (kKey hKey : SigncryptOp × List Bool)
    (hne : kKey ≠ hKey) (pad rEnc : List Bool)
    (dist : SigncryptOp × List Bool → PMF (List Bool)) (req : SigncryptOp × List Bool)
    (s : ROCache) (hs : seedCacheInv kKey hKey pad rEnc s) :
    (seededAnswer kKey hKey pad rEnc dist req s).map
        (fun x => (x.1, seedCache kKey hKey pad rEnc x.2)) =
      RandomOracle.answer dist req (seedCache kKey hKey pad rEnc s) := by
  rcases hs with ⟨hsK, hsH⟩
  dsimp only [seededAnswer]
  split_ifs with hqk hqh
  · have hseed : seedCache kKey hKey pad rEnc s req = some pad := by
      simp [seedCache, Function.update, hqk, hne]
    rw [RandomOracle.answer_of_some _ _ _ _ hseed]
    cases hsk : s req with
    | some v =>
      rw [hqk] at hsk
      have hv : v = pad := by simpa [hsk] using hsK
      subst hv
      simp
    | none =>
      have hupd : seedCache kKey hKey pad rEnc (Function.update s req (some pad)) =
          seedCache kKey hKey pad rEnc s := by
        funext q
        simp only [seedCache, Function.update]
        split_ifs <;> simp_all
      simp [hupd]
  · have hseed : seedCache kKey hKey pad rEnc s req = some rEnc := by
      simp [seedCache, Function.update, hqh]
    rw [RandomOracle.answer_of_some _ _ _ _ hseed]
    cases hsh : s req with
    | some v =>
      rw [hqh] at hsh
      have hv : v = rEnc := by simpa [hsh] using hsH
      subst hv
      simp
    | none =>
      have hupd : seedCache kKey hKey pad rEnc (Function.update s req (some rEnc)) =
          seedCache kKey hKey pad rEnc s := by
        funext q
        simp only [seedCache, Function.update]
        split_ifs <;> simp_all
      simp [hupd]
  · rw [seedCache, RandomOracle.answer_update_of_ne dist hqh,
      RandomOracle.answer_update_of_ne dist hqk, PMF.map_comp]
    rfl

private theorem run_interpret_seedCache_eq_seededAnswer (kKey hKey : SigncryptOp × List Bool)
    (hne : kKey ≠ hKey) (pad rEnc : List Bool)
    (dist : SigncryptOp × List Bool → PMF (List Bool)) {α : Type}
    (prog : FunctionOracleComp SigncryptOp α) (c : ROCache)
    (hcK : c kKey = none ∨ c kKey = some pad) (hcH : c hKey = none ∨ c hKey = some rEnc) :
    ((ProbOracleComp.runWith (RandomOracle.answer dist) prog
        (seedCache kKey hKey pad rEnc c)).bind fun x => PMF.pure x.1) =
      ((ProbOracleComp.runWith (seededAnswer kKey hKey pad rEnc dist) prog c).bind
        fun x => PMF.pure x.1) := by
  have hmap := (ProbOracleComp.runWith_map_state_of_invariant
    (seededAnswer kKey hKey pad rEnc dist) (RandomOracle.answer dist)
    (seedCache kKey hKey pad rEnc) (seedCacheInv kKey hKey pad rEnc)
    (seededAnswer_preserve kKey hKey hne pad rEnc dist)
    (seededAnswer_step kKey hKey hne pad rEnc dist) prog c ⟨hcK, hcH⟩).symm
  have hbind := congrArg (·.bind fun x : α × ROCache => PMF.pure x.1) hmap
  simpa [PMF.bind_map, Function.comp_def] using hbind

private theorem answer_eq_zero_of_hit_update {F : PrimeOrderGroupFamily} {d : F.Desc}
    {K : F.Carrier d} {s s' : ROCache} (hs' : ¬ CacheHitK F d K s')
    {key : SigncryptOp × List Bool} {val : List Bool}
    (dist : SigncryptOp × List Bool → PMF (List Bool)) (hsnone : s key = none)
    (hhit : ∀ v, CacheHitK F d K (Function.update s key (some v)))
    (a : List Bool) :
    (PMF.pure (val, Function.update s key (some val))) (a, s') =
      RandomOracle.answer dist key s (a, s') := by
  rw [RandomOracle.answer_of_none _ _ _ hsnone]
  have hL : (PMF.pure (val, Function.update s key (some val))) (a, s') = 0 := by
    rw [PMF.apply_eq_zero_iff]; intro hmem
    rw [PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    exact hs' (hmem.2 ▸ hhit val)
  have hR : (PMF.map (fun v => (v, Function.update s key (some v))) (dist key)) (a, s') = 0 := by
    rw [PMF.apply_eq_zero_iff]; intro hmem
    rw [PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨v, _, h⟩
    have h2 : Function.update s key (some v) = s' := (Prod.mk.injEq _ _ _ _).mp h |>.2
    exact hs' (h2 ▸ hhit v)
  exact hL.trans hR.symm

private theorem identicalUntilBad_seededAnswer (F : PrimeOrderGroupFamily) (d : F.Desc)
    (K : F.Carrier d) (mBit pad rEnc : List Bool)
    (dist : SigncryptOp × List Bool → PMF (List Bool)) :
    OracleComp.IdenticalUntilBad
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
        (seededAnswer (.kdf, F.encode d K)
          (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩) pad rEnc dist))
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
        (RandomOracle.answer dist))
      (CacheHitK F d K) := by
  let kKey : SigncryptOp × List Bool := (.kdf, F.encode d K)
  let hKey : SigncryptOp × List Bool := (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩)
  refine ⟨fun q s hs a s' hs' => ?_, fun q s hs x hx => ?_, fun q s hs x hx => ?_⟩
  · rcases q with m | req
    · rfl
    · dsimp only [OracleComp.sumHandler]
      rw [seededAnswer]
      split_ifs with hqk hqh
      · obtain rfl : req = kKey := hqk
        have hnone : s kKey = none := Option.isNone_iff_eq_none.mp
          (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr fun h => hs (Or.inl h)))
        rw [hnone]
        exact answer_eq_zero_of_hit_update hs' dist hnone (fun v => Or.inl (by simp [kKey])) a
      · obtain rfl : req = hKey := hqh
        have hnone : s hKey = none := Option.isNone_iff_eq_none.mp
          (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr fun h => hs (Or.inr ⟨mBit, h⟩)))
        rw [hnone]
        exact answer_eq_zero_of_hit_update hs' dist hnone
          (fun v => Or.inr ⟨mBit, by simp [hKey]⟩) a
      · rfl
  · rcases q with m | req
    · dsimp only [OracleComp.sumHandler, StateT.lift] at hx
      supp_cases hx
      exact hs
    · dsimp only [OracleComp.sumHandler] at hx
      rw [seededAnswer] at hx
      split_ifs at hx with hqk hqh
      · subst hqk
        cases hsr : s kKey <;> rw [hsr, PMF.mem_support_pure_iff] at hx <;> cases hx
        · exact cacheHitK_update_mono F d K s kKey pad hs
        · exact hs
      · subst hqh
        cases hsr : s hKey <;> rw [hsr, PMF.mem_support_pure_iff] at hx <;> cases hx
        · exact cacheHitK_update_mono F d K s hKey rEnc hs
        · exact hs
      · exact cacheHitK_of_mem_support_answer F d K dist req s x.2 x.1 hx hs
  · rcases q with m | req
    · dsimp only [OracleComp.sumHandler, StateT.lift] at hx
      supp_cases hx
      exact hs
    · exact cacheHitK_of_mem_support_answer F d K dist req s x.2 x.1 hx hs

/-! #### Challenge oracle evaluation, game hops, and CDH extraction -/

private theorem runWith_signcryptOracleWithNonce_eq (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (n : ℕ) (d : F.Desc) (α β κ : ZMod (F.order d))
    (mBit : List Bool) (cache₁ : ROCache)
    (hmiss : ¬ CacheHitK F d ((κ * β) • F.generator d) cache₁) :
    ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
        (signcryptOracleWithNonce F v msgLen n d (F.encode d (β • F.generator d)) α.val mBit κ.val)
        cache₁ =
      (BitString.uniformList (msgLen n)).bind fun pad =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun r =>
          ({ ct := BitString.listXor (msgLen n) [mBit, pad], r := r.val,
              s := (signcryptScalarZMod v κ r α).val },
            seedCache (.kdf, F.encode d ((κ * β) • F.generator d))
              (.hash, encSigncryptHashQuery ⟨F.encode d ((κ * β) • F.generator d), mBit⟩)
              pad (encNat r.val) cache₁) := by
  let K := (κ * β) • F.generator d
  let kKey : SigncryptOp × List Bool := (.kdf, F.encode d K)
  let hKey : SigncryptOp × List Bool := (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩)
  have hshared : F.smul (d, κ.val, F.encode d (β • F.generator d)) = F.encode d K := by
    rw [F.smul_encode, ZMod.natCast_zmod_val, smul_smul]
  have hcK : cache₁ kKey = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp
      (Bool.eq_false_iff.mpr fun hsome => hmiss (Or.inl hsome)))
  have hcH : cache₁ hKey = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp
      (Bool.eq_false_iff.mpr fun hsome => hmiss (Or.inr ⟨mBit, hsome⟩)))
  have hne : hKey ≠ kKey := by simp [kKey, hKey]
  rw [signcryptOracleWithNonce]
  simp only [hshared, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  rw [RandomOracle.answer_of_none _ _ _ hcK]
  dsimp only [kKey, romDist]
  rw [BitString.eval_sampleList, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun pad hpad => ?_
  have hlen : pad.length = msgLen n := BitString.length_of_mem_support_uniformList hpad
  have hcH' : Function.update cache₁ kKey (some pad) hKey = none := by
    rw [Function.update_of_ne hne]; exact hcH
  dsimp only [Function.comp_def]
  unfold Prod.map
  dsimp only
  simp only [id_eq]
  rw [List.take_of_length_le hlen.le]
  dsimp only [hKey] at hcH'
  rw [RandomOracle.answer_of_none _ _ _ hcH']
  dsimp only [hKey, romDist]
  rw [PMF.bind_map, PMF.bind_map]
  simp only [PMF.map, Function.comp_def, PMF.pure_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  have hrlen : (encNat r.val).length ≤ (encNat (F.order d)).length :=
    Turing.MultiTapeTM.length_encNat_mono (ZMod.val_lt r).le
  rw [List.take_of_length_le hrlen, ofBits_encNat, signcryptWithCoinsDet.eq_1,
    Nat.mod_eq_of_lt (ZMod.val_lt r), signcryptScalar_eq_zmod_val]
  congr 1
  simp only [ZMod.natCast_zmod_val, seedCache, kKey, K]

private noncomputable def signcryptROMGameD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc) : Game := do
  let kpA ← ProbComp.eval (signcryptKeyGenProb F n d)
  let kpB ← ProbComp.eval (signcryptKeyGenProb F n d)
  let pks : SigncryptPublicKeys F := ⟨d, kpA.publicKey, kpB.publicKey⟩
  let dist := romDist F msgLen n d
  let (choice, cache₁) ←
    ProbOracleComp.runWith (RandomOracle.answer dist) (A.choose n pks) (fun _ => none)
  if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
    let mBit := if bit then choice.rightMessage else choice.leftMessage
    let (cStar, cache₂) ←
      ProbOracleComp.runWith (RandomOracle.answer dist)
        (signcryptOracleProb F v msgLen n d kpB.publicKey kpA.secretKey mBit) cache₁
    let (guessBit, _) ←
      ProbOracleComp.runWith (RandomOracle.answer dist)
        (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂
    return guessBit
  else
    PMF.pure false

private noncomputable def realZModAfterK (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc)
    (α β κ : ZMod (F.order d)) : Game := do
  let yAWord := F.encode d (α • F.generator d)
  let yBWord := F.encode d (β • F.generator d)
  let pks : SigncryptPublicKeys F := ⟨d, yAWord, yBWord⟩
  let dist := romDist F msgLen n d
  let (choice, cache₁) ←
    ProbOracleComp.runWith (RandomOracle.answer dist) (A.choose n pks) (fun _ => none)
  if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
    let mBit := if bit then choice.rightMessage else choice.leftMessage
    let (cStar, cache₂) ←
      ProbOracleComp.runWith (RandomOracle.answer dist)
        (signcryptOracleWithNonce F v msgLen n d yBWord α.val mBit κ.val) cache₁
    let (guessBit, _) ←
      ProbOracleComp.runWith (RandomOracle.answer dist)
        (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂
    return guessBit
  else
    PMF.pure false

private noncomputable def realZModD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let κ ← PMF.uniformOfFintype (ZMod (F.order d))
  realZModAfterK F v msgLen A bit n d α β κ

private noncomputable def unmaskedRunAfterChoice (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (α κ r : ZMod (F.order d)) (ctStar : List Bool) (pks : SigncryptPublicKeys F)
    (choice : SigncryptChoice) (cache₁ : ROCache) : PMF (Bool × ROCache) :=
  let cStar : SigncryptCiphertext :=
    ⟨ctStar, r.val, (signcryptScalarZMod v κ r α).val⟩
  ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
    (A.guess ⟨n, pks, cStar, choice.state⟩) cache₁

private noncomputable def unmaskedRunWithPost (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (post : ZMod (F.order d) → ZMod (F.order d) → Bool × ROCache → Bool) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let κ ← PMF.uniformOfFintype (ZMod (F.order d))
  let r ← PMF.uniformOfFintype (ZMod (F.order d))
  let ctStar ← BitString.uniformList (msgLen n)
  let pks : SigncryptPublicKeys F :=
    ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
  let (choice, cache₁) ←
    ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
      (A.choose n pks) (fun _ => none)
  if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
    let res ← unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar pks choice cache₁
    return post β κ res
  else
    PMF.pure false

private noncomputable def unmaskedZModD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game :=
  unmaskedRunWithPost F v msgLen A n d fun _ _ res => res.1

open Classical in
private noncomputable def unmaskedCacheHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game :=
  unmaskedRunWithPost F v msgLen A n d fun β κ res =>
    decide (@CacheHitK F d ((κ * β) • F.generator d) res.2)

private theorem advantage_signcryptROMGameD_realZModD_le (F : PrimeOrderGroupFamily)
    (v : Variant) (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool)
    (n : ℕ) (d : F.Desc) :
    Game.advantage (signcryptROMGameD F v msgLen A bit n d)
      (realZModD F v msgLen A bit n d) ≤ (3 : ℝ≥0) / 2 ^ n := by
  let body : ZMod (F.order d) → ZMod (F.order d) → ZMod (F.order d) → Game :=
    fun α β κ => realZModAfterK F v msgLen A bit n d α β κ
  have hreal : signcryptROMGameD F v msgLen A bit n d =
      (ProbComp.eval (F.sampleExp n d)).bind fun xA =>
        (ProbComp.eval (F.sampleExp n d)).bind fun xB =>
          (ProbComp.eval (F.sampleExp n d)).bind fun k =>
            body (xA : ZMod (F.order d)) (xB : ZMod (F.order d)) (k : ZMod (F.order d)) := by
    simp only [signcryptROMGameD, signcryptKeyGenProb, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    refine PMF.bind_congr_on_support _ _ _ fun xA hxA =>
      PMF.bind_congr_on_support _ _ _ fun xB hxB => ?_
    have hltA := F.lt_order_of_mem_support_sampleExp hxA
    have hltB := F.lt_order_of_mem_support_sampleExp hxB
    simp only [F.smul_encode]
    dsimp only [body, realZModAfterK]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    conv_rhs => rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨choice, cache₁⟩ _ => ?_
    by_cases hval : choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
    · simp only [hval, and_self, ↓reduceIte, signcryptOracleProb]
      rw [ProbOracleComp.runWith_bind]
      simp only [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.run_interpret_sample,
        pmf_norm]
      refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
      simp [ZMod.val_natCast_of_lt hltA,
        ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hk)]
    · simp_rw [ite_eq_right_iff.mpr fun h => absurd h hval]
      simp [PMF.bind_const]
  rw [hreal]
  simpa only [realZModD, body, PMF.monad_bind_eq_bind] using
    F.advantage_bind_sampleExp_triple_le n d body

private theorem unmaskedRun_eq_pad_xor (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (α κ : ZMod (F.order d)) (mBit : List Bool)
    (pks : SigncryptPublicKeys F) (choice : SigncryptChoice) (cache₁ : ROCache) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (BitString.uniformList (msgLen n)).bind fun pad =>
          unmaskedRunAfterChoice F v msgLen A n d α κ r
            (BitString.listXor (msgLen n) [mBit, pad]) pks choice cache₁) =
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (BitString.uniformList (msgLen n)).bind fun ctStar =>
          unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar pks choice cache₁) := by
  refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  have hxor : PMF.map (fun pad => BitString.listXor (msgLen n) [mBit, pad])
      (BitString.uniformList (msgLen n)) = BitString.uniformList (msgLen n) := by
    calc PMF.map (fun pad => BitString.listXor (msgLen n) [mBit, pad])
          (BitString.uniformList (msgLen n))
        = PMF.map (fun pad => BitString.listXor (msgLen n) [pad, mBit])
            (BitString.uniformList (msgLen n)) := by
            refine PMF.map_congr_on_support _ _ _ fun pad _ => ?_
            simp [BitString.listXor, Bool.xor_comm]
      _ = BitString.uniformList (msgLen n) := BitString.uniformList_map_listXor (msgLen n) mBit
  conv_rhs => rw [← hxor, PMF.bind_map]
  rfl

open Classical in
private theorem realGuessHitBound_pt (F : PrimeOrderGroupFamily) (d : F.Desc)
    (K : F.Carrier d) (mBit pad rEnc : List Bool) (dist : SigncryptOp × List Bool → PMF (List Bool))
    (prog : FunctionOracleComp SigncryptOp Bool) (cache₁ : ROCache) :
    let seeded := (ProbOracleComp.runWith (seededAnswer (.kdf, F.encode d K)
      (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩) pad rEnc dist) prog cache₁).bind
        fun ⟨gb, _⟩ => PMF.pure gb
    let unmasked := (ProbOracleComp.runWith (RandomOracle.answer dist) prog cache₁).bind
      fun ⟨gb, _⟩ => PMF.pure gb
    let hit := (ProbOracleComp.runWith (RandomOracle.answer dist) prog cache₁).bind
      fun ⟨_, cache₂⟩ => PMF.pure (decide (@CacheHitK F d K cache₂))
    seeded true ≤ unmasked true + hit true ∧ unmasked true ≤ seeded true + hit true := by
  intro seeded unmasked hit
  have hub := identicalUntilBad_seededAnswer F d K mBit pad rEnc dist
  have habs := hub.abs_sub_le prog cache₁ (fun x => PMF.pure x.1) true
  have hbad := hub.bad_eq prog cache₁
  have hhitEq : ((OracleComp.interpret (OracleComp.sumHandler
      (fun m => StateT.lift (ProbComp.unifOracle m))
      (seededAnswer (.kdf, F.encode d K)
        (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩) pad rEnc dist))
      prog).run cache₁).toOuterMeasure {x | CacheHitK F d K x.2} = hit true := by
    rw [hbad, ← ProbOracleComp.runWith_eq_run_interpret]
    exact (PMF.bind_pure_decide_apply_true
      (ProbOracleComp.runWith (RandomOracle.answer dist) prog cache₁)
      (fun x => CacheHitK F d K x.2)).symm
  have hbound : |(seeded true).toReal - (unmasked true).toReal| ≤ (hit true).toReal := by
    rw [← congrArg ENNReal.toReal hhitEq]
    simpa [seeded, unmasked, ProbOracleComp.runWith_eq_run_interpret] using habs
  rw [abs_sub_le_iff] at hbound
  refine ⟨?_, ?_⟩ <;> (ennreal_to_real; linarith)

open Classical in
private theorem realGuessHitBound_of_miss (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (α β κ : ZMod (F.order d)) (mBit : List Bool)
    (pks : SigncryptPublicKeys F) (hpks : pks = ⟨d, F.encode d (α • F.generator d),
      F.encode d (β • F.generator d)⟩)
    (choice : SigncryptChoice) (cache₁ : ROCache)
    (hmiss : ¬ CacheHitK F d ((κ * β) • F.generator d) cache₁) :
    let dist := romDist F msgLen n d
    let realG : Game :=
      (ProbOracleComp.runWith (RandomOracle.answer dist)
        (signcryptOracleWithNonce F v msgLen n d pks.receiverPublicKey α.val mBit κ.val)
        cache₁).bind fun ⟨cStar, cache₂⟩ =>
        (ProbOracleComp.runWith (RandomOracle.answer dist)
          (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂).bind fun ⟨gb, _⟩ => PMF.pure gb
    let unmaskedG : Game :=
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (BitString.uniformList (msgLen n)).bind fun ctStar =>
          (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar pks choice cache₁).bind
            fun ⟨gb, _⟩ => PMF.pure gb
    let hitG : Game :=
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
        (BitString.uniformList (msgLen n)).bind fun ctStar =>
          (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar pks choice cache₁).bind
            fun ⟨_, cache₂⟩ => PMF.pure (decide (@CacheHitK F d ((κ * β) • F.generator d) cache₂))
    realG true ≤ unmaskedG true + hitG true ∧ unmaskedG true ≤ realG true + hitG true := by
  classical
  intro dist realG unmaskedG hitG
  let K := (κ * β) • F.generator d
  let kKey : SigncryptOp × List Bool := (.kdf, F.encode d K)
  let hKey : SigncryptOp × List Bool := (.hash, encSigncryptHashQuery ⟨F.encode d K, mBit⟩)
  have hne : kKey ≠ hKey := by simp [kKey, hKey]
  have hcK : cache₁ kKey = none := Option.isNone_iff_eq_none.mp
    (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr fun hs => hmiss (Or.inl hs)))
  have hcH : cache₁ hKey = none := Option.isNone_iff_eq_none.mp
    (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr fun hs => hmiss (Or.inr ⟨mBit, hs⟩)))
  have hreal : realG = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (BitString.uniformList (msgLen n)).bind fun pad =>
        (ProbOracleComp.runWith (seededAnswer kKey hKey pad (encNat r.val) dist)
          (A.guess ⟨n, pks, ⟨BitString.listXor (msgLen n) [mBit, pad], r.val,
            (signcryptScalarZMod v κ r α).val⟩, choice.state⟩) cache₁).bind
          fun ⟨gb, _⟩ => PMF.pure gb := by
    dsimp [realG]
    rw [hpks, runWith_signcryptOracleWithNonce_eq F v msgLen n d α β κ mBit cache₁ hmiss]
    simp only [PMF.map, Function.comp_def, PMF.pure_bind, PMF.bind_bind]
    rw [PMF.bind_comm (BitString.uniformList (msgLen n))]
    refine PMF.bind_congr_on_support _ _ _ fun r _ =>
      PMF.bind_congr_on_support _ _ _ fun pad _ => ?_
    exact run_interpret_seedCache_eq_seededAnswer kKey hKey hne pad (encNat r.val) dist
      (A.guess _) cache₁ (Or.inl hcK) (Or.inl hcH)
  have hunm : unmaskedG = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (BitString.uniformList (msgLen n)).bind fun pad =>
        (unmaskedRunAfterChoice F v msgLen A n d α κ r
          (BitString.listXor (msgLen n) [mBit, pad]) pks choice cache₁).bind
          fun ⟨gb, _⟩ => PMF.pure gb := by
    dsimp [unmaskedG]
    have h := congrArg (·.bind fun x : Bool × ROCache => PMF.pure x.1)
      (unmaskedRun_eq_pad_xor F v msgLen A n d α κ mBit pks choice cache₁)
    simpa [PMF.bind_bind] using h.symm
  have hhit : hitG = (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (BitString.uniformList (msgLen n)).bind fun pad =>
        (unmaskedRunAfterChoice F v msgLen A n d α κ r
          (BitString.listXor (msgLen n) [mBit, pad]) pks choice cache₁).bind
          fun ⟨_, cache₂⟩ => PMF.pure (decide (CacheHitK F d K cache₂)) := by
    dsimp [hitG]
    have h := congrArg
      (·.bind fun x : Bool × ROCache => PMF.pure (decide (CacheHitK F d K x.2)))
      (unmaskedRun_eq_pad_xor F v msgLen A n d α κ mBit pks choice cache₁)
    simpa [PMF.bind_bind] using h.symm
  rw [hreal, hunm, hhit]
  simp only [PMF.bind_apply]
  constructor <;>
  · conv_rhs => rw [← tsum_add]
    refine tsum_le_tsum fun r => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    conv_rhs => rw [← tsum_add]
    refine tsum_le_tsum fun pad => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have hpt := realGuessHitBound_pt F d K mBit pad (encNat r.val) dist
      (A.guess ⟨n, pks, ⟨BitString.listXor (msgLen n) [mBit, pad], r.val,
        (signcryptScalarZMod v κ r α).val⟩, choice.state⟩) cache₁
    first | exact hpt.1 | exact hpt.2

private noncomputable def unmaskedChooseDist (F : PrimeOrderGroupFamily)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) :
    PMF (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d) × SigncryptChoice × ROCache) :=
  (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun κ =>
        let pks : SigncryptPublicKeys F :=
          ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
        (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
          (A.choose n pks) (fun _ => none)).map fun ⟨ch, c₁⟩ => (α, β, κ, ch, c₁)

private theorem unmaskedRunWithPost_eq_bind_choose (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (post : ZMod (F.order d) → ZMod (F.order d) → Bool × ROCache → Bool) :
    unmaskedRunWithPost F v msgLen A n d post =
      (unmaskedChooseDist F msgLen A n d).bind fun ⟨α, β, κ, choice, cache₁⟩ =>
        if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
            (BitString.uniformList (msgLen n)).bind fun ctStar =>
              (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar
                ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
                choice cache₁).bind fun res => PMF.pure (post β κ res)
        else PMF.pure false := by
  simp only [unmaskedRunWithPost, unmaskedChooseDist, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun α _ =>
    PMF.bind_congr_on_support _ _ _ fun β _ =>
    PMF.bind_congr_on_support _ _ _ fun κ _ => ?_
  let pks : SigncryptPublicKeys F :=
    ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
  trans ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
        (A.choose n pks) (fun _ => none)).bind fun x =>
          (BitString.uniformList (msgLen n)).bind fun ctStar =>
            if x.1.leftMessage.length = msgLen n ∧ x.1.rightMessage.length = msgLen n then
              (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar pks x.1 x.2).bind
                fun y => PMF.pure (post β κ y)
            else PMF.pure false)
  · exact PMF.bind_congr_on_support _ _ _ fun r _ => PMF.bind_comm _ _ _
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨choice, cache₁⟩ _ => ?_
  dsimp only
  by_cases hval : choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
  · simp only [hval, and_self, ↓reduceIte]
    rfl
  · simp_rw [ite_eq_right_iff.mpr fun h => absurd h hval]
    simp only [PMF.bind_const]

private theorem unmaskedZModD_eq_bind_choose (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) :
    unmaskedZModD F v msgLen A n d =
      (unmaskedChooseDist F msgLen A n d).bind fun ⟨α, β, κ, choice, cache₁⟩ =>
        if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
            (BitString.uniformList (msgLen n)).bind fun ctStar =>
              (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar
                ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
                choice cache₁).bind fun ⟨gb, _⟩ => PMF.pure gb
        else PMF.pure false :=
  unmaskedRunWithPost_eq_bind_choose F v msgLen A n d fun _ _ res => res.1

open Classical in
private theorem unmaskedCacheHitD_eq_bind_choose (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) :
    unmaskedCacheHitD F v msgLen A n d =
      (unmaskedChooseDist F msgLen A n d).bind fun ⟨α, β, κ, choice, cache₁⟩ =>
        if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
            (BitString.uniformList (msgLen n)).bind fun ctStar =>
              (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar
                ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
                choice cache₁).bind fun ⟨_, cache₂⟩ =>
                  PMF.pure (decide (@CacheHitK F d ((κ * β) • F.generator d) cache₂))
        else PMF.pure false :=
  unmaskedRunWithPost_eq_bind_choose F v msgLen A n d fun β κ res =>
    decide (@CacheHitK F d ((κ * β) • F.generator d) res.2)

open Classical in
private theorem unmaskedHitAfterChoice_eq_one (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (α β κ : ZMod (F.order d)) (choice : SigncryptChoice) (cache₁ : ROCache)
    (hhit : CacheHitK F d ((κ * β) • F.generator d) cache₁) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      (BitString.uniformList (msgLen n)).bind fun ctStar =>
        (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar
          ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
          choice cache₁).bind fun ⟨_, cache₂⟩ =>
            PMF.pure (decide (@CacheHitK F d ((κ * β) • F.generator d) cache₂))) true = 1 := by
  let pks : SigncryptPublicKeys F :=
    ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
  have hinner : ∀ (r : ZMod (F.order d)) (ctStar : List Bool),
      (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar pks choice cache₁).bind
        (fun x => PMF.pure (decide (@CacheHitK F d ((κ * β) • F.generator d) x.2))) =
        PMF.pure true := fun r ctStar => by
    rw [← PMF.bind_const (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar pks choice cache₁)
      (PMF.pure true)]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨gb, cache₂⟩ hmem => ?_
    simp [cacheHitK_runWith_answer_mono F d ((κ * β) • F.generator d)
      (romDist F msgLen n d) (A.guess _) cache₁ cache₂ gb
      ((PMF.mem_support_iff _ _).mp hmem) hhit]
  dsimp only [pks] at hinner
  simp only [hinner, PMF.bind_const, PMF.pure_apply, ↓reduceIte]

open Classical in
private theorem advantage_realZModD_unmaskedZModD_le (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (bit : Bool) (n : ℕ) (d : F.Desc) :
    Game.advantage (realZModD F v msgLen A bit n d) (unmaskedZModD F v msgLen A n d) ≤
      (unmaskedCacheHitD F v msgLen A n d).succProbability := by
  classical
  have : Nonempty (ZMod (F.order d)) := ⟨0⟩
  have hμ : realZModD F v msgLen A bit n d =
      (unmaskedChooseDist F msgLen A n d).bind fun ⟨α, β, κ, choice, cache₁⟩ =>
        if choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n then
          let mBit := if bit then choice.rightMessage else choice.leftMessage
          let pks : SigncryptPublicKeys F :=
            ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
          (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
            (signcryptOracleWithNonce F v msgLen n d pks.receiverPublicKey α.val mBit κ.val)
            cache₁).bind fun ⟨cStar, cache₂⟩ =>
            (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
              (A.guess ⟨n, pks, cStar, choice.state⟩) cache₂).bind fun ⟨gb, _⟩ => PMF.pure gb
        else PMF.pure false := by
    simp [realZModD, realZModAfterK, unmaskedChooseDist, PMF.bind_bind, PMF.bind_map,
      Function.comp_def]
  rw [hμ, unmaskedZModD_eq_bind_choose, unmaskedCacheHitD_eq_bind_choose]
  refine Game.advantage_bind_le_succProbability_bind (unmaskedChooseDist F msgLen A n d)
    _ _ _ fun ⟨α, β, κ, choice, cache₁⟩ => ?_
  dsimp only
  by_cases hval : choice.leftMessage.length = msgLen n ∧ choice.rightMessage.length = msgLen n
  · simp only [hval, and_self, ↓reduceIte]
    by_cases hhit : CacheHitK F d ((κ * β) • F.generator d) cache₁
    · rw [unmaskedHitAfterChoice_eq_one F v msgLen A n d α β κ choice cache₁ hhit]
      exact ⟨le_trans (PMF.coe_le_one _ _) (le_add_self),
        le_trans (PMF.coe_le_one _ _) (le_add_self)⟩
    · refine realGuessHitBound_of_miss F v msgLen A n d α β κ
        (if bit then choice.rightMessage else choice.leftMessage)
        _ rfl choice cache₁ hhit
  · simp [hval]

open Classical in
private noncomputable def hitGameOfTuple (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (yAWord yBWord : List Bool) (K : F.Carrier d) (sStar rStar : ℕ) : Game := do
  let ctStar ← BitString.uniformList (msgLen n)
  let pks : SigncryptPublicKeys F := ⟨d, yAWord, yBWord⟩
  let (choice, cache₁) ←
    ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
      (A.choose n pks) (fun _ => none)
  let (_, cache₂) ←
    ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
      (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁
  return decide (@CacheHitK F d K cache₂)

open Classical in
private noncomputable def simIdealCacheHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game := do
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let sStar ← PMF.uniformOfFintype (ZMod (F.order d))
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let rStar ← PMF.uniformOfFintype (ZMod (F.order d))
  hitGameOfTuple F msgLen A n d (F.encode d (simZModSecret v a sStar rStar • F.generator d))
    (F.encode d (β • F.generator d)) ((a * β) • F.generator d) sStar.val rStar.val

open Classical in
private noncomputable def simWordZModHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let β ← PMF.uniformOfFintype (ZMod (F.order d))
  let sStar ← PMF.uniformOfFintype (ZMod (F.order d))
  let rStar ← PMF.uniformOfFintype (ZMod (F.order d))
  hitGameOfTuple F msgLen A n d
    (simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar.val rStar.val)
    (F.encode d (β • F.generator d)) ((a * β) • F.generator d) sStar.val rStar.val

private noncomputable def simWordExpCacheD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a b : ZMod (F.order d)) : PMF SimCache := do
  let sStar ← ProbComp.eval (F.sampleExp n d)
  let rStar ← ProbComp.eval (F.sampleExp n d)
  let ctStar ← BitString.uniformList (msgLen n)
  ProbComp.eval (signcryptTwoStageSim F v msgLen A n d
    (F.encode d (a • F.generator d)) (F.encode d (b • F.generator d)) sStar rStar ctStar)

open Classical in
private noncomputable def simWordExpHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let b ← PMF.uniformOfFintype (ZMod (F.order d))
  let cache₂ ← simWordExpCacheD F v msgLen A n d a b
  return decide (@CacheHitK F d ((a * b) • F.generator d) (RandomOracle.ofList cache₂))

private theorem closeTo_apply_true_le {g₁ g₂ : Game} {ε : ℝ≥0∞} (h : CloseTo g₁ g₂ ε) :
    g₁ true ≤ g₂ true + ε := by
  simpa [PMF.toOuterMeasure_apply_singleton] using h {true}

open Classical in
private theorem unmaskedChoice_le_hitGameOfTuple (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (α β κ r : ZMod (F.order d)) :
    ((BitString.uniformList (msgLen n)).bind fun ctStar =>
      (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
        (A.choose n ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩)
        fun _ => none).bind fun x =>
          if x.1.leftMessage.length = msgLen n ∧ x.1.rightMessage.length = msgLen n then
            (unmaskedRunAfterChoice F v msgLen A n d α κ r ctStar
              ⟨d, F.encode d (α • F.generator d), F.encode d (β • F.generator d)⟩
              x.1 x.2).bind fun x' =>
                PMF.pure (decide (CacheHitK F d ((κ * β) • F.generator d) x'.2))
          else PMF.pure false) true ≤
      hitGameOfTuple F msgLen A n d (F.encode d (α • F.generator d))
        (F.encode d (β • F.generator d)) ((κ * β) • F.generator d)
        (signcryptScalarZMod v κ r α).val r.val true := by
  simp only [hitGameOfTuple, unmaskedRunAfterChoice, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]
  conv_rhs => rw [PMF.bind_comm (BitString.uniformList (msgLen n))]
  rw [PMF.bind_comm (BitString.uniformList (msgLen n))]
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun ⟨choice, cache₁⟩ => mul_le_mul_of_nonneg_left ?_ zero_le
  refine tsum_le_tsum fun ctStar => mul_le_mul_of_nonneg_left ?_ zero_le
  split_ifs <;> simp [PMF.pure_apply]

open Classical in
private theorem unmaskedCacheHitD_noGuard_le (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) :
    unmaskedCacheHitD F v msgLen A n d true ≤
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).bind
          fun t =>
            let tup := realTupleOfZMod F v d t β
            hitGameOfTuple F msgLen A n d (F.encode d tup.1) (F.encode d tup.2.1) tup.2.2.1
              tup.2.2.2.1 tup.2.2.2.2) true := by
  have hR :
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).bind
          fun t =>
            let tup := realTupleOfZMod F v d t β
            hitGameOfTuple F msgLen A n d (F.encode d tup.1) (F.encode d tup.2.1) tup.2.2.1
              tup.2.2.2.1 tup.2.2.2.2) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun κ =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
              hitGameOfTuple F msgLen A n d (F.encode d (α • F.generator d))
                (F.encode d (β • F.generator d)) ((κ * β) • F.generator d)
                (signcryptScalarZMod v κ r α).val r.val := by
    refine PMF.bind_congr_on_support _ _ _ fun β _ => ?_
    rw [← PMF.uniformOfFintype_prod]
    simp only [pmf_norm]
    rw [← PMF.uniformOfFintype_prod]
    simp only [pmf_norm]
    rfl
  rw [hR]
  simp only [unmaskedCacheHitD, unmaskedRunWithPost, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure]
  rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun β => mul_le_mul_of_nonneg_left ?_ zero_le
  refine tsum_le_tsum fun α => mul_le_mul_of_nonneg_left ?_ zero_le
  refine tsum_le_tsum fun κ => mul_le_mul_of_nonneg_left ?_ zero_le
  refine tsum_le_tsum fun r => mul_le_mul_of_nonneg_left ?_ zero_le
  exact unmaskedChoice_le_hitGameOfTuple F v msgLen A n d α β κ r

open Classical in
private theorem unmaskedCacheHitD_le_simIdealHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) :
    unmaskedCacheHitD F v msgLen A n d true ≤
      simIdealCacheHitD F v msgLen A n d true + (3 : ℝ≥0∞) / F.order d := by
  have : Nonempty (ZMod (F.order d)) := ⟨0⟩
  have h2 : CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).bind
          fun t =>
            let tup := realTupleOfZMod F v d t β
            hitGameOfTuple F msgLen A n d (F.encode d tup.1) (F.encode d tup.2.1) tup.2.2.1
              tup.2.2.2.1 tup.2.2.2.2)
      (simIdealCacheHitD F v msgLen A n d) ((3 : ℝ≥0∞) / F.order d) := by
    have hstep := CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun β _ =>
      (closeTo_realTuple_simTuple F v d β).bind_left fun tup =>
        hitGameOfTuple F msgLen A n d (F.encode d tup.1) (F.encode d tup.2.1) tup.2.2.1
          tup.2.2.2.1 tup.2.2.2.2
    simp only [PMF.bind_map, Function.comp_def] at hstep
    have hEqR : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d) × ZMod (F.order d))).bind
          fun t =>
            let tup := simTupleOfZMod F v d t β
            hitGameOfTuple F msgLen A n d (F.encode d tup.1) (F.encode d tup.2.1) tup.2.2.1
              tup.2.2.2.1 tup.2.2.2.2) = simIdealCacheHitD F v msgLen A n d := by
      simp only [simIdealCacheHitD, simTupleOfZMod, PMF.monad_bind_eq_bind]
      refine PMF.bind_congr_on_support _ _ _ fun β _ => ?_
      rw [← PMF.uniformOfFintype_prod]
      simp only [pmf_norm]
      rw [← PMF.uniformOfFintype_prod]
      simp only [pmf_norm]
      rw [PMF.bind_comm (PMF.uniformOfFintype (ZMod (F.order d)))]
    simpa [hEqR] using hstep
  exact le_trans (unmaskedCacheHitD_noGuard_le F v msgLen A n d) (closeTo_apply_true_le h2)

open Classical in
private theorem card_bad_simPubKey_le (v : Variant) (q : ℕ) [NeZero q] :
    (Finset.univ.filter fun p : ZMod q × ZMod q => p.1 = 0 ∨ (v = .sdss2 ∧ p.2 = 0)).card ≤
      2 * q := by
  have h1 : (Finset.univ.filter fun p : ZMod q × ZMod q => p.1 = 0).card ≤ q := by
    refine (Finset.card_le_card (show
        (Finset.univ.filter fun p : ZMod q × ZMod q => p.1 = 0) ⊆
        Finset.univ.image (fun y : ZMod q => (0, y)) from fun p hp =>
          Finset.mem_image.mpr
            ⟨p.2, Finset.mem_univ _, Prod.ext (Finset.mem_filter.mp hp).2.symm rfl⟩)).trans
      (Finset.card_image_le.trans (by simp))
  have h2 : (Finset.univ.filter fun p : ZMod q × ZMod q => p.2 = 0).card ≤ q := by
    refine (Finset.card_le_card (show
        (Finset.univ.filter fun p : ZMod q × ZMod q => p.2 = 0) ⊆
        Finset.univ.image (fun x : ZMod q => (x, 0)) from fun p hp =>
          Finset.mem_image.mpr
            ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.mp hp).2.symm⟩)).trans
      (Finset.card_image_le.trans (by simp))
  have hsub : (Finset.univ.filter fun p : ZMod q × ZMod q =>
      p.1 = 0 ∨ (v = .sdss2 ∧ p.2 = 0)) ⊆
      (Finset.univ.filter fun p : ZMod q × ZMod q => p.1 = 0) ∪
      (Finset.univ.filter fun p : ZMod q × ZMod q => p.2 = 0) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hp with h | ⟨_, h⟩ <;> tauto
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

open Classical in
private theorem hitGameOfTuple_sim_closeTo_word (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a β : ZMod (F.order d)) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun p =>
        hitGameOfTuple F msgLen A n d
          (F.encode d (simZModSecret v a p.1 p.2 • F.generator d))
          (F.encode d (β • F.generator d)) ((a * β) • F.generator d) p.1.val p.2.val)
      ((PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun p =>
        hitGameOfTuple F msgLen A n d
          (simPubKeyWord F v d (F.encode d (a • F.generator d)) p.1.val p.2.val)
          (F.encode d (β • F.generator d)) ((a * β) • F.generator d) p.1.val p.2.val)
      ((2 : ℝ≥0∞) / F.order d) := by
  have : Nonempty (ZMod (F.order d)) := ⟨0⟩
  have hPrime : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let bad : Finset (ZMod q × ZMod q) :=
    Finset.univ.filter fun p => p.1 = 0 ∨ (v = .sdss2 ∧ p.2 = 0)
  have hadv := Game.advantage_bind_uniformOfFintype_of_notMem_le bad
    (fun p => hitGameOfTuple F msgLen A n d
      (F.encode d (simZModSecret v a p.1 p.2 • F.generator d))
      (F.encode d (β • F.generator d)) ((a * β) • F.generator d) p.1.val p.2.val)
    (fun p => hitGameOfTuple F msgLen A n d
      (simPubKeyWord F v d (F.encode d (a • F.generator d)) p.1.val p.2.val)
      (F.encode d (β • F.generator d)) ((a * β) • F.generator d) p.1.val p.2.val)
    fun p hp => by
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and] at hp
      have hvr : v = .sdss1 ∨ p.2 ≠ 0 := by
        cases v
        · exact Or.inl rfl
        · exact Or.inr (hp.2 rfl)
      simp only [simPubKeyWord_encode F v d a p.1 p.2 hp.1 hvr]
  refine (Game.closeTo_iff_advantage_le.mpr hadv).mono ?_
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero
  have hqTop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast,
    ENNReal.coe_natCast, Fintype.card_prod, ZMod.card]
  calc ((bad.card : ℝ≥0∞) / ((q * q : ℕ) : ℝ≥0∞))
      ≤ ((2 * q : ℕ) : ℝ≥0∞) / ((q * q : ℕ) : ℝ≥0∞) :=
        ENNReal.div_le_div_right (by exact_mod_cast card_bad_simPubKey_le v q) _
    _ = ((2 : ℝ≥0∞) * q) / (q * q) := by
      push_cast
      rfl
    _ = (2 : ℝ≥0∞) / q := ENNReal.mul_div_mul_right 2 q hq0 hqTop

open Classical in
private theorem simIdealCacheHitD_le_simWordZModHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) :
    simIdealCacheHitD F v msgLen A n d true ≤
      simWordZModHitD F v msgLen A n d true + (2 : ℝ≥0∞) / F.order d := by
  let q := F.order d
  let hitOf : ZMod q → ZMod q → ZMod q → ZMod q → Game :=
    fun β sStar a rStar => hitGameOfTuple F msgLen A n d
      (F.encode d (simZModSecret v a sStar rStar • F.generator d))
      (F.encode d (β • F.generator d)) ((a * β) • F.generator d) sStar.val rStar.val
  have h1 : simIdealCacheHitD F v msgLen A n d =
      (PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          (PMF.uniformOfFintype (ZMod q × ZMod q)).bind fun p =>
            hitOf β p.1 a p.2 := by
    conv_rhs =>
      enter [2, a, 2, β]
      rw [← PMF.uniformOfFintype_prod]
      simp only [pmf_norm]
    simp only [simIdealCacheHitD, PMF.monad_bind_eq_bind]
    have hswap : ∀ β : ZMod q,
        ((PMF.uniformOfFintype (ZMod q)).bind fun sStar =>
          (PMF.uniformOfFintype (ZMod q)).bind fun a =>
            (PMF.uniformOfFintype (ZMod q)).bind fun rStar => hitOf β sStar a rStar) =
          (PMF.uniformOfFintype (ZMod q)).bind fun a =>
            (PMF.uniformOfFintype (ZMod q)).bind fun sStar =>
              (PMF.uniformOfFintype (ZMod q)).bind fun rStar => hitOf β sStar a rStar :=
      fun β => PMF.bind_comm (PMF.uniformOfFintype (ZMod q)) _ _
    exact (PMF.bind_congr_on_support _ _ _ fun β _ => hswap β).trans
      (PMF.bind_comm (PMF.uniformOfFintype (ZMod q)) _ _)
  have h2 : simWordZModHitD F v msgLen A n d =
      (PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          (PMF.uniformOfFintype (ZMod q × ZMod q)).bind fun p =>
            hitGameOfTuple F msgLen A n d
              (simPubKeyWord F v d (F.encode d (a • F.generator d)) p.1.val p.2.val)
              (F.encode d (β • F.generator d)) ((a * β) • F.generator d) p.1.val p.2.val := by
    conv_rhs =>
      enter [2, a, 2, β]
      rw [← PMF.uniformOfFintype_prod]
      simp only [pmf_norm]
    rfl
  have hclose : CloseTo (simIdealCacheHitD F v msgLen A n d)
      (simWordZModHitD F v msgLen A n d) ((2 : ℝ≥0∞) / F.order d) := by
    rw [h1, h2]
    exact CloseTo.bind_right _ fun a _ => CloseTo.bind_right _ fun β _ =>
      hitGameOfTuple_sim_closeTo_word F v msgLen A n d a β
  exact closeTo_apply_true_le hclose

private theorem simTwoStage_eq_runWith (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a b : ZMod (F.order d)) (sStar rStar : ℕ) (ctStar : List Bool) :
    let pks : SigncryptPublicKeys F :=
      ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩
    let simDist := fun r => ProbComp.eval (simWordReply F msgLen n d r)
    ((ProbComp.eval (signcryptTwoStageSim F v msgLen A n d (F.encode d (a • F.generator d))
      (F.encode d (b • F.generator d)) sStar rStar ctStar)).map RandomOracle.ofList) =
      (ProbOracleComp.runWith (RandomOracle.answer simDist) (A.choose n pks) (fun _ => none)).bind
        fun ⟨choice, cache₁⟩ =>
          (ProbOracleComp.runWith (RandomOracle.answer simDist)
            (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁).map Prod.snd := by
  intro pks simDist
  rw [signcryptTwoStageSim, ProbComp.eval_bind, PMF.map_bind]
  have hinner : ∀ bc : SigncryptChoice × SimCache,
      PMF.map RandomOracle.ofList (ProbComp.eval (Prod.snd <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (memoize (simWordReply F msgLen n d)))
        (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, bc.1.state⟩)).run bc.2)) =
      (ProbOracleComp.runWith (RandomOracle.answer simDist)
        (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, bc.1.state⟩)
        (RandomOracle.ofList bc.2)).map Prod.snd := by
    intro bc
    rw [ProbComp.eval_map, PMF.map_comp]
    have hEv := congrArg (PMF.map Prod.snd)
      (RandomOracle.eval_run_interpret_memoize_prob (simWordReply F msgLen n d)
        (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, bc.1.state⟩) bc.2)
    simpa [Function.comp_def, PMF.map_comp] using hEv
  have hstep :
      (ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
        (fun m => StateT.lift (ProbComp.unifFin m)) (memoize (simWordReply F msgLen n d)))
        (A.choose n pks)).run [])).bind (fun ⟨choice, cache₁⟩ =>
          PMF.map RandomOracle.ofList (ProbComp.eval (Prod.snd <$> (OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (memoize (simWordReply F msgLen n d)))
            (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩)).run cache₁))) =
      (ProbComp.eval ((OracleComp.interpret (OracleComp.sumHandler
        (fun m => StateT.lift (ProbComp.unifFin m)) (memoize (simWordReply F msgLen n d)))
        (A.choose n pks)).run [])).bind (fun ⟨choice, cache₁⟩ =>
          (ProbOracleComp.runWith (RandomOracle.answer simDist)
            (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩)
            (RandomOracle.ofList cache₁)).map Prod.snd) :=
    PMF.bind_congr_on_support _ _ _ fun ⟨choice, cache₁⟩ _ => hinner (choice, cache₁)
  dsimp only [pks] at hstep ⊢
  rw [hstep]
  have hEv1 := RandomOracle.eval_run_interpret_memoize_prob (simWordReply F msgLen n d)
    (A.choose n pks) []
  rw [show (fun x => match x with | (result, cache') => (result, RandomOracle.ofList cache')) =
    (fun x : SigncryptChoice × SimCache => (x.1, RandomOracle.ofList x.2)) from by
      funext ⟨_, _⟩; rfl] at hEv1
  symm
  rw [show (fun _ => none) = RandomOracle.ofList ([] : SimCache) from rfl, ← hEv1, PMF.bind_map]
  rfl

private theorem simTwoStage_closeTo_rom (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a b : ZMod (F.order d)) (sStar rStar : ℕ) (ctStar : List Bool) (Q₁ Q₂ : ℕ)
    (hQ₁ : (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
      F.encode d (b • F.generator d)⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ (oracle : SigncryptOp × List Bool → StateT ROCache PMF (List Bool)) choice cache₁,
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
          F.encode d (b • F.generator d)⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩, ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    let pks : SigncryptPublicKeys F :=
      ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩
    CloseTo
      ((ProbComp.eval (signcryptTwoStageSim F v msgLen A n d (F.encode d (a • F.generator d))
        (F.encode d (b • F.generator d)) sStar rStar ctStar)).map RandomOracle.ofList)
      ((ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
        (A.choose n pks) (fun _ => none)).bind fun ⟨choice, cache₁⟩ =>
          (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
            (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁).map Prod.snd)
      (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n) := by
  intro pks
  let simDist := fun r => ProbComp.eval (simWordReply F msgLen n d r)
  rw [simTwoStage_eq_runWith]
  have hc1 : CloseTo
      (ProbOracleComp.runWith (RandomOracle.answer simDist) (A.choose n pks) (fun _ => none))
      (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d)) (A.choose n pks)
        (fun _ => none))
      ((Q₁ : ℝ≥0∞) / 2 ^ n) :=
    (ProbOracleComp.closeTo_runWith_of_isQueryBounded
      (closeTo_answer_simWordReply_romDist F msgLen n d) hQ₁ (fun _ => none)).mono
      (by simp [div_eq_mul_inv])
  have hc1' := hc1.bind_left fun ⟨choice, cache₁⟩ =>
    (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
      (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁).map Prod.snd
  have hc2 : CloseTo
      ((ProbOracleComp.runWith (RandomOracle.answer simDist) (A.choose n pks) (fun _ => none)).bind
        fun ⟨choice, cache₁⟩ =>
          (ProbOracleComp.runWith (RandomOracle.answer simDist)
            (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁).map Prod.snd)
      ((ProbOracleComp.runWith (RandomOracle.answer simDist) (A.choose n pks) (fun _ => none)).bind
        fun ⟨choice, cache₁⟩ =>
          (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
            (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁).map Prod.snd)
      ((Q₂ : ℝ≥0∞) / 2 ^ n) := by
    refine CloseTo.bind_right _ fun ⟨choice, cache₁⟩ hsup => ?_
    have hq2 : CloseTo
        (ProbOracleComp.runWith (RandomOracle.answer simDist)
          (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁)
        (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
          (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁)
        ((Q₂ : ℝ≥0∞) / 2 ^ n) :=
      (ProbOracleComp.closeTo_runWith_of_isQueryBounded
        (closeTo_answer_simWordReply_romDist F msgLen n d)
        (hQ₂ (RandomOracle.answer simDist) choice cache₁ hsup) cache₁).mono
        (by simp [div_eq_mul_inv])
    exact hq2.map Prod.snd
  refine (hc2.trans hc1').mono (le_of_eq ?_)
  rw [add_comm ((Q₂ : ℝ≥0∞) / _), ← ENNReal.add_div, Nat.cast_add]

open Classical in
private noncomputable def hitRomFunD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a b : ZMod (F.order d)) (sStar rStar : ℕ) : PMF Bool :=
  (BitString.uniformList (msgLen n)).bind fun ctStar =>
    let pks : SigncryptPublicKeys F :=
      ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩
    ((ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
      (A.choose n pks) (fun _ => none)).bind fun ⟨choice, cache₁⟩ =>
        (ProbOracleComp.runWith (RandomOracle.answer (romDist F msgLen n d))
          (A.guess ⟨n, pks, ⟨ctStar, rStar, sStar⟩, choice.state⟩) cache₁).map Prod.snd).map
      fun cache₂ => decide (@CacheHitK F d ((a * b) • F.generator d) cache₂)

private structure SimQueryBounds (F : PrimeOrderGroupFamily) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ) : Prop where
  choose_bound : ∀ yA yB : F.Carrier d,
    (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded Q₁
  guess_bound : ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ) (ctStar : List Bool)
    (oracle : SigncryptOp × List Bool → StateT ROCache PMF (List Bool)) choice cache₁,
    sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
    (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
      (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
    (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
      ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂

open Classical in
private theorem hitGameOfTuple_zmod_closeTo_hitRomFun (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc)
    (a b : ZMod (F.order d)) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sStar =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun rStar =>
          hitGameOfTuple F msgLen A n d
            (simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar.val rStar.val)
            (F.encode d (b • F.generator d)) ((a * b) • F.generator d) sStar.val rStar.val)
      ((ProbComp.eval (F.sampleExp n d)).bind fun sStar =>
        (ProbComp.eval (F.sampleExp n d)).bind fun rStar =>
          hitRomFunD F v msgLen A n d a b sStar rStar)
      ((2 : ℝ≥0∞) / 2 ^ n) := by
  let k : ZMod (F.order d) → ZMod (F.order d) → Game :=
    fun sStar rStar => hitRomFunD F v msgLen A n d a b sStar.val rStar.val
  have hadv := F.advantage_bind_sampleExp_pair_le n d k
  have hL : ((ProbComp.eval (F.sampleExp n d)).bind fun s =>
      (ProbComp.eval (F.sampleExp n d)).bind fun r =>
        k (s : ZMod (F.order d)) (r : ZMod (F.order d))) =
      ((ProbComp.eval (F.sampleExp n d)).bind fun sStar =>
        (ProbComp.eval (F.sampleExp n d)).bind fun rStar =>
          hitRomFunD F v msgLen A n d a b sStar rStar) :=
    PMF.bind_congr_on_support _ _ _ fun s hs =>
      PMF.bind_congr_on_support _ _ _ fun r hr => by
        simp only [k, ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hs),
          ZMod.val_natCast_of_lt (F.lt_order_of_mem_support_sampleExp hr)]
  have hR : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sStar =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun rStar => k sStar rStar) =
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sStar =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun rStar =>
          hitGameOfTuple F msgLen A n d
            (simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar.val rStar.val)
            (F.encode d (b • F.generator d)) ((a * b) • F.generator d)
            sStar.val rStar.val) :=
    PMF.bind_congr_on_support _ _ _ fun sStar _ =>
      PMF.bind_congr_on_support _ _ _ fun rStar _ => by
        simp [k, hitRomFunD, hitGameOfTuple, PMF.map, Function.comp_def]
  rw [hL, hR] at hadv
  refine (Game.closeTo_iff_advantage_le.mpr hadv).symm.mono (le_of_eq ?_)
  simp

open Classical in
private theorem hitRomFun_closeTo_simWordExpCache (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F msgLen A n d Q₁ Q₂) (a b : ZMod (F.order d)) :
    CloseTo
      ((ProbComp.eval (F.sampleExp n d)).bind fun sStar =>
        (ProbComp.eval (F.sampleExp n d)).bind fun rStar =>
          hitRomFunD F v msgLen A n d a b sStar rStar)
      ((simWordExpCacheD F v msgLen A n d a b).bind fun cache₂ =>
        PMF.pure (decide (@CacheHitK F d ((a * b) • F.generator d)
          (RandomOracle.ofList cache₂))))
      (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n) := by
  dsimp only [simWordExpCacheD, hitRomFunD]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_bind]
  peel_binds sStar rStar ctStar
  have hsl : sStar < F.order d := F.lt_order_of_mem_support_sampleExp sStar_mem
  have hrl : rStar < F.order d := F.lt_order_of_mem_support_sampleExp rStar_mem
  have hctlen : ctStar.length = msgLen n :=
    BitString.length_of_mem_support_uniformList ctStar_mem
  obtain ⟨yA, hyA⟩ := exists_simPubKeyWord_encode F v d (a • F.generator d) sStar rStar
  have hq1 := hQ.choose_bound yA (b • F.generator d)
  rw [← hyA] at hq1
  have hq2 : ∀ (oracle : SigncryptOp × List Bool → StateT ROCache PMF (List Bool))
      choice cache₁,
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
          F.encode d (b • F.generator d)⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩, ⟨ctStar, rStar, sStar⟩,
        choice.state⟩).IsQueryBounded Q₂ := fun o ch c₁ hsup => by
    rw [hyA] at hsup ⊢
    exact hQ.guess_bound yA (b • F.generator d) sStar rStar ctStar o ch c₁ hsl hrl hctlen hsup
  have hc := (simTwoStage_closeTo_rom F v msgLen A n d a b sStar rStar ctStar Q₁ Q₂
    hq1 hq2).symm.map
      (fun cache₂ => decide (@CacheHitK F d ((a * b) • F.generator d) cache₂))
  simpa [hitRomFunD, PMF.map, Function.comp_def, PMF.pure_bind, PMF.bind_bind] using hc

open Classical in
private theorem simWordZModHitD_le_simWordExpHitD (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F msgLen A n d Q₁ Q₂) :
    simWordZModHitD F v msgLen A n d true ≤
      simWordExpHitD F v msgLen A n d true + ((Q₁ + Q₂ + 2 : ℕ) : ℝ≥0∞) / 2 ^ n := by
  have hSR : ∀ a b : ZMod (F.order d),
      CloseTo
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun sStar =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun rStar =>
            hitGameOfTuple F msgLen A n d
              (simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar.val rStar.val)
              (F.encode d (b • F.generator d)) ((a * b) • F.generator d) sStar.val rStar.val)
        ((simWordExpCacheD F v msgLen A n d a b).bind fun cache₂ =>
          PMF.pure (decide (@CacheHitK F d ((a * b) • F.generator d)
            (RandomOracle.ofList cache₂))))
        (((Q₁ + Q₂ + 2 : ℕ) : ℝ≥0∞) / 2 ^ n) := by
    intro a b
    have h1 := hitGameOfTuple_zmod_closeTo_hitRomFun F v msgLen A n d a b
    have h2 := hitRomFun_closeTo_simWordExpCache F v msgLen A n d Q₁ Q₂ hQ a b
    refine (h1.trans h2).mono (le_of_eq ?_)
    rw [add_comm ((2 : ℝ≥0∞) / _), ← ENNReal.add_div]
    push_cast
    rfl
  have hAll := CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun a _ =>
    CloseTo.bind_right (PMF.uniformOfFintype (ZMod (F.order d))) fun b _ => hSR a b
  simpa [simWordZModHitD, simWordExpHitD, PMF.monad_bind_eq_bind] using closeTo_apply_true_le hAll

private theorem cacheHitK_lookup_idx {q : SigncryptOp × List Bool} {cache₂ : SimCache}
    (hsome : (RandomOracle.ofList cache₂ q).isSome = true) :
    ∃ idx < cache₂.length, ∃ val, cache₂.getD idx ((.kdf, []), []) = (q, val) := by
  obtain ⟨val, hval⟩ := Option.isSome_iff_exists.mp hsome
  change List.lookup q cache₂ = some val at hval
  obtain ⟨l₁, l₂, rfl, _⟩ := List.lookup_eq_some_iff.mp hval
  refine ⟨l₁.length, by simp, val, ?_⟩
  simp

private theorem cacheHitK_ofList_implies_exists_idx (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (K : F.Carrier d) (cache₂ : SimCache)
    (hhit : CacheHitK F.toPrimeOrderGroupFamily d K (RandomOracle.ofList cache₂)) :
    0 < cache₂.length ∧ ∃ idx < cache₂.length,
      candidateWordOfEntry F d (cache₂.getD idx ((.kdf, []), [])) = F.encode d K := by
  rcases hhit with hk | ⟨m, hh⟩
  · obtain ⟨idx, hlt, val, hget⟩ := cacheHitK_lookup_idx hk
    refine ⟨Nat.zero_lt_of_lt hlt, idx, hlt, ?_⟩
    have helem : F.isElem (d, F.encode d K) = true :=
      (F.isElem_eq_true_iff d (F.encode d K)).mpr ⟨K, rfl⟩
    rw [hget]
    simp [candidateWordOfEntry, helem]
  · obtain ⟨idx, hlt, val, hget⟩ := cacheHitK_lookup_idx hh
    refine ⟨Nat.zero_lt_of_lt hlt, idx, hlt, ?_⟩
    have hdec : decodeHashQuery F d (encSigncryptHashQuery ⟨F.encode d K, m⟩) = some (K, m) :=
      (decodeHashQuery_eq_some_iff).mpr rfl
    have hish : isHashQuery F d (encSigncryptHashQuery ⟨F.encode d K, m⟩) = true := by
      rw [isHashQuery_eq_isSome_decode, hdec, Option.isSome_some]
    rw [hget]
    dsimp only [candidateWordOfEntry]
    rw [hish]
    simp

private theorem simWordExpCacheD_length_le (F : PrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F msgLen A n d Q₁ Q₂)
    (a b : ZMod (F.order d)) {c₂ : SimCache}
    (hc₂ : c₂ ∈ (simWordExpCacheD F v msgLen A n d a b).support) :
    c₂.length ≤ Q₁ + Q₂ := by
  supp_cases hc₂ [simWordExpCacheD, signcryptTwoStageSim] with
    ⟨sStar, hs, rStar, hr, ctStar, hct, ⟨choice, c₁⟩, hbc, gRes, hc2, rfl⟩
  have hsl : sStar < F.order d := F.lt_order_of_mem_support_sampleExp hs
  have hrl : rStar < F.order d := F.lt_order_of_mem_support_sampleExp hr
  have hctlen : ctStar.length = msgLen n := BitString.length_of_mem_support_uniformList hct
  obtain ⟨yA, hyA⟩ := exists_simPubKeyWord_encode F v d (a • F.generator d) sStar rStar
  have hbc' : (choice, c₁) ∈ (ProbOracleComp.runWith (memoize fun q =>
      ProbComp.eval (simWordReply F msgLen n d q))
      (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩) []).support := by
    simpa only [ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_memoize] using hbc
  have hq1 : (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
      F.encode d (b • F.generator d)⟩).IsQueryBounded Q₁ := by
    rw [hyA]
    exact hQ.choose_bound yA (b • F.generator d)
  have hc1Len : c₁.length ≤ Q₁ := by
    simpa using (RandomOracle.memoize_cache_bounds_prob _ _ (fun _ => 0) Q₁ 0 hq1
      (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => le_rfl) _) [] c₁ choice hbc').1
  have hsup : (choice, RandomOracle.ofList c₁) ∈ (ProbOracleComp.runWith
      (RandomOracle.answer fun q => ProbComp.eval (simWordReply F msgLen n d q))
      (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩) (fun _ => none)).support := by
    have hEv := RandomOracle.eval_run_interpret_memoize_prob (simWordReply F msgLen n d)
      (A.choose n ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩) []
    rw [show (RandomOracle.ofList ([] : SimCache)) = (fun _ => none) from rfl] at hEv
    rw [← hEv, PMF.mem_support_map_iff]
    exact ⟨(choice, c₁), hbc, rfl⟩
  have hq2 : (A.guess ⟨n, ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
      F.encode d (b • F.generator d)⟩, ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded
      Q₂ := by
    rw [hyA] at hsup ⊢
    exact hQ.guess_bound yA (b • F.generator d) sStar rStar ctStar _ choice (RandomOracle.ofList c₁)
      hsl hrl hctlen hsup
  have hc2' : gRes ∈ (ProbOracleComp.runWith (memoize fun q =>
      ProbComp.eval (simWordReply F msgLen n d q))
      (A.guess ⟨n, ⟨d, simPubKeyWord F v d (F.encode d (a • F.generator d)) sStar rStar,
        F.encode d (b • F.generator d)⟩, ⟨ctStar, rStar, sStar⟩, choice.state⟩) c₁).support := by
    simpa only [ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_memoize] using hc2
  have hc2Len : gRes.2.length ≤ c₁.length + Q₂ :=
    (RandomOracle.memoize_cache_bounds_prob _ _ (fun _ => 0) Q₂ 0 hq2
      (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => le_rfl) _) c₁ gRes.2 gRes.1 hc2').1
  omega

open Classical in
private theorem simWordExpHitD_pointwise_le (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F.toPrimeOrderGroupFamily msgLen A n d Q₁ Q₂)
    (a b : ZMod (F.order d)) {c₂ : SimCache}
    (hc₂ : c₂ ∈ (simWordExpCacheD F.toPrimeOrderGroupFamily v msgLen A n d a b).support) :
    PMF.pure (decide (@CacheHitK F.toPrimeOrderGroupFamily d ((a * b) • F.generator d)
      (RandomOracle.ofList c₂))) true ≤
      ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * ((ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length)
        c₂.length)).bind fun idx => PMF.pure (decide (candidateWordOfEntry F d
          (c₂.getD idx ((.kdf, []), [])) = F.encode d ((a * b) • F.generator d)))) true +
        ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n := by
  by_cases hhit : @CacheHitK F.toPrimeOrderGroupFamily d ((a * b) • F.generator d)
      (RandomOracle.ofList c₂)
  · obtain ⟨hpos, idx, hidx, hcand⟩ := cacheHitK_ofList_implies_exists_idx F d _ c₂ hhit
    have hlen := simWordExpCacheD_length_le F.toPrimeOrderGroupFamily v msgLen A n d Q₁ Q₂
      hQ a b hc₂
    have h1 : (1 : ℝ≥0∞) ≤ ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) *
        ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length) c₂.length) idx +
        ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n := by
      have hnat := ProbComp.one_le_mul_eval_sampleModNat_add (w := n + c₂.length) hidx
      rw [← ProbComp.sampleModIndex_eq_sampleModNat (n + c₂.length) hpos] at hnat
      refine hnat.trans ?_
      gcongr <;> norm_num
    have hle : ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length) c₂.length) idx ≤
        ((ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length) c₂.length)).bind fun i =>
          PMF.pure (decide (candidateWordOfEntry F d (c₂.getD i ((.kdf, []), [])) =
            F.encode d ((a * b) • F.generator d)))) true := by
      rw [PMF.bind_apply]
      have hpt : ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length) c₂.length) idx *
          PMF.pure (decide (candidateWordOfEntry F d (c₂.getD idx ((.kdf, []), [])) =
            F.encode d ((a * b) • F.generator d))) true =
          ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length) c₂.length) idx := by
        rw [hcand]; simp [PMF.pure_apply]
      rw [← hpt]
      have hsum : Summable (fun i : ℕ =>
          ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length) c₂.length) i *
            PMF.pure (decide (candidateWordOfEntry F d (c₂.getD i ((.kdf, []), [])) =
              F.encode d ((a * b) • F.generator d))) true) :=
        CompleteLattice.summable
      exact hsum.le_tsum idx fun _ _ => zero_le
    simp only [hhit, decide_true, PMF.pure_apply, ↓reduceIte]
    exact h1.trans (by gcongr)
  · simp [hhit, PMF.pure_apply]

open Classical in
private theorem simWordExpHitD_le_cdhWord (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F.toPrimeOrderGroupFamily msgLen A n d Q₁ Q₂) :
    simWordExpHitD F.toPrimeOrderGroupFamily v msgLen A n d true ≤
      ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n := by
  have hCDH_eq : F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
      (signcryptToWordCDHAdversary F v msgLen A) n =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (simWordExpCacheD F.toPrimeOrderGroupFamily v msgLen A n d a b).bind fun cache₂ =>
            (ProbComp.eval (ProbComp.sampleModIndex (n + cache₂.length) cache₂.length)).bind
              fun idx => PMF.pure (decide (candidateWordOfEntry F d
                (cache₂.getD idx ((.kdf, []), [])) = F.encode d ((a * b) • F.generator d))) := by
    simp only [PrimeOrderGroupFamily.cdhWordGame, Game.withSetup, PMF.pure_bind,
      signcryptToWordCDHAdversary, simWordExpCacheD, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, BitString.eval_sampleList, PMF.monad_bind_eq_bind, PMF.bind_bind]
  rw [hCDH_eq]
  simp only [simWordExpHitD, PMF.monad_bind_eq_bind, PMF.bind_apply]
  have hle : (∑' a : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) a *
      ∑' b : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) b *
        ∑' c₂ : SimCache, simWordExpCacheD F.toPrimeOrderGroupFamily v msgLen A n d a b c₂ *
          PMF.pure (decide (@CacheHitK F.toPrimeOrderGroupFamily d ((a * b) • F.generator d)
            (RandomOracle.ofList c₂))) true) ≤
      ∑' a : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) a *
        ∑' b : ZMod (F.order d), PMF.uniformOfFintype (ZMod (F.order d)) b *
          ∑' c₂ : SimCache, simWordExpCacheD F.toPrimeOrderGroupFamily v msgLen A n d a b c₂ *
            (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * ((ProbComp.eval (ProbComp.sampleModIndex (n + c₂.length)
              c₂.length)).bind fun idx => PMF.pure (decide (candidateWordOfEntry F d
                (c₂.getD idx ((.kdf, []), [])) = F.encode d ((a * b) • F.generator d)))) true +
              ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n) := by
    refine tsum_le_tsum fun a => mul_le_mul_of_nonneg_left ?_ zero_le
    refine tsum_le_tsum fun b => mul_le_mul_of_nonneg_left ?_ zero_le
    refine tsum_le_tsum fun c₂ => ?_
    by_cases hs : simWordExpCacheD F.toPrimeOrderGroupFamily v msgLen A n d a b c₂ = 0
    · simp [hs]
    · exact mul_le_mul_of_nonneg_left (simWordExpHitD_pointwise_le F v msgLen A n d Q₁ Q₂ hQ
        a b ((PMF.mem_support_iff _ _).mpr hs)) zero_le
  refine hle.trans (le_of_eq ?_)
  simp_rw [Cslib.Probability.PMF.tsum_mul_affine]
  congr 1

private theorem advantage_signcryptROMGameD_bit_le (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (bit : Bool) (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F.toPrimeOrderGroupFamily msgLen A n d Q₁ Q₂) :
    ((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
      (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d) : ℝ≥0∞) ≤
      ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((2 * (Q₁ + Q₂) + 5 : ℕ) : ℝ≥0∞) / 2 ^ n + (5 : ℝ≥0∞) / F.order d := by
  have htri : ((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
      (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d) : ℝ≥0∞) ≤
      ↑((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
          (realZModD F.toPrimeOrderGroupFamily v msgLen A bit n d)) +
        ↑((realZModD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
          (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d)) :=
    (ENNReal.coe_le_coe.mpr (Game.advantage_triangle _ _ _)).trans (le_of_eq (ENNReal.coe_add _ _))
  have h1 : ↑((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
      (realZModD F.toPrimeOrderGroupFamily v msgLen A bit n d)) ≤ (3 : ℝ≥0∞) / 2 ^ n := by
    have hadv := ENNReal.coe_le_coe.mpr
      (advantage_signcryptROMGameD_realZModD_le F.toPrimeOrderGroupFamily v msgLen A bit n d)
    simpa [ENNReal.coe_div (pow_ne_zero n two_ne_zero)] using hadv
  have h2 : ↑((realZModD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
      (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d)) ≤
      unmaskedCacheHitD F.toPrimeOrderGroupFamily v msgLen A n d true := by
    have hadv := advantage_realZModD_unmaskedZModD_le F.toPrimeOrderGroupFamily v msgLen A bit n d
    simpa [Game.coe_succProbability_ennreal] using (ENNReal.coe_le_coe.mpr hadv)
  have h3 := unmaskedCacheHitD_le_simIdealHitD F.toPrimeOrderGroupFamily v msgLen A n d
  have h4 := simIdealCacheHitD_le_simWordZModHitD F.toPrimeOrderGroupFamily v msgLen A n d
  have h5 := simWordZModHitD_le_simWordExpHitD F.toPrimeOrderGroupFamily v msgLen A n d Q₁ Q₂ hQ
  have h6 := simWordExpHitD_le_cdhWord F v msgLen A n d Q₁ Q₂ hQ
  have hmain : ((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A bit n d).advantage
      (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d) : ℝ≥0∞) ≤
      (3 : ℝ≥0∞) / 2 ^ n + (((((Q₁ + Q₂ : ℕ) : ℝ≥0∞) *
        F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
          (signcryptToWordCDHAdversary F v msgLen A) n true +
          ((Q₁ + Q₂ : ℕ) : ℝ≥0∞) / 2 ^ n) + ((Q₁ + Q₂ + 2 : ℕ) : ℝ≥0∞) / 2 ^ n) +
            (2 : ℝ≥0∞) / F.order d + (3 : ℝ≥0∞) / F.order d) :=
    calc _ ≤ (3 : ℝ≥0∞) / 2 ^ n + unmaskedCacheHitD F.toPrimeOrderGroupFamily v msgLen A n d true :=
          htri.trans (add_le_add h1 h2)
      _ ≤ (3 : ℝ≥0∞) / 2 ^ n + (simIdealCacheHitD F.toPrimeOrderGroupFamily v msgLen A n d true +
            (3 : ℝ≥0∞) / F.order d) := by gcongr
      _ ≤ (3 : ℝ≥0∞) / 2 ^ n + ((simWordZModHitD F.toPrimeOrderGroupFamily v msgLen A n d true +
            (2 : ℝ≥0∞) / F.order d) + (3 : ℝ≥0∞) / F.order d) := by gcongr
      _ ≤ (3 : ℝ≥0∞) / 2 ^ n + (((simWordExpHitD F.toPrimeOrderGroupFamily v msgLen A n d true +
            ((Q₁ + Q₂ + 2 : ℕ) : ℝ≥0∞) / 2 ^ n) + (2 : ℝ≥0∞) / F.order d) +
              (3 : ℝ≥0∞) / F.order d) := by gcongr
      _ ≤ _ := by gcongr
  refine hmain.trans_eq ?_
  push_cast; simp only [div_eq_mul_inv]; ring

private theorem advantage_signcryptROMGameD_le (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (msgLen : ℕ → ℕ) (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (Q₁ Q₂ : ℕ)
    (hQ : SimQueryBounds F.toPrimeOrderGroupFamily msgLen A n d Q₁ Q₂) :
    ((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A false n d).advantage
      (signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A true n d) : ℝ≥0∞) ≤
      (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞) * F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((4 * (Q₁ + Q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n + (10 : ℝ≥0∞) / F.order d := by
  have htri : (signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A false n d).advantage
      (signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A true n d) ≤
      (signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A false n d).advantage
        (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d) +
      (signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A true n d).advantage
        (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d) := by
    game_trans (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d) using [le_rfl, le_rfl]
  have htriE : ((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A false n d).advantage
      (signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A true n d) : ℝ≥0∞) ≤
      ↑((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A false n d).advantage
          (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d)) +
        ↑((signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A true n d).advantage
          (unmaskedZModD F.toPrimeOrderGroupFamily v msgLen A n d)) := by
    exact_mod_cast htri
  have hF := advantage_signcryptROMGameD_bit_le F v msgLen A false n d Q₁ Q₂ hQ
  have hT := advantage_signcryptROMGameD_bit_le F v msgLen A true n d Q₁ Q₂ hQ
  calc _ ≤ _ := htriE.trans (add_le_add hF hT)
    _ = _ := by
      push_cast
      simp only [div_eq_mul_inv]
      ring

/-- **Step toward signcryption confidentiality (`#5293`, concrete word-level CDH outsider
one-time ROM IND-CPA bound):** for Zheng signcryption (`SDSS1` and `SDSS2`), the distinguishing
advantage against `signcryptROMGame` is bounded by `2 * (Q₁ + Q₂)` times the word-level CDH success
probability of `signcryptToWordCDHAdversary`, plus statistical distance terms in `2 ^ (-n)` and the
expected inverse group order `∑' d, setup n d * (F.order d)⁻¹`. -/
theorem advantage_signcryptROMGame_cdhWord_le (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) (n : ℕ) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ yA yB : F.Carrier d,
      (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
      (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool →
        StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
      choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
        ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    ((signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n).advantage
      (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) : ℝ≥0∞) ≤
      (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞) *
        F.toPrimeOrderGroupFamily.cdhWordGame setup
          (signcryptToWordCDHAdversary F v msgLen A) n true +
        ((4 * (Q₁ + Q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n +
        (10 : ℝ≥0∞) * ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
  have hsetup0 : signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n =
      (setup n).bind
        (fun d => signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A false n d) := rfl
  have hsetup1 : signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n =
      (setup n).bind
        (fun d => signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A true n d) := rfl
  rw [hsetup0, hsetup1]
  have hbnd := Game.coe_advantage_bind_le_affine_tsum (setup n)
    (fun d => signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A false n d)
    (fun d => signcryptROMGameD F.toPrimeOrderGroupFamily v msgLen A true n d)
    (err := fun d =>
      (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞) * F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
        (signcryptToWordCDHAdversary F v msgLen A) n true + (10 : ℝ≥0∞) / F.order d)
    (b := ((4 * (Q₁ + Q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n)
    (c := 1)
    fun d hd => by
      have hD := advantage_signcryptROMGameD_le F v msgLen A n d Q₁ Q₂ ⟨hQ₁ d hd, hQ₂ d hd⟩
      refine hD.trans_eq ?_
      simp only [one_mul]
      rw [add_right_comm, add_comm]
  simp only [one_mul, mul_add, mul_left_comm _ (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞),
    mul_left_comm _ (10 : ℝ≥0∞), div_eq_mul_inv, tsum_add, ENNReal.tsum_mul_left] at hbnd
  have htsum :
      (∑' d : F.Desc, setup n d *
        F.toPrimeOrderGroupFamily.cdhWordGame (fun _ => PMF.pure d)
          (signcryptToWordCDHAdversary F v msgLen A) n true) =
        F.toPrimeOrderGroupFamily.cdhWordGame setup
          (signcryptToWordCDHAdversary F v msgLen A) n true := by
    simp only [PrimeOrderGroupFamily.cdhWordGame, Game.withSetup, PMF.pure_bind, PMF.bind_apply]
  rw [htsum] at hbnd
  refine hbnd.trans_eq ?_
  rw [div_eq_mul_inv]
  push_cast
  ring

/-- **Step toward signcryption confidentiality (`#5293`, concrete outsider one-time ROM IND-CPA
bound):** for Zheng signcryption (`SDSS1` and `SDSS2`), the distinguishing advantage against
`signcryptROMGame` (single-challenge outsider setting with no signcryption or unsigncryption oracle
exposed) is bounded by `2 * (Q₁ + Q₂)` times the CDH success probability of
`signcryptToCDHAdversary`, plus statistical distance terms in `2 ^ (-n)` and the expected inverse
group order `∑' d, setup n d * (F.order d)⁻¹`. -/
theorem advantage_signcryptROMGame_le (F : DecodablePrimeOrderGroupFamily) (v : Variant)
    (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily) (n : ℕ) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (setup n).support, ∀ yA yB : F.Carrier d,
      (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded Q₁)
    (hQ₂ : ∀ d ∈ (setup n).support, ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
      (ctStar : List Bool)
      (oracle : SigncryptOp × List Bool →
        StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
      choice cache₁,
      sStar < F.order d → rStar < F.order d → ctStar.length = msgLen n →
      (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
        (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
      (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
        ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded Q₂) :
    ((signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n).advantage
      (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) : ℝ≥0∞) ≤
      (2 * (Q₁ + Q₂ : ℕ) : ℝ≥0∞) *
        (F.toPrimeOrderGroupFamily.cdhGame setup
          (signcryptToCDHAdversary F v msgLen A) n).succProbability +
        ((4 * (Q₁ + Q₂) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n +
        (10 : ℝ≥0∞) * ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
  have hcdh := DecodablePrimeOrderGroupFamily.succProbability_cdhWordGame_le_cdhGame F setup
    (signcryptToWordCDHAdversary F v msgLen A) n
  have hword_le : F.toPrimeOrderGroupFamily.cdhWordGame setup
      (signcryptToWordCDHAdversary F v msgLen A) n true ≤
      (F.toPrimeOrderGroupFamily.cdhGame setup
        (signcryptToCDHAdversary F v msgLen A) n).succProbability := by
    rw [← Game.coe_succProbability_ennreal]
    exact ENNReal.coe_le_coe.mpr hcdh
  exact (advantage_signcryptROMGame_cdhWord_le F v setup msgLen A n Q₁ Q₂ hQ₁ hQ₂).trans
    (by gcongr)

/-! ### 4. Asymptotic one-time ROM IND-CPA security under CDH and DDH -/

/-- Explicit encoded input-length envelope for stage 1 (`A.choose`) of a `WordSigncryptAdversary`
given `(secParam, groupDescLen, groupElemLen)`. -/
@[expose] def signcryptChooseInputLen (n descLen elemLen : ℕ) : ℕ :=
  2 * n + 1 + (2 * descLen + 1 + (2 * elemLen + 1 + elemLen))

/-- Explicit encoded input-length envelope for stage 2 (`A.guess`) of a `WordSigncryptAdversary`
given `(secParam, groupDescLen, groupElemLen, orderLen, msgLen, stateLen)`. -/
@[expose] def signcryptGuessInputLen (n descLen elemLen ordLen msgLen stLen : ℕ) : ℕ :=
  let ctLen := 2 * msgLen + 1 + (2 * ordLen + 1 + ordLen)
  2 * n + 1 + (2 * (2 * descLen + 1 + (2 * elemLen + 1 + elemLen)) + 1 + (2 * ctLen + 1 + stLen))

/-- Bound the encoded length of stage-1 (`A.choose`) inputs `(n, ⟨d, yA, yB⟩)` by
`signcryptChooseInputLen`. -/
theorem length_encChooseInput_le {F : PrimeOrderGroupFamily} {n descLen elemLen : ℕ}
    {d : F.Desc} {yA yB : F.Carrier d}
    (hbD : (F.encDesc d).length ≤ descLen)
    (hbA : (F.encode d yA).length ≤ elemLen)
    (hbB : (F.encode d yB).length ≤ elemLen) :
    ((encProd encUnary (encSigncryptPublicKeys F))
      (n, ⟨d, F.encode d yA, F.encode d yB⟩)).length ≤
      signcryptChooseInputLen n descLen elemLen := by
  enc_len [encSigncryptPublicKeys_apply, signcryptChooseInputLen]

/-- Bound the encoded length of stage-2 (`A.guess`) inputs `⟨n, pks, ⟨ct*, r*, s*⟩, st⟩` by
`signcryptGuessInputLen`. -/
theorem length_encGuessInput_le {F : PrimeOrderGroupFamily}
    {n descLen elemLen ordLen mLen stLen : ℕ} {d : F.Desc} {yA yB : F.Carrier d}
    {rStar sStar : ℕ} {ctStar st : List Bool}
    (hbD : (F.encDesc d).length ≤ descLen)
    (hbA : (F.encode d yA).length ≤ elemLen)
    (hbB : (F.encode d yB).length ≤ elemLen)
    (hbO : (encNat (F.order d)).length ≤ ordLen)
    (hr : rStar ≤ F.order d) (hs : sStar ≤ F.order d)
    (hct : ctStar.length ≤ mLen) (hst : st.length ≤ stLen) :
    (encSigncryptGuessInput F ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
      ⟨ctStar, rStar, sStar⟩, st⟩).length ≤
      signcryptGuessInputLen n descLen elemLen ordLen mLen stLen := by
  have hbR := (length_encNat_mono hr).trans hbO
  have hbS := (length_encNat_mono hs).trans hbO
  enc_len [encSigncryptGuessInput_apply, encSigncryptPublicKeys_apply,
    encSigncryptCiphertext_apply, signcryptGuessInputLen]

/-- Bound `choice.state.length` by any upper bound on `(encSigncryptChoice choice).length`. -/
theorem length_state_le_of_encSigncryptChoice_le {choice : SigncryptChoice} {n : ℕ}
    (h : (encSigncryptChoice choice).length ≤ n) : choice.state.length ≤ n := by
  have h' : (encBits choice.leftMessage).length * 2 + 1 +
      ((encBits choice.rightMessage).length * 2 + 1 + (encBits choice.state).length) ≤ n := by
    simpa [encSigncryptChoice_apply, Cslib.Encoding.length_encProd, Nat.mul_comm] using h
  change _ + (_ + choice.state.length) ≤ n at h'
  omega

private theorem exists_signcryptChoose_input_bound (F : PrimeOrderGroupFamily)
    {B : ℕ → ℕ} (hBPoly : PolynomiallyBounded B) :
    ∃ E O L₁ : ℕ → ℕ,
      PolynomiallyBounded E ∧ PolynomiallyBounded O ∧ PolynomiallyBounded L₁ ∧
      (∀ n d, (F.encDesc d).length ≤ B n → ∀ x : F.Carrier d, (F.encode d x).length ≤ E n) ∧
      (∀ n d, (F.encDesc d).length ≤ B n → (encNat (F.order d)).length ≤ O n) ∧
      (∀ n d, (F.encDesc d).length ≤ B n → ∀ yA yB : F.Carrier d,
        ((encProd encUnary (encSigncryptPublicKeys F))
          (n, ⟨d, F.encode d yA, F.encode d yB⟩)).length ≤ L₁ n) := by
  obtain ⟨cE, kE, hE⟩ := F.exists_length_encode_le
  obtain ⟨cO, kO, hO⟩ := F.computableInPolyTime_order.polyBounded_length.exists_le
  let E : ℕ → ℕ := fun n => cE * (B n + 1) ^ kE
  let O : ℕ → ℕ := fun n => cO * (B n + 1) ^ kO
  let L₁ : ℕ → ℕ := fun n => signcryptChooseInputLen n (B n) (E n)
  have hEPoly : PolynomiallyBounded E := by fun_prop
  have hOPoly : PolynomiallyBounded O := by fun_prop
  have hL₁Poly : PolynomiallyBounded L₁ := by
    dsimp only [L₁, signcryptChooseInputLen]
    fun_prop
  have hEBnd : ∀ n d, (F.encDesc d).length ≤ B n → ∀ x : F.Carrier d,
      (F.encode d x).length ≤ E n :=
    fun n d hd x => (hE d x).trans (Nat.mul_le_mul_left cE
      (Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) kE))
  have hOBnd : ∀ n d, (F.encDesc d).length ≤ B n → (encNat (F.order d)).length ≤ O n :=
    fun n d hd => (hO d).trans (Nat.mul_le_mul_left cO
      (Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) kO))
  exact ⟨E, O, L₁, hEPoly, hOPoly, hL₁Poly, hEBnd, hOBnd, fun n d hd yA yB =>
    length_encChooseInput_le hd (hEBnd n d hd yA) (hEBnd n d hd yB)⟩

private theorem exists_signcryptGuess_input_bound (F : PrimeOrderGroupFamily)
    {msgLen : ℕ → ℕ} (hmsgLen : PolynomiallyBounded msgLen)
    (A : WordSigncryptAdversary F)
    (hA1 : IsOraclePPTOn (encProd encUnary (encSigncryptPublicKeys F)) encSigncryptChoice
      (fun x => A.choose x.1 x.2))
    {B E O L₁ : ℕ → ℕ} (hBPoly : PolynomiallyBounded B) (hEPoly : PolynomiallyBounded E)
    (hOPoly : PolynomiallyBounded O) (hL₁Poly : PolynomiallyBounded L₁)
    (hE : ∀ n d, (F.encDesc d).length ≤ B n → ∀ x : F.Carrier d, (F.encode d x).length ≤ E n)
    (hO : ∀ n d, (F.encDesc d).length ≤ B n → (encNat (F.order d)).length ≤ O n)
    (hL₁ : ∀ n d, (F.encDesc d).length ≤ B n → ∀ yA yB : F.Carrier d,
      ((encProd encUnary (encSigncryptPublicKeys F))
        (n, ⟨d, F.encode d yA, F.encode d yB⟩)).length ≤ L₁ n) :
    ∃ L₂ : ℕ → ℕ, PolynomiallyBounded L₂ ∧
      ∀ n d, (F.encDesc d).length ≤ B n → ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
        (ctStar : List Bool)
        (oracle : SigncryptOp × List Bool →
          StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
        choice cache₁,
        sStar ≤ F.order d → rStar ≤ F.order d → ctStar.length = msgLen n →
        (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
          (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
        (encSigncryptGuessInput F ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
          ⟨ctStar, rStar, sStar⟩, choice.state⟩).length ≤ L₂ n := by
  obtain ⟨cM, kM, hM⟩ := Cslib.polynomiallyBounded_iff_le.mp hmsgLen
  obtain ⟨cS, kS, hS⟩ := hA1.length_le
  let M_len : ℕ → ℕ := fun n => cM * (n + 1) ^ kM
  let S_len : ℕ → ℕ := fun n => cS * (L₁ n + 1) ^ kS
  let L₂ : ℕ → ℕ := fun n => signcryptGuessInputLen n (B n) (E n) (O n) (M_len n) (S_len n)
  have hMPoly : PolynomiallyBounded M_len := by fun_prop
  have hSPoly : PolynomiallyBounded S_len := by fun_prop
  have hL₂Poly : PolynomiallyBounded L₂ := by
    dsimp only [L₂, signcryptGuessInputLen]
    fun_prop
  refine ⟨L₂, hL₂Poly, fun n d hd yA yB sStar rStar ctStar oracle choice cache₁ hs hr hct hsup =>
    ?_⟩
  have hmsg : msgLen n ≤ M_len n := hM n
  have hch := hS (n, ⟨d, F.encode d yA, F.encode d yB⟩) _ oracle (fun _ => none) cache₁ choice hsup
  have hch' : (encSigncryptChoice choice).length ≤ S_len n :=
    hch.trans (Nat.mul_le_mul_left cS
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hL₁ n d hd yA yB) 1) kS))
  have hstate : choice.state.length ≤ S_len n := length_state_le_of_encSigncryptChoice_le hch'
  exact length_encGuessInput_le hd (hE n d hd yA) (hE n d hd yB) (hO n d hd) hr hs
    (hct.le.trans hmsg) hstate

/-- Extract polynomial stage-1 and stage-2 random-oracle query envelopes `(Q₁, Q₂)` for any
uniform strict oracle-PPT adversary `A` whenever `msgLen` is polynomially bounded and group
descriptions have length at most `B n`. -/
theorem exists_signcryptQueryBounds_of_isPPT (F : PrimeOrderGroupFamily)
    {msgLen : ℕ → ℕ} (hmsgLen : PolynomiallyBounded msgLen)
    {B : ℕ → ℕ} (hBPoly : PolynomiallyBounded B)
    {A : WordSigncryptAdversary F} (hA : A.IsPPT) :
    ∃ Q₁ Q₂ : ℕ → ℕ, PolynomiallyBounded Q₁ ∧ PolynomiallyBounded Q₂ ∧
      (∀ n d, (F.encDesc d).length ≤ B n → ∀ yA yB : F.Carrier d,
        (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩).IsQueryBounded (Q₁ n)) ∧
      (∀ n d, (F.encDesc d).length ≤ B n → ∀ (yA yB : F.Carrier d) (sStar rStar : ℕ)
        (ctStar : List Bool)
        (oracle : SigncryptOp × List Bool →
          StateT (RandomOracle.Cache fun _ : SigncryptOp × List Bool => List Bool) PMF (List Bool))
        choice cache₁,
        sStar ≤ F.order d → rStar ≤ F.order d → ctStar.length = msgLen n →
        (choice, cache₁) ∈ (ProbOracleComp.runWith oracle
          (A.choose n ⟨d, F.encode d yA, F.encode d yB⟩) (fun _ => none)).support →
        (A.guess ⟨n, ⟨d, F.encode d yA, F.encode d yB⟩,
          ⟨ctStar, rStar, sStar⟩, choice.state⟩).IsQueryBounded (Q₂ n)) := by
  obtain ⟨E, O, L₁, hEPoly, hOPoly, hL₁Poly, hE, hO, hL₁⟩ :=
    exists_signcryptChoose_input_bound F hBPoly
  obtain ⟨L₂, hL₂Poly, hL₂⟩ := exists_signcryptGuess_input_bound F
    hmsgLen A hA.1 hBPoly hEPoly hOPoly hL₁Poly hE hO hL₁
  obtain ⟨c₁, d₁, hq₁⟩ := hA.1.query_bounds
  obtain ⟨c₂, d₂, hq₂⟩ := hA.2.query_bounds
  let Q₁ : ℕ → ℕ := fun n => c₁ * (L₁ n + 1) ^ d₁
  let Q₂ : ℕ → ℕ := fun n => c₂ * (L₂ n + 1) ^ d₂
  have hQ₁Poly : PolynomiallyBounded Q₁ := by fun_prop
  have hQ₂Poly : PolynomiallyBounded Q₂ := by fun_prop
  refine ⟨Q₁, Q₂, hQ₁Poly, hQ₂Poly, fun n d hd yA yB => ?_,
    fun n d hd yA yB sStar rStar ctStar oracle choice cache₁ hs hr hct hsup => ?_⟩
  · exact (hq₁ _).1.mono (Nat.mul_le_mul_left c₁
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hL₁ n d hd yA yB) 1) d₁))
  · exact (hq₂ _).1.mono (Nat.mul_le_mul_left c₂
      (Nat.pow_le_pow_left
        (Nat.add_le_add_right (hL₂ n d hd yA yB sStar rStar ctStar oracle choice cache₁ hs hr hct
          hsup) 1) d₂))

private theorem signcryptROMOneTimeINDCPA_of_cdh_bound (F : DecodablePrimeOrderGroupFamily)
    (v : Variant) (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (A : WordSigncryptAdversary F.toPrimeOrderGroupFamily)
    (hCDHAdv : Negligible fun n => Game.succProbability
      (F.toPrimeOrderGroupFamily.cdhGame setup (signcryptToCDHAdversary F v msgLen A) n))
    (Q₁ Q₂ : ℕ → ℕ) (hQ₁Poly : PolynomiallyBounded Q₁) (hQ₂Poly : PolynomiallyBounded Q₂)
    (hInv : Negligible fun n => (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal)
    (hQ : ∀ n, ∀ d ∈ (setup n).support,
      SimQueryBounds F.toPrimeOrderGroupFamily msgLen A n d (Q₁ n) (Q₂ n)) :
    Negligible fun n =>
      Game.advantage (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
        (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) := by
  let rhs : ℕ → ℝ≥0 := fun n =>
    ((2 * (Q₁ n + Q₂ n) : ℕ) : ℝ≥0) * (F.toPrimeOrderGroupFamily.cdhGame setup
      (signcryptToCDHAdversary F v msgLen A) n).succProbability +
      ((4 * (Q₁ n + Q₂ n) + 10 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0) +
      (10 : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
  have hle : ∀ n, Game.advantage
      (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A false n)
      (signcryptROMGame F.toPrimeOrderGroupFamily v setup msgLen A true n) ≤ rhs n := by
    intro n
    have hconc := advantage_signcryptROMGame_le F v setup msgLen A n (Q₁ n) (Q₂ n)
      (fun d hd => (hQ n d hd).choose_bound) (fun d hd => (hQ n d hd).guess_bound)
    have hinvNe := F.toPrimeOrderGroupFamily.expected_inv_order_ne_top (setup n)
    have h2Ne : ((2 : ℝ≥0) ^ n) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hrhs : (rhs n : ℝ≥0∞) =
        (2 * (Q₁ n + Q₂ n : ℕ) : ℝ≥0∞) *
          (F.toPrimeOrderGroupFamily.cdhGame setup
            (signcryptToCDHAdversary F v msgLen A) n).succProbability +
          ((4 * (Q₁ n + Q₂ n) + 10 : ℕ) : ℝ≥0∞) / 2 ^ n +
          (10 : ℝ≥0∞) * ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
      simp only [rhs, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div h2Ne,
        ENNReal.coe_natCast, ENNReal.coe_ofNat, ENNReal.coe_pow, ENNReal.coe_toNNReal hinvNe]
      push_cast
      rfl
    exact ENNReal.coe_le_coe.mp (hconc.trans_eq hrhs.symm)
  negligible [rhs] using hle

end Cslib.Crypto.Signcryption

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Signcryption
open scoped ENNReal NNReal

/-- **Step toward signcryption confidentiality (`#5293`, asymptotic CDH outsider one-time ROM
IND-CPA security):** over any `DecodablePrimeOrderGroupFamily`, if `CDH` is hard relative to
`setup`, `msgLen` is computable in polynomial time in unary, and group descriptions supported by
`setup n` have bit-length bounded by a polynomial `B n`, then `signcryptROMGame` is outsider
one-time ROM IND-CPA secure (`SigncryptROMOneTimeINDCPA`; single-challenge setting with no
signcryption or unsigncryption oracle exposed). -/
theorem DecodablePrimeOrderGroupFamily.CDH.signcryptROMOneTimeINDCPA
    {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} {v : Variant}
    {msgLen : ℕ → ℕ} (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {B : ℕ → ℕ} (hBPoly : PolynomiallyBounded B)
    (hB : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ B n) :
    SigncryptROMOneTimeINDCPA F.toPrimeOrderGroupFamily v setup msgLen := by
  intro A hA
  obtain ⟨Q₁, Q₂, hQ₁Poly, hQ₂Poly, hq₁, hq₂⟩ := exists_signcryptQueryBounds_of_isPPT
    F.toPrimeOrderGroupFamily hmsgLen.polynomiallyBounded hBPoly hA
  have hCDHAdv := hCDH (signcryptToCDHAdversary F v msgLen A)
    (isPPT_signcryptToCDHAdversary F v hmsgLen hA)
  exact signcryptROMOneTimeINDCPA_of_cdh_bound F v setup msgLen A hCDHAdv Q₁ Q₂
    hQ₁Poly hQ₂Poly hCDH.negligible_expected_inv_order fun n d hd =>
      ⟨hq₁ n d (hB n d hd),
        fun yA yB s r ct o ch c₁ hs hr => hq₂ n d (hB n d hd) yA yB s r ct o ch c₁ hs.le hr.le⟩

/-- **Step toward signcryption confidentiality (`#5293`, asymptotic DDH outsider one-time ROM
IND-CPA security):** since `DDH` implies `CDH` (`PrimeOrderGroupFamily.DDH.toCDH`), `DDH`
implies `SigncryptROMOneTimeINDCPA` (single-challenge outsider setting with no signcryption or
unsigncryption oracle exposed) under the same setup hypotheses. -/
theorem DecodablePrimeOrderGroupFamily.DDH.signcryptROMOneTimeINDCPA
    {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} {v : Variant}
    {msgLen : ℕ → ℕ} (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    {B : ℕ → ℕ} (hBPoly : PolynomiallyBounded B)
    (hB : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ B n) :
    SigncryptROMOneTimeINDCPA F.toPrimeOrderGroupFamily v setup msgLen :=
  DecodablePrimeOrderGroupFamily.CDH.signcryptROMOneTimeINDCPA hDDH.toCDH hmsgLen hBPoly hB

end Cslib.Crypto
