/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBSPlusSig.Word
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.QSDH
public import CslibFrontier.Crypto.Computational.Signature
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.CloseTo.UntilBad
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# EUF-CMA Security of Word-Level BBS+ Vector Signatures

This module defines the adaptive EUF-CMA game for the word-level BBS+ vector signature algorithms
in `CslibFrontier.Crypto.Computational.BBSPlusSig.Word` (handing `(d, pkWord)` to the forger via
`encProd P.G₀.encDesc encBits (d, pkWord)`), constructs the direct standard-model polynomial-time
reduction `bbsToQSDHAdversary` to the library-novel predicate `BonehBoyenSig.QSDHHard` for any fixed
vector length `r`, and proves asymptotic adaptive EUF-CMA security (`bbsVectorEufCma_of_qsdhHard`).

## Main definitions

* `Cslib.Crypto.BBSPlusSig.bbsPKUpper`: polynomial upper bound on encoded `(d, pkWord)` input
  lengths.
* `Cslib.Crypto.BBSPlusSig.bbsVectorEufCmaFixed`: fixed-group adaptive EUF-CMA experiment for
  word-level BBS+ signatures over canonical `r`-message vectors.
* `Cslib.Crypto.BBSPlusSig.bbsVectorEufCmaGame`: setup-randomized adaptive EUF-CMA security game.
* `Cslib.Crypto.BBSPlusSig.bbsToQSDHAdversary`: direct uniform strict-PPT reduction (per fixed `r`)
  turning any adaptive BBS+ forger into a `(q + 1)`-SDH solver via Type-1 / Type-2 guessing.

## Main results

* `Cslib.Crypto.BBSPlusSig.isPPT_bbsToQSDHAdversary`: strict-PPT witness for
  `bbsToQSDHAdversary` at each fixed arity `r`.
* `Cslib.Crypto.BBSPlusSig.bbsPKWord_length_le`: bit-length bound for encoded `(d, pkWord)` inputs.
* `Cslib.Crypto.BBSPlusSig.bbsVectorEufCma_mass_le`: concrete per-parameter `ℝ≥0∞` EUF-CMA mass
  bound against query-bounded forgers.
* `Cslib.Crypto.BBSPlusSig.bbsVectorEufCma_of_qsdhHard`: adaptive EUF-CMA security of word-level
  BBS+ vector signatures under `BonehBoyenSig.QSDHHard` (for fixed `r`, uniform in the security
  parameter `n` and adversary/query-bound polynomial).

## Scope

* **Standard EUF-CMA (not strong EUF-CMA):** the winning predicate checks that the forged canonical
  message vector was never submitted to the signing oracle (`!queried.contains msgWord`);
  re-randomizing an existing signature on a queried message is out of scope.
* **Fixed arity `r`:** the reduction `bbsToQSDHAdversary`, its strict-PPT certificate
  `isPPT_bbsToQSDHAdversary`, and `bbsVectorEufCma_of_qsdhHard` hold for each fixed message-vector
  arity `r : ℕ`, with polynomial runtime/query bounds depending on `r` rather than uniform in `r`.
* **Full-`ZMod q` sampling and signing remap:** `bbsVectorKeyGen` draws the exponents of
  `g₀, h₀, h_i` and the secret key `x` from full `ZMod q` (including `0`) via `P.G₀.sampleExp`, and
  `bbsVectorSign` remaps `x + eRaw ≡ 0 (mod q)` to `1 - x` (`1 / q` statistical distance from a
  uniform draw).
* **Assumption status:** security is proved relative to the library-novel predicate
  `BonehBoyenSig.QSDHHard`, with no verified primary-source theorem locator registered.
-/

public section

namespace Cslib.Crypto.BBSPlusSig

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF BonehBoyenSig

/-! ### Adaptive EUF-CMA game for word-level BBS+ vector signatures -/

/-- Fixed-group adaptive EUF-CMA experiment for word-level BBS+ vector signatures over `r`-message
vectors in `(ZMod (P.G₀.order d)) ^ r`, passing `(d, pkWord)` to the forger via
`encProd P.G₀.encDesc encBits`. -/
@[expose] noncomputable def bbsVectorEufCmaFixed (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  (ProbComp.eval (bbsVectorKeyGen P d r n)).bind fun (pkWord, skWord) =>
    (ProbOracleComp.runWith
      (fun req queried => ProbComp.eval
        (SignatureScheme.signingOracleOn (isMsgVector (P.G₀.order d) r)
          (bbsVectorSign P n d r) skWord req queried))
      (adversary n
        (encProd P.G₀.encDesc encBits (d, pkWord))) []).map fun ((msgWord, sigWord), queried) =>
      isMsgVector (P.G₀.order d) r msgWord &&
        !queried.contains msgWord &&
        bbsVectorVerify P d r pkWord msgWord sigWord

/-- Asymptotic adaptive EUF-CMA security game for word-level BBS+ vector signatures relative to
group parameter setup `setup : ℕ → PMF P.G₀.Desc`. -/
@[expose] noncomputable def bbsVectorEufCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  (setup n).bind fun d => bbsVectorEufCmaFixed P d r adversary n

private noncomputable def bbsKeyParamsOfVec (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (v : Fin (r + 3) → ZMod (P.G₀.order d)) :
    Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r :=
  toBBSParams P d r (v 0 • P.G₀.generator d) (v 1 • P.G₀.generator d)
    fun i => v ⟨i.val + 3, by omega⟩ • P.G₀.generator d

private noncomputable def bbsKeyTripleOfVec (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (v : Fin (r + 3) → ZMod (P.G₀.order d)) : GroupTripleWord :=
  let params := bbsKeyParamsOfVec P d r v
  ⟨P.G₀.encode d params.g₀, P.G₀.encode d params.h₀,
    List.ofFn fun i => P.G₀.encode d (params.h i)⟩

private noncomputable def bbsKeyPKOfVec (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (v : Fin (r + 3) → ZMod (P.G₀.order d)) : List Bool :=
  encPKPayloadWord ⟨bbsKeyTripleOfVec P d r v, P.G₁.encode d (v 2 • P.G₁.generator d)⟩

private noncomputable def bbsKeySKOfVec (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (v : Fin (r + 3) → ZMod (P.G₀.order d)) : List Bool :=
  encSKPayloadWord ⟨bbsKeyTripleOfVec P d r v, (v 2).val⟩

/-! ### Bounded list, modular polynomial, and SDH helpers for the reduction -/

private theorem evalCoeffList_neg_eq_rem {q : ℕ} (hq : 0 < q) (m : ℕ) (cs : List ℕ) :
    Polynomial.evalCoeffList (-(m : ZMod q)) (cs.map (Nat.cast : ℕ → ZMod q)) =
      ((BonehBoyenSig.polyDivLinear q m cs).2 : ZMod q) := by
  simpa [neg_add_cancel] using
    BonehBoyenSig.evalCoeffList_polyDivLinear (q := q) (m := m) hq cs (-(m : ZMod q))

private noncomputable def bbsQsdhWin (P : PairingGroupFamily) (d : P.G₀.Desc)
    (x : ZMod (P.G₀.order d)) (out : ℕ × List Bool) : Bool :=
  decide (x + (out.1 : ZMod (P.G₀.order d)) ≠ 0 ∧
    out.2 = P.G₀.encode d ((x + (out.1 : ZMod (P.G₀.order d)))⁻¹ • P.G₀.generator d))

private noncomputable def qsdhExperimentAt (P : PairingGroupFamily) (d : P.G₀.Desc)
    (qMax : ℕ) (adversary : BonehBoyenSig.QSDHAdversary P) (n : ℕ) : Game :=
  BonehBoyenSig.qsdhGame P (fun _ => qMax + 1) (fun _ => PMF.pure d) adversary n

private def omitTwoIdx (jStar j : ℕ) (xs : List ℕ) : List ℕ :=
  let afterStar := xs.eraseIdx jStar
  if j < jStar then afterStar.eraseIdx j else afterStar.eraseIdx (j - 1)

private def addScaledNat (q : ℕ) : ℕ → ℕ → List ℕ → List ℕ → ℕ
  | 0, acc, _, _ => acc % q
  | k + 1, acc, ms, ys =>
    addScaledNat q k ((acc + ms.headD 0 * ys.headD 0) % q) ms.tail ys.tail

@[local fun_prop]
private theorem computableInPolyTime_eraseIdx {α : Type} {enc : α ↪ List Bool}
    {k : α → ℕ} {xs : α → List ℕ}
    (hk : ComputableInPolyTime k enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun x => (xs x).eraseIdx (k x)) enc (encList encNat) := by
  simp_rw [List.eraseIdx_eq_take_drop_succ]
  realize_ppt

@[local fun_prop]
private theorem computableInPolyTime_omitTwoIdx {α : Type} {enc : α ↪ List Bool}
    {jStar j : α → ℕ} {xs : α → List ℕ}
    (hjStar : ComputableInPolyTime jStar enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encNat)) :
    ComputableInPolyTime (fun x => omitTwoIdx (jStar x) (j x) (xs x)) enc (encList encNat) := by
  realize_ppt [omitTwoIdx]

@[local fun_prop]
private theorem computableInPolyTime_addScaledNat {α : Type} {enc : α ↪ List Bool}
    {q acc : α → ℕ} {ms ys : α → List ℕ} :
    ∀ k : ℕ,
      ComputableInPolyTime q enc encNat →
      ComputableInPolyTime acc enc encNat →
      ComputableInPolyTime ms enc (encList encNat) →
      ComputableInPolyTime ys enc (encList encNat) →
      ComputableInPolyTime (fun x => addScaledNat (q x) k (acc x) (ms x) (ys x)) enc encNat
  | 0, hq, hacc, _, _ => by realize_ppt [addScaledNat]
  | k + 1, hq, hacc, hms, hys => by
    unfold addScaledNat
    exact computableInPolyTime_addScaledNat k hq (by realize_ppt) (by realize_ppt) (by realize_ppt)

/-! ### Reduction environment, oracle handler, and `(q + 1)`-SDH solver -/

private structure BBSRedBase (P : PairingGroupFamily) where
  n : ℕ
  d : P.G₀.Desc
  pk₁Word : List Bool
  powerWords : List (List Bool)

private enc_structure encBBSRedBase (P : PairingGroupFamily) : BBSRedBase P where
  n : encUnary,
  d : (P.G₀.encDesc),
  pk₁Word : encBits,
  powerWords : (encList encBits)

private structure BBSRedMasks where
  bg : ℕ
  gg : ℕ
  b₀ : ℕ
  g₀Exp : ℕ

private enc_structure encBBSRedMasks : BBSRedMasks where
  bg : encNat,
  gg : encNat,
  b₀ : encNat,
  g₀Exp : encNat

private structure BBSRedVecs where
  bs : List ℕ
  gs : List ℕ
  es : List ℕ
  jStar : ℕ

private enc_structure encBBSRedVecs : BBSRedVecs where
  bs : (encList encNat),
  gs : (encList encNat),
  es : (encList encNat),
  jStar : encUnary

private structure BBSRedPre where
  b : Bool
  fRoots : List ℕ
  fCoeffs : List ℕ
  pkWord : List Bool

private enc_structure encBBSRedPre : BBSRedPre where
  b : encBool,
  fRoots : (encList encNat),
  fCoeffs : (encList encNat),
  pkWord : encBits

private structure BBSRedEnv (P : PairingGroupFamily) where
  base : BBSRedBase P
  masks : BBSRedMasks
  vecs : BBSRedVecs
  pre : BBSRedPre

private enc_structure encBBSRedEnv (P : PairingGroupFamily) : BBSRedEnv P where
  base : (encBBSRedBase P),
  masks : encBBSRedMasks,
  vecs : encBBSRedVecs,
  pre : encBBSRedPre

private noncomputable def mkBBSRedHWords (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (fCoeffs : List ℕ) (powerWords : List (List Bool)) :
    ℕ → List ℕ → List ℕ → List (List Bool)
  | 0, _, _ => []
  | k + 1, bs, gs =>
    let bi := bs.headD 0
    let gi := gs.headD 0
    let hW := P.G₀.evalPowers (P.G₀.elemLenBound d) d
      (PrimeOrderGroupFamily.polyMulLinearMod (P.G₀.order d) bi gi fCoeffs) powerWords
    hW :: mkBBSRedHWords P d fCoeffs powerWords k bs.tail gs.tail

@[local fun_prop]
private theorem computableInPolyTime_mkBBSRedHWords (P : DecodablePairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → P.G₀.Desc}
    {fCoeffs : α → List ℕ} {powerWords : α → List (List Bool)} {bs gs : α → List ℕ} :
    ∀ k : ℕ,
      ComputableInPolyTime d enc P.G₀.encDesc →
      ComputableInPolyTime fCoeffs enc (encList encNat) →
      ComputableInPolyTime powerWords enc (encList encBits) →
      ComputableInPolyTime bs enc (encList encNat) →
      ComputableInPolyTime gs enc (encList encNat) →
      ComputableInPolyTime
        (fun x => mkBBSRedHWords P (d x) (fCoeffs x) (powerWords x) k (bs x) (gs x))
        enc (encList encBits)
  | 0, _, _, _, _, _ => by realize_ppt [mkBBSRedHWords]
  | k + 1, hd, hf, hp, hbs, hgs => by
    have _ := computableInPolyTime_mkBBSRedHWords P k hd hf hp
      (bs := fun x => (bs x).tail) (gs := fun x => (gs x).tail)
      (by realize_ppt) (by realize_ppt)
    realize_ppt [mkBBSRedHWords]

private noncomputable def bbsRedPrepareEnv (P : DecodablePairingGroupFamily) (r : ℕ)
    (base : BBSRedBase P.toPairingGroupFamily) (b : Bool) (jStar : ℕ)
    (exps : List ℕ) : BBSRedEnv P.toPairingGroupFamily :=
  let q := P.G₀.order base.d
  let bg := exps.headD 0 % q
  let gg := (exps.drop 1).headD 0 % q
  let b₀ := (exps.drop 2).headD 0 % q
  let g₀Exp := (exps.drop 3).headD 0 % q
  let bs := ((exps.drop 4).take r).map (· % q)
  let gs := ((exps.drop (4 + r)).take r).map (· % q)
  let qMax := base.powerWords.length - 2
  let es := ((exps.drop (4 + 2 * r)).take qMax).map (· % q)
  let fRoots := if b && (jStar < qMax) then es.eraseIdx jStar else es
  let fCoeffs := BonehBoyenSig.polyProd q 1 fRoots
  let cap := P.G₀.elemLenBound base.d
  let g₀W := P.G₀.evalPowers cap base.d
    (PrimeOrderGroupFamily.polyMulLinearMod q bg gg fCoeffs) base.powerWords
  let h₀W := P.G₀.evalPowers cap base.d
    (PrimeOrderGroupFamily.polyMulLinearMod q b₀ g₀Exp fCoeffs) base.powerWords
  let hWs := mkBBSRedHWords P base.d fCoeffs base.powerWords r bs gs
  let pkWord := encPKPayloadWord ⟨⟨g₀W, h₀W, hWs⟩, base.pk₁Word⟩
  ⟨base, ⟨bg, gg, b₀, g₀Exp⟩, ⟨bs, gs, es, jStar⟩, ⟨b, fRoots, fCoeffs, pkWord⟩⟩

private noncomputable def bbsRedHandlerPost (P : DecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (j : ℕ) (mNats : List ℕ) (sRaw : ℕ)
    (state : List (ℕ × List ℕ)) : List Bool × List (ℕ × List ℕ) :=
  let d := env.base.d
  let q := P.G₀.order d
  let qMax := env.vecs.es.length
  let sNat := sRaw % q
  let B := (env.masks.bg + sNat * env.masks.b₀ + addScaledNat q r 0 mNats env.vecs.bs) % q
  let C := (env.masks.gg + sNat * env.masks.g₀Exp + addScaledNat q r 0 mNats env.vecs.gs) % q
  let cap := P.G₀.elemLenBound d
  if env.pre.b && (j == env.vecs.jStar) && (env.vecs.jStar < qMax) then
    if B == 0 then ([], (0, mNats) :: state)
    else
      let invB := BinaryGcd.modInv B q
      let eNat := (C * invB) % q
      let hCoeffs := PrimeOrderGroupFamily.polyMulLinearMod q 0 B env.pre.fCoeffs
      let aWord := P.G₀.evalPowers cap d hCoeffs env.base.powerWords
      (encSigPayloadWord ⟨aWord, eNat, sNat⟩, (eNat, mNats) :: state)
  else
    let eNat := env.vecs.es.getD j 0 % q
    let rootsJ := if env.pre.b && (env.vecs.jStar < qMax) then
      omitTwoIdx env.vecs.jStar j env.vecs.es else env.vecs.es.eraseIdx j
    let hCoeffs := PrimeOrderGroupFamily.polyMulLinearMod q B C (BonehBoyenSig.polyProd q 1 rootsJ)
    let aWord := P.G₀.evalPowers cap d hCoeffs env.base.powerWords
    (encSigPayloadWord ⟨aWord, eNat, sNat⟩, (eNat, mNats) :: state)

private noncomputable def bbsRedHandler (P : DecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (req : Unit × List Bool)
    (state : List (ℕ × List ℕ)) : ProbComp (List Bool × List (ℕ × List ℕ)) :=
  match natListDecoder.decode req.2 with
  | none => pure ([], state)
  | some mNats =>
    let q := P.G₀.order env.base.d
    if (mNats.length == r) && mNats.all (· < q) then do
      let sRaw ← P.G₀.sampleExp env.base.n env.base.d
      return bbsRedHandlerPost P r env state.length mNats sRaw state
    else
      pure ([], state)

private noncomputable def bbsRedPost (P : DecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (out : List Bool × List Bool) :
    ℕ × List Bool :=
  let d := env.base.d
  let q := P.G₀.order d
  if bbsVectorVerify P d r env.pre.pkWord out.1 out.2 then
    match natListDecoder.decode out.1, sigPayloadDecoder.decode out.2 with
    | some mStarNats, some ⟨aStarWord, eStarNat, sStarNat⟩ =>
      let negE := (q - eStarNat % q) % q
      if P.G₁.smul (d, negE, P.G₁.encode d (P.G₁.generator d)) == env.base.pk₁Word then
        ((eStarNat + 1) % q, P.G₀.encode d (P.G₀.generator d))
      else
        let BStar :=
          (env.masks.bg + sStarNat * env.masks.b₀ + addScaledNat q r 0 mStarNats env.vecs.bs) % q
        let CStar :=
          (env.masks.gg + sStarNat * env.masks.g₀Exp + addScaledNat q r 0 mStarNats env.vecs.gs) % q
        let hCoeffs := PrimeOrderGroupFamily.polyMulLinearMod q BStar CStar env.pre.fCoeffs
        let divRes := BonehBoyenSig.polyDivLinear q eStarNat hCoeffs
        if divRes.2 == 0 then (0, [])
        else
          let qG₀ := P.G₀.evalPowers (P.G₀.elemLenBound d) d divRes.1 env.base.powerWords
          let diff := P.G₀.add (d, aStarWord, P.G₀.smul (d, q - 1, qG₀))
          let invR := BinaryGcd.modInv divRes.2 q
          (eStarNat % q, P.G₀.smul (d, invR, diff))
    | _, _ => (0, [])
  else
    (0, [])

private noncomputable def bbsRedRunAndPost (P : DecodablePairingGroupFamily) (r : ℕ)
    (adversary : Forger) (env : BBSRedEnv P.toPairingGroupFamily) : ProbComp (ℕ × List Bool) := do
  let (forged, _) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (bbsRedHandler P r env))
      (adversary env.base.n
        (encProd P.G₀.encDesc encBits (env.base.d, env.pre.pkWord)))).run []
  return bbsRedPost P r env forged

/-- Direct standard-model uniform strict-PPT reduction turning any adaptive word-level BBS+
forger into a `(q + 1)`-SDH solver for a fixed message-vector arity `r` (runtime and query bounds
depend on `r`). -/
noncomputable def bbsToQSDHAdversary (P : DecodablePairingGroupFamily) (r : ℕ)
    (adversary : Forger) : BonehBoyenSig.QSDHAdversary P.toPairingGroupFamily :=
  fun n inp => do
    let d := inp.desc
    let qMax := inp.powers.length - 2
    let b ← ProbComp.uniform Bool
    let jStar ← ProbComp.sampleDyadicIndex qMax
    let exps ← OracleComp.replicate (qMax + 2 * r + 4) (P.G₀.sampleExp n d)
    let env := bbsRedPrepareEnv P r ⟨n, d, inp.uWord, inp.powers⟩ b jStar exps
    bbsRedRunAndPost P r adversary env

/-! ### Uniform strict-PPT certificate for the reduction -/

private abbrev encBBSState : List (ℕ × List ℕ) ↪ List Bool :=
  encList (encProd encNat (encList encNat))

@[local fun_prop]
private theorem computableInPolyTime_bbsRedPrepareEnv (P : DecodablePairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun p : ((BBSRedBase P.toPairingGroupFamily × Bool) × ℕ) × List ℕ =>
        bbsRedPrepareEnv P r p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd (encBBSRedBase P.toPairingGroupFamily) encBool) encUnary)
        (encList encNat))
      (encBBSRedEnv P.toPairingGroupFamily) := by
  realize_ppt [bbsRedPrepareEnv]

@[local fun_prop]
private theorem computableInPolyTime_bbsRedHandlerPost (P : DecodablePairingGroupFamily) (r : ℕ)
    {α : Type} {enc : α ↪ List Bool}
    {env : α → BBSRedEnv P.toPairingGroupFamily}
    {j sRaw : α → ℕ} {mNats : α → List ℕ} {state : α → List (ℕ × List ℕ)}
    (henv : ComputableInPolyTime env enc (encBBSRedEnv P.toPairingGroupFamily))
    (hj : ComputableInPolyTime j enc encUnary)
    (hmNats : ComputableInPolyTime mNats enc (encList encNat))
    (hsRaw : ComputableInPolyTime sRaw enc encNat)
    (hstate : ComputableInPolyTime state enc encBBSState) :
    ComputableInPolyTime
      (fun x => bbsRedHandlerPost P r (env x) (j x) (mNats x) (sRaw x) (state x))
      enc (encProd encBits encBBSState) := by
  realize_ppt [bbsRedHandlerPost]

private theorem isPPTOn_bbsRedHandler (P : DecodablePairingGroupFamily) (r : ℕ) :
    IsPPTOn (encHandlerCall (encBBSRedEnv P.toPairingGroupFamily) encUnit encBBSState)
      (encProd encBits encBBSState)
      (fun ⟨env, req, st⟩ => bbsRedHandler P r env req st) := by
  have _ := natListDecoder.computable
  realize_ppt [bbsRedHandler]

private noncomputable def bbsRedHandlerBound (P : PairingGroupFamily)
    (env : BBSRedEnv P) (req : List Bool) : ℕ :=
  2 * P.G₀.elemLenBound env.base.d +
    4 * (encNat (P.G₀.order env.base.d)).length + 2 * req.length + 24

private theorem computableInPolyTime_bbsRedHandlerBound (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : BBSRedEnv P × List Bool => bbsRedHandlerBound P p.1 p.2)
      (encProd (encBBSRedEnv P) encBits) encUnary := by
  realize_ppt [bbsRedHandlerBound]

private theorem length_encSigPayloadWord_le {aWord : List Bool} {e s b0 bq : ℕ}
    (ha : aWord.length ≤ b0) (he : (encNat e).length ≤ bq) (hs : (encNat s).length ≤ bq) :
    (encSigPayloadWord ⟨aWord, e, s⟩).length ≤ 2 * b0 + 4 * bq + 6 := by
  rw [encSigPayloadWord_apply]
  enc_len

private theorem bbsRedHandler_preserve_step (P : DecodablePairingGroupFamily)
    (r : ℕ) (env : BBSRedEnv P.toPairingGroupFamily) (req : Unit × List Bool)
    (st : List (ℕ × List ℕ)) (res : List Bool × List (ℕ × List ℕ))
    (hres : res ∈ (ProbComp.eval (bbsRedHandler P r env req st)).support) :
    res.1.length ≤ bbsRedHandlerBound P.toPairingGroupFamily env req.2 ∧
      (encBBSState res.2).length ≤
        (encBBSState st).length + bbsRedHandlerBound P.toPairingGroupFamily env req.2 := by
  dsimp only [bbsRedHandler] at hres
  have htriv : ([] : List Bool).length ≤
      bbsRedHandlerBound P.toPairingGroupFamily env req.2 ∧
      (encBBSState st).length ≤
        (encBBSState st).length + bbsRedHandlerBound P.toPairingGroupFamily env req.2 :=
    ⟨Nat.zero_le _, Nat.le_add_right _ _⟩
  cases hm : natListDecoder.decode req.2 with
  | none =>
    simp only [hm, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    rcases hres with rfl
    exact htriv
  | some mNats =>
    rw [hm] at hres
    by_cases hc : ((mNats.length == r) && mNats.all (· < P.G₀.order env.base.d)) = true
    · dsimp only at hres
      rw [ite_eq_left hc] at hres
      supp_cases hres with ⟨sRaw, -, rfl⟩
      have hqPos : 0 < P.G₀.order env.base.d := (P.G₀.prime_order env.base.d).pos
      have hreqEq : encList encNat mNats = req.2 :=
        (natListDecoder.decode_eq_some_iff req.2 mNats).mp hm
      have hmodLen : ∀ a, (encNat (a % P.G₀.order env.base.d)).length ≤
          (encNat (P.G₀.order env.base.d)).length :=
        fun a => length_encNat_mono (Nat.mod_lt a hqPos).le
      have haLen : ∀ coeffs, (P.G₀.evalPowers (P.G₀.elemLenBound env.base.d) env.base.d
          coeffs env.base.powerWords).length ≤ P.G₀.elemLenBound env.base.d := fun coeffs =>
        (P.G₀.length_evalPowers_le _ _ _ _).trans
          (max_le (P.G₀.length_encode_le_elemLenBound _ _) le_rfl)
      have hstAdd : ∀ eNat, eNat ≤ P.G₀.order env.base.d →
          (encBBSState ((eNat, mNats) :: st)).length ≤
            (encBBSState st).length + 4 * (encNat (P.G₀.order env.base.d)).length +
              2 * req.2.length + 6 := fun eNat he => by
        have heL := length_encNat_mono he
        have hmL : (encList encNat mNats).length = req.2.length := congrArg List.length hreqEq
        simp only [encBBSState] at *
        enc_len
      dsimp only [bbsRedHandlerPost]
      split_ifs with hb h0
      · exact ⟨Nat.zero_le _, le_trans (hstAdd 0 (Nat.zero_le _))
          (by dsimp [bbsRedHandlerBound]; omega)⟩
      all_goals
        refine ⟨le_trans (length_encSigPayloadWord_le (haLen _) (hmodLen _) (hmodLen _))
            (by dsimp [bbsRedHandlerBound]; omega),
          le_trans (hstAdd _ (Nat.mod_lt _ hqPos).le) (by dsimp [bbsRedHandlerBound]; omega)⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at hres
      rcases hres with rfl
      exact htriv

private theorem isPPT_bbsRunBody (P : DecodablePairingGroupFamily)
    (r : ℕ) (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn (encBBSRedEnv P.toPairingGroupFamily)
      (encProd (encProd encBits encBits) encBBSState)
      (fun env : BBSRedEnv P.toPairingGroupFamily =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (bbsRedHandler P r env))
          (adversary env.base.n
            (encProd P.G₀.encDesc encBits (env.base.d, env.pre.pkWord)))).run []) := by
  have hn : ComputableInPolyTime (fun e : BBSRedEnv P.toPairingGroupFamily => e.base.n)
      (encBBSRedEnv P.toPairingGroupFamily) encUnary := by fun_prop
  have hpk : ComputableInPolyTime
      (fun e : BBSRedEnv P.toPairingGroupFamily =>
        encProd P.G₀.encDesc encBits (e.base.d, e.pre.pkWord))
      (encBBSRedEnv P.toPairingGroupFamily) encBits := by
    have hpair : ComputableInPolyTime
        (fun e : BBSRedEnv P.toPairingGroupFamily => (e.base.d, e.pre.pkWord))
        (encBBSRedEnv P.toPairingGroupFamily) (encProd P.G₀.encDesc encBits) := by fun_prop
    exact hpair.encoding_comp
  exact hadv.run_interpret_preprocess (hn.prod hpk) (isPPTOn_bbsRedHandler P r)
    (ComputableInPolyTime.const ([] : List (ℕ × List ℕ)))
    (fun _ _ => True) (fun _ => trivial)
    (computableInPolyTime_bbsRedHandlerBound P.toPairingGroupFamily)
    (fun env req st _ res hres =>
      ⟨trivial, bbsRedHandler_preserve_step P r env req st res hres⟩)

private theorem computableInPolyTime_bbsRedPost (P : DecodablePairingGroupFamily) (r : ℕ) :
    ComputableInPolyTime
      (fun p : BBSRedEnv P.toPairingGroupFamily × ((List Bool × List Bool) × List (ℕ × List ℕ)) =>
        bbsRedPost P r p.1 p.2.1)
      (encProd (encBBSRedEnv P.toPairingGroupFamily)
        (encProd (encProd encBits encBits) encBBSState))
      (encProd encNat encBits) := by
  have _ := natListDecoder.computable
  have _ := sigPayloadDecoder.computable
  realize_ppt [bbsRedPost]

private theorem isPPTOn_bbsRedRunAndPost (P : DecodablePairingGroupFamily)
    (r : ℕ) (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn (encBBSRedEnv P.toPairingGroupFamily) (encProd encNat encBits)
      (bbsRedRunAndPost P r adversary) := by
  have _ := isPPT_bbsRunBody P r adversary hadv
  have _ := computableInPolyTime_bbsRedPost P r
  unfold bbsRedRunAndPost
  realize_ppt

/-- `bbsToQSDHAdversary` is uniformly strict PPT (for each fixed arity `r`, with polynomial bounds
depending on `r`) whenever the input word forger is uniform oracle PPT. -/
theorem isPPT_bbsToQSDHAdversary (P : DecodablePairingGroupFamily) (r : ℕ) (adversary : Forger)
    (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    BonehBoyenSig.QSDHAdversary.IsPPT (bbsToQSDHAdversary P r adversary) := by
  have _ := isPPTOn_bbsRedRunAndPost P r adversary hadv
  unfold BonehBoyenSig.QSDHAdversary.IsPPT
  realize_ppt [bbsToQSDHAdversary]

/-! ### Length bounds and algebraic extraction lemmas -/

/-- Polynomial upper bound on the encoded BBS+ public-key length as a function of encoding
parameters `(c₀, c₁, d₀, d₁)`, message-vector arity `r`, and group-description length `L`. -/
@[expose] def bbsPKUpper (c₀ c₁ d₀ d₁ r L : ℕ) : ℕ :=
  let B₀ := c₀ * (L + 1) ^ d₀
  let B₁ := c₁ * (L + 1) ^ d₁
  2 * L + 2 + (2 * (2 * B₀ + 2 * (2 * B₀ + r * (2 * B₀ + 1) + 2) + 2) + B₁ + 2)

/-- Length upper bound on an encoded `(d, pkWord)` pair fed to a BBS+ forger when group
element encodings at descriptor `d` satisfy polynomial bounds `(c₀, d₀)` and `(c₁, d₁)`. -/
theorem bbsPKWord_length_le (P : PairingGroupFamily) {c₀ c₁ d₀ d₁ : ℕ}
    (d : P.G₀.Desc)
    (hbound₀ : ∀ u : P.G₀.Carrier d,
      (P.G₀.encode d u).length ≤ c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀)
    (hbound₁ : ∀ u : P.G₁.Carrier d,
      (P.G₁.encode d u).length ≤ c₁ * ((P.G₀.encDesc d).length + 1) ^ d₁)
    (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (pk₁ : P.G₁.Carrier d) :
    (encProd P.G₀.encDesc encBits (d, encPKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
        List.ofFn fun i => P.G₀.encode d (h i)⟩, P.G₁.encode d pk₁⟩)).length ≤
      bbsPKUpper c₀ c₁ d₀ d₁ r (P.G₀.encDesc d).length := by
  let B₀ := c₀ * ((P.G₀.encDesc d).length + 1) ^ d₀
  have hg₀ := hbound₀ g₀
  have hh₀ := hbound₀ h₀
  have hpk := hbound₁ pk₁
  have hh := length_encList_le encBits (List.ofFn fun i : Fin r => P.G₀.encode d (h i)) (b := B₀)
    fun w hw => by
      rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩
      exact hbound₀ (h i)
  simp only [List.length_ofFn] at hh
  unfold bbsPKUpper
  dsimp only [B₀] at hh
  enc_len [encPKPayloadWord_apply, encGroupTripleWord_apply]

private theorem addScaledNat_zmod_cast {q : ℕ} [NeZero q] :
    ∀ (k acc : ℕ) (ms ys : List ℕ),
      ((addScaledNat q k acc ms ys : ℕ) : ZMod q) =
        (acc : ZMod q) + ∑ i : Fin k, (ms.getD i.val 0 : ZMod q) * (ys.getD i.val 0 : ZMod q)
  | 0, acc, _, _ => by simp [addScaledNat, ZMod.natCast_mod]
  | k + 1, acc, ms, ys => by
    rw [addScaledNat, addScaledNat_zmod_cast k _ ms.tail ys.tail,
      Fin.sum_univ_succ, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    have hhd : ∀ xs : List ℕ, xs.headD 0 = xs.getD 0 0 := fun xs => by cases xs <;> simp
    have htail : ∀ (xs : List ℕ) (i : Fin k), xs.tail.getD i.val 0 = xs.getD i.succ.val 0 :=
      fun xs i => by cases xs <;> simp [List.getD]
    simp only [hhd, htail, Fin.val_zero]
    ring

private theorem eraseIdx_prod_roots {q : ℕ} (x : ZMod q) :
    ∀ (k : ℕ) (xs : List ℕ), k < xs.length →
      (x + (xs.getD k 0 : ZMod q)) * ((xs.eraseIdx k).map fun (t : ℕ) => x + (t : ZMod q)).prod =
        (xs.map fun (t : ℕ) => x + (t : ZMod q)).prod
  | _, [], h => by simp at h
  | 0, a :: xs, _ => by simp [List.getD]
  | k + 1, a :: xs, h => by
    have ih := eraseIdx_prod_roots x k xs (by simpa using h)
    have hget : (a :: xs).getD (k + 1) 0 = xs.getD k 0 := by simp [List.getD]
    rw [hget, List.eraseIdx_cons_succ]
    change (x + (xs.getD k 0 : ZMod q)) *
        ((x + (a : ZMod q)) * ((xs.eraseIdx k).map fun (t : ℕ) => x + (t : ZMod q)).prod) =
      (x + (a : ZMod q)) * (xs.map fun (t : ℕ) => x + (t : ZMod q)).prod
    rw [← mul_assoc, mul_comm (x + (xs.getD k 0 : ZMod q)) (x + (a : ZMod q)), mul_assoc, ih]

private theorem omitTwoIdx_prod_roots {q : ℕ} (x : ZMod q) {jStar j : ℕ} {xs : List ℕ}
    (hjStar : jStar < xs.length) (hj : j < xs.length) (hne : j ≠ jStar) :
    (x + (xs.getD j 0 : ZMod q)) *
        ((omitTwoIdx jStar j xs).map fun (t : ℕ) => x + (t : ZMod q)).prod =
      ((xs.eraseIdx jStar).map fun (t : ℕ) => x + (t : ZMod q)).prod := by
  have hlen : (xs.eraseIdx jStar).length = xs.length - 1 := List.length_eraseIdx_of_lt hjStar
  dsimp only [omitTwoIdx]
  by_cases hlt : j < jStar
  · simp only [hlt, ↓reduceIte]
    have hj' : j < (xs.eraseIdx jStar).length := by omega
    have hget : (xs.eraseIdx jStar).getD j 0 = xs.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj]
      simp only [Option.getD_some, List.getElem_eraseIdx_of_lt hj' hlt]
    rw [← hget]
    exact eraseIdx_prod_roots x j (xs.eraseIdx jStar) hj'
  · have hj' : j - 1 < (xs.eraseIdx jStar).length := by omega
    simp only [hlt, ↓reduceIte]
    have hget : (xs.eraseIdx jStar).getD (j - 1) 0 = xs.getD j 0 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj]
      simp only [Option.getD_some, List.getElem_eraseIdx_of_ge hj' (by omega : jStar ≤ j - 1)]
      congr 1; omega
    rw [← hget]
    exact eraseIdx_prod_roots x (j - 1) (xs.eraseIdx jStar) hj'

private theorem evalPowers_polyMulLinearMod (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {qMax : ℕ} (x : ZMod (P.G₀.order d)) (a b : ℕ) (roots : List ℕ)
    (hlen : roots.length ≤ qMax) (powerWords : List (List Bool))
    (hpows : powerWords = P.G₀.powerTable d (qMax + 1) x) :
    let q := P.G₀.order d
    P.G₀.evalPowers (P.G₀.elemLenBound d) d
        (PrimeOrderGroupFamily.polyMulLinearMod q a b (BonehBoyenSig.polyProd q 1 roots))
        powerWords =
      P.G₀.encode d
        (((roots.map fun (t : ℕ) => x + (t : ZMod q)).prod * ((a : ZMod q) * x + (b : ZMod q))) •
          P.G₀.generator d) := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have : NeZero (P.G₀.order d) := ⟨hq.ne'⟩
  have hlenM :
      (PrimeOrderGroupFamily.polyMulLinearMod (P.G₀.order d) a b
        (BonehBoyenSig.polyProd (P.G₀.order d) 1 roots)).length ≤ powerWords.length := by
    have h1 := PrimeOrderGroupFamily.length_polyMulLinearMod_le (P.G₀.order d) a b
      (BonehBoyenSig.polyProd (P.G₀.order d) 1 roots)
    have h2 := BonehBoyenSig.polyProd_length_le (P.G₀.order d) 1 roots
    rw [hpows, PrimeOrderGroupFamily.length_powerTable]
    omega
  dsimp only
  rw [P.G₀.evalPowers_eq_encode (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
      _ powerWords x (P.G₀.generator d) hlenM fun j hj => by
        subst hpows; exact P.G₀.getElem_powerTable d (qMax + 1) x _,
    PrimeOrderGroupFamily.evalCoeffList_polyMulLinearMod, BonehBoyenSig.evalCoeffList_polyProd hq]
  congr 2
  simp only [Nat.cast_one, one_mul]
  ring

private theorem mkBBSRedHWords_eq_ofFn (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {qMax : ℕ} (x : ZMod (P.G₀.order d)) (roots : List ℕ) (hlen : roots.length ≤ qMax)
    (powerWords : List (List Bool))
    (hpows : powerWords = P.G₀.powerTable d (qMax + 1) x) :
    ∀ (k : ℕ) (bs gs : List ℕ),
      let q := P.G₀.order d
      let fVal := (roots.map fun (t : ℕ) => x + (t : ZMod q)).prod
      mkBBSRedHWords P d (BonehBoyenSig.polyProd q 1 roots) powerWords k bs gs =
        List.ofFn fun i : Fin k =>
          P.G₀.encode d ((fVal * ((bs.getD i.val 0 : ZMod q) * x + (gs.getD i.val 0 : ZMod q))) •
            P.G₀.generator d)
  | 0, _, _ => by simp [mkBBSRedHWords]
  | k + 1, bs, gs => by
    simp only [mkBBSRedHWords, List.ofFn_succ, List.cons.injEq]
    refine ⟨?_, ?_⟩
    · have hhd : ∀ xs : List ℕ, xs.headD 0 = xs.getD 0 0 := fun xs => by cases xs <;> simp
      simp only [hhd]
      exact evalPowers_polyMulLinearMod P d x (bs.getD 0 0) (gs.getD 0 0) roots hlen
        powerWords hpows
    · rw [mkBBSRedHWords_eq_ofFn P d x roots hlen powerWords hpows k bs.tail gs.tail]
      refine congrArg List.ofFn (funext fun i => ?_)
      have htail : ∀ xs : List ℕ, xs.tail.getD i.val 0 = xs.getD i.succ.val 0 := fun xs => by
        cases xs <;> simp [List.getD]
      rw [htail bs, htail gs]

private noncomputable def bbsRedParamsOf (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x fVal bg gg b₀ g₀Exp : ZMod (P.G₀.order d)) (bs gs : Fin r → ZMod (P.G₀.order d)) :
    Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r :=
  toBBSParams P d r ((fVal * (bg * x + gg)) • P.G₀.generator d)
    ((fVal * (b₀ * x + g₀Exp)) • P.G₀.generator d)
    fun i => (fVal * (bs i * x + gs i)) • P.G₀.generator d

private theorem msgCommit_bbsRedParamsOf (P : PairingGroupFamily) (d : P.G₀.Desc) (r : ℕ)
    (x fVal bg gg b₀ g₀Exp : ZMod (P.G₀.order d)) (bs gs : Fin r → ZMod (P.G₀.order d))
    (s : ZMod (P.G₀.order d)) (m : Fin r → ZMod (P.G₀.order d)) :
    msgCommit (bbsRedParamsOf P d r x fVal bg gg b₀ g₀Exp bs gs) s m =
      (fVal * ((bg + s * b₀ + ∑ i : Fin r, m i * bs i) * x +
        (gg + s * g₀Exp + ∑ i : Fin r, m i * gs i))) • P.G₀.generator d := by
  dsimp only [msgCommit, bbsRedParamsOf, toBBSParams]
  simp only [smul_smul, ← Finset.sum_smul, ← add_smul]
  congr 1
  have hs : (∑ i : Fin r, m i * (fVal * (bs i * x + gs i))) =
      ∑ i : Fin r, (fVal * x * (m i * bs i) + fVal * (m i * gs i)) := by
    congr 1 with i
    ring
  rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private theorem bbsRedPrepareEnv_fRoots_len (P : DecodablePairingGroupFamily) (r : ℕ)
    (base : BBSRedBase P.toPairingGroupFamily) (b : Bool) (jStar : ℕ) (exps : List ℕ) :
    (bbsRedPrepareEnv P r base b jStar exps).pre.fRoots.length ≤ base.powerWords.length - 2 := by
  dsimp only [bbsRedPrepareEnv]
  have hesLen : (((exps.drop (4 + 2 * r)).take (base.powerWords.length - 2)).map
      (· % P.G₀.order base.d)).length ≤ base.powerWords.length - 2 := by
    simp only [List.length_map, List.length_take]
    exact Nat.min_le_left _ _
  split_ifs
  · exact (List.length_eraseIdx_le _ _).trans hesLen
  · exact hesLen

private theorem bbsRedPrepareEnv_fRoots_len_powerTable (P : DecodablePairingGroupFamily)
    (r n : ℕ) (d : P.G₀.Desc) (qMax : ℕ) (x : ZMod (P.G₀.order d))
    (b : Bool) (jStar : ℕ) (exps : List ℕ) :
    (bbsRedPrepareEnv P r ⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
      P.G₀.powerTable d (qMax + 1) x⟩ b jStar exps).pre.fRoots.length ≤ qMax := by
  have h := bbsRedPrepareEnv_fRoots_len P r ⟨n, d, P.G₁.encode d (x • P.G₁.generator d),
    P.G₀.powerTable d (qMax + 1) x⟩ b jStar exps
  simpa [PrimeOrderGroupFamily.length_powerTable] using h

private theorem bbsRedPrepareEnv_pkWord (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d))
    (b : Bool) (jStar : ℕ) (exps : List ℕ) :
    let pk₁Word := P.G₁.encode d (x • P.G₁.generator d)
    let powerWords := P.G₀.powerTable d (qMax + 1) x
    let env := bbsRedPrepareEnv P r ⟨n, d, pk₁Word, powerWords⟩ b jStar exps
    let fVal := (env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod (P.G₀.order d))).prod
    let params := bbsRedParamsOf P.toPairingGroupFamily d r x fVal
      env.masks.bg env.masks.gg env.masks.b₀ env.masks.g₀Exp
      (fun i => (env.vecs.bs.getD i.val 0 : ZMod (P.G₀.order d)))
      (fun i => (env.vecs.gs.getD i.val 0 : ZMod (P.G₀.order d)))
    env.pre.pkWord = encPKPayloadWord ⟨⟨P.G₀.encode d params.g₀, P.G₀.encode d params.h₀,
      List.ofFn fun i => P.G₀.encode d (params.h i)⟩, pk₁Word⟩ := by
  intro pk₁Word powerWords env fVal params
  have hlen := bbsRedPrepareEnv_fRoots_len_powerTable P r n d qMax x b jStar exps
  have hg₀ := evalPowers_polyMulLinearMod P d x env.masks.bg env.masks.gg env.pre.fRoots
    hlen powerWords rfl
  have hh₀ := evalPowers_polyMulLinearMod P d x env.masks.b₀ env.masks.g₀Exp env.pre.fRoots
    hlen powerWords rfl
  have hhW := mkBBSRedHWords_eq_ofFn P d x env.pre.fRoots hlen powerWords rfl
    r env.vecs.bs env.vecs.gs
  dsimp only [env, bbsRedPrepareEnv] at hg₀ hh₀ hhW ⊢
  rw [hg₀, hh₀, hhW]
  rfl

private theorem bbsRedPost_negE_chk (P : PairingGroupFamily) (d : P.G₀.Desc)
    (x eStar : ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let negE := (q - eStar.val % q) % q
    (P.G₁.smul (d, negE, P.G₁.encode d (P.G₁.generator d)) ==
        P.G₁.encode d (x • P.G₁.generator d)) = decide (x + eStar = 0) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  have hnegE : ((((P.G₀.order d - eStar.val % P.G₀.order d) % P.G₀.order d) : ℕ) :
      ZMod (P.G₀.order d)) = -eStar := by
    rw [ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_zmod_val]
  dsimp only
  rw [P.G₁.smul_encode, hnegE]
  by_cases hxe : x + eStar = 0
  · rw [show -eStar = x by linear_combination -hxe]; simp [hxe]
  · have hne : P.G₁.encode d (-eStar • P.G₁.generator d) ≠
        P.G₁.encode d (x • P.G₁.generator d) := fun h =>
      hxe (by linear_combination -(P.G₁.toFamily.smul_generator_injective d
        (P.G₁.encode_injective d h)))
    rw [beq_false_of_ne hne]; simp [hxe]

private theorem bbsRedPost_qsdhWin_of_rem_ne (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d))
    (b : Bool) (jStar : ℕ) (exps : List ℕ)
    {mStar : Fin r → ZMod (P.G₀.order d)} {aStar : P.G₀.Carrier d}
    {eStar sStar : ZMod (P.G₀.order d)} :
    let q := P.G₀.order d
    let pk₁Word := P.G₁.encode d (x • P.G₁.generator d)
    let powerWords := P.G₀.powerTable d (qMax + 1) x
    let env := bbsRedPrepareEnv P r ⟨n, d, pk₁Word, powerWords⟩ b jStar exps
    let mNats := List.ofFn fun i : Fin r => (mStar i).val
    let BNat := (env.masks.bg + sStar.val * env.masks.b₀ +
      addScaledNat q r 0 mNats env.vecs.bs) % q
    let CNat := (env.masks.gg + sStar.val * env.masks.g₀Exp +
      addScaledNat q r 0 mNats env.vecs.gs) % q
    let divRes := BonehBoyenSig.polyDivLinear q eStar.val
      (PrimeOrderGroupFamily.polyMulLinearMod q BNat CNat env.pre.fCoeffs)
    let fVal := (env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod q)).prod
    let params := bbsRedParamsOf P.toPairingGroupFamily d r x fVal
      env.masks.bg env.masks.gg env.masks.b₀ env.masks.g₀Exp
      (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
      (fun i => (env.vecs.gs.getD i.val 0 : ZMod q))
    Verify params (x • P.G₁.generator d) mStar ⟨aStar, eStar, sStar⟩ →
    x + eStar ≠ 0 →
    (BNat : ZMod q) = env.masks.bg + sStar * env.masks.b₀ +
      ∑ i : Fin r, mStar i * (env.vecs.bs.getD i.val 0 : ZMod q) →
    (CNat : ZMod q) = env.masks.gg + sStar * env.masks.g₀Exp +
      ∑ i : Fin r, mStar i * (env.vecs.gs.getD i.val 0 : ZMod q) →
    divRes.2 ≠ 0 →
    bbsQsdhWin P.toPairingGroupFamily d x
      (eStar.val % q, P.G₀.smul (d, BinaryGcd.modInv divRes.2 q,
        P.G₀.add (d, P.G₀.encode d aStar,
          P.G₀.smul (d, q - 1, P.G₀.evalPowers (P.G₀.elemLenBound d) d divRes.1 powerWords)))) =
      true := by
  intro q pk₁Word powerWords env mNats BNat CNat divRes fVal params hver hxe hB hC hremNat
  have hprime : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hqPos : 0 < q := hprime.elim.pos
  have : NeZero q := ⟨hqPos.ne'⟩
  have hlenQ : divRes.1.length ≤ powerWords.length := by
    have h1 := bbsRedPrepareEnv_fRoots_len_powerTable P r n d qMax x b jStar exps
    have hdLen := BonehBoyenSig.polyDivLinear_quot_length_le (q := q) (m := eStar.val)
      (PrimeOrderGroupFamily.polyMulLinearMod q BNat CNat env.pre.fCoeffs)
    have hmLen := PrimeOrderGroupFamily.length_polyMulLinearMod_le q BNat CNat env.pre.fCoeffs
    have hpLen := BonehBoyenSig.polyProd_length_le q 1 env.pre.fRoots
    have hpwLen : powerWords.length = qMax + 2 := PrimeOrderGroupFamily.length_powerTable _ _ _ _
    change env.pre.fRoots.length ≤ qMax at h1
    change (BonehBoyenSig.polyDivLinear q eStar.val
      (PrimeOrderGroupFamily.polyMulLinearMod q BNat CNat env.pre.fCoeffs)).1.length ≤ _
    change env.pre.fCoeffs.length ≤ env.pre.fRoots.length + 1 at hpLen
    omega
  have hqG₀ : P.G₀.evalPowers (P.G₀.elemLenBound d) d divRes.1 powerWords =
      P.G₀.encode d (Polynomial.evalCoeffList x (divRes.1.map (Nat.cast : ℕ → ZMod q)) •
        P.G₀.generator d) :=
    P.G₀.evalPowers_eq_encode (P.G₀.elemLenBound d) d (P.G₀.length_encode_le_elemLenBound d)
      divRes.1 powerWords x (P.G₀.generator d) hlenQ fun j hj => by
        simpa [powerWords] using P.G₀.getElem_powerTable d (qMax + 1) x (hj.trans_le hlenQ)
  have hdivId : Polynomial.evalCoeffList x (divRes.1.map (Nat.cast : ℕ → ZMod q)) * (x + eStar) +
      (divRes.2 : ZMod q) = fVal * ((BNat : ZMod q) * x + (CNat : ZMod q)) := by
    have hd := BonehBoyenSig.evalCoeffList_polyDivLinear (q := q) (m := eStar.val) hqPos
      (PrimeOrderGroupFamily.polyMulLinearMod q BNat CNat env.pre.fCoeffs) x
    rw [ZMod.natCast_zmod_val, mul_comm (x + eStar)] at hd
    rw [← hd, PrimeOrderGroupFamily.evalCoeffList_polyMulLinearMod,
      show env.pre.fCoeffs = BonehBoyenSig.polyProd q 1 env.pre.fRoots from rfl,
      BonehBoyenSig.evalCoeffList_polyProd hqPos]
    simp only [Nat.cast_one, one_mul]; rw [mul_comm]
  have hdiff : P.G₀.add (d, P.G₀.encode d aStar, P.G₀.smul (d, q - 1,
      P.G₀.evalPowers (P.G₀.elemLenBound d) d divRes.1 powerWords)) =
      P.G₀.encode d (((x + eStar)⁻¹ * (divRes.2 : ZMod q)) • P.G₀.generator d) := by
    have haEq : aStar = (x + eStar)⁻¹ • msgCommit params sStar mStar := by
      simpa [signVal] using congrArg Sig.A (eq_signVal_of_verify params
        (fun u hu => P.pair_right_generator_injective d
          (by simpa [params, bbsRedParamsOf, toBBSParams] using hu))
        x mStar ⟨aStar, eStar, sStar⟩ hxe hver)
    have hcomm := msgCommit_bbsRedParamsOf P.toPairingGroupFamily d r x fVal
      env.masks.bg env.masks.gg env.masks.b₀ env.masks.g₀Exp
      (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
      (fun i => (env.vecs.gs.getD i.val 0 : ZMod q)) sStar mStar
    rw [hqG₀, P.G₀.smul_encode, P.G₀.add_encode, haEq, hcomm, smul_smul,
      ZMod.natCast_self_sub_one, smul_smul, ← add_smul]
    congr 1
    rw [← hB, ← hC, ← hdivId, mul_add,
      mul_left_comm _ (Polynomial.evalCoeffList x (divRes.1.map (Nat.cast : ℕ → ZMod q))),
      inv_mul_cancel₀ hxe, mul_one, neg_one_mul, add_right_comm, add_neg_cancel, zero_add]
  have hcop : Nat.Coprime divRes.2 q :=
    (hprime.elim.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hremNat)
        (BonehBoyenSig.polyDivLinear_rem_lt (q := q) (m := eStar.val) hqPos _))).symm
  have hinvR : ((BinaryGcd.modInv divRes.2 q : ℕ) : ZMod q) * (divRes.2 : ZMod q) = 1 := by
    have hremZ : (divRes.2 : ZMod q) ≠ 0 :=
      (ZMod.natCast_eq_zero_iff divRes.2 q).not.mpr (hprime.elim.coprime_iff_not_dvd.mp hcop.symm)
    rw [BinaryGcd.modInv_eq_zmod_inv_val hqPos hcop, ZMod.natCast_zmod_val, inv_mul_cancel₀ hremZ]
  have houtA : ((BinaryGcd.modInv divRes.2 q : ℕ) : ZMod q) *
      ((x + eStar)⁻¹ * (divRes.2 : ZMod q)) = (x + eStar)⁻¹ := by
    rw [← mul_assoc, mul_comm _ (x + eStar)⁻¹, mul_assoc, hinvR, mul_one]
  simpa [bbsQsdhWin, hdiff, P.G₀.smul_encode, smul_smul, houtA] using hxe

private theorem bbsRedPost_qsdhWin_of_verify (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d))
    (b : Bool) (jStar : ℕ) (exps : List ℕ)
    {mStar : Fin r → ZMod (P.G₀.order d)} {aStar : P.G₀.Carrier d}
    {eStar sStar : ZMod (P.G₀.order d)} :
    let q := P.G₀.order d
    let pk₁Word := P.G₁.encode d (x • P.G₁.generator d)
    let powerWords := P.G₀.powerTable d (qMax + 1) x
    let env := bbsRedPrepareEnv P r ⟨n, d, pk₁Word, powerWords⟩ b jStar exps
    let fVal := (env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod q)).prod
    let params := bbsRedParamsOf P.toPairingGroupFamily d r x fVal
      env.masks.bg env.masks.gg env.masks.b₀ env.masks.g₀Exp
      (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
      (fun i => (env.vecs.gs.getD i.val 0 : ZMod q))
    let BStar : ZMod q := env.masks.bg + sStar * env.masks.b₀ +
      ∑ i : Fin r, mStar i * (env.vecs.bs.getD i.val 0 : ZMod q)
    let CStar : ZMod q := env.masks.gg + sStar * env.masks.g₀Exp +
      ∑ i : Fin r, mStar i * (env.vecs.gs.getD i.val 0 : ZMod q)
    let msgWord := encodeMsgVector mStar
    let sigWord := encSigPayloadWord ⟨P.G₀.encode d aStar, eStar.val, sStar.val⟩
    Verify params (x • P.G₁.generator d) mStar ⟨aStar, eStar, sStar⟩ →
    (x + eStar = 0 ∨ (BStar * (-eStar) + CStar) *
      (env.pre.fRoots.map fun (t : ℕ) => (t : ZMod q) - eStar).prod ≠ 0) →
    bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (msgWord, sigWord)) = true := by
  intro q pk₁Word powerWords env fVal params BStar CStar msgWord sigWord hver hok
  have hprime : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hqPos : 0 < q := hprime.elim.pos
  have : NeZero q := ⟨hqPos.ne'⟩
  have hverW : bbsVectorVerify P d r env.pre.pkWord msgWord sigWord = true := by
    rw [bbsRedPrepareEnv_pkWord P r n d (qMax := qMax) x b jStar exps]
    exact (bbsVectorVerify_encode_iff P d r params.g₀ params.h₀ params.h
      (x • P.G₁.generator d) mStar ⟨aStar, eStar, sStar⟩).mpr hver
  dsimp only [bbsRedPost]
  rw [show env.base.d = d from rfl,
    show env.base.pk₁Word = P.G₁.encode d (x • P.G₁.generator d) from rfl,
    show env.base.powerWords = powerWords from rfl, hverW]
  simp only [↓reduceIte, msgWord, encodeMsgVector, sigWord,
    natListDecoder.decode_enc, sigPayloadDecoder.decode_enc,
    bbsRedPost_negE_chk P.toPairingGroupFamily d x eStar]
  by_cases hxe : x + eStar = 0
  · have h1 : x + (((eStar.val + 1) % P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) = 1 := by
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      linear_combination hxe
    simp only [decide_eq_true hxe, ↓reduceIte, bbsQsdhWin, h1, inv_one, one_smul, decide_eq_true_eq]
    exact ⟨one_ne_zero, trivial⟩
  · have hremNZ : (BStar * (-eStar) + CStar) *
        (env.pre.fRoots.map fun (t : ℕ) => (t : ZMod q) - eStar).prod ≠ 0 :=
      hok.resolve_left hxe
    let mNats := List.ofFn fun i : Fin r => (mStar i).val
    let BNat := (env.masks.bg + sStar.val * env.masks.b₀ +
      addScaledNat q r 0 mNats env.vecs.bs) % q
    let CNat := (env.masks.gg + sStar.val * env.masks.g₀Exp +
      addScaledNat q r 0 mNats env.vecs.gs) % q
    have hgetM : ∀ i : Fin r, (mNats.getD i.val 0 : ZMod q) = mStar i := fun i => by
      simp [mNats, List.getD_eq_getElem?_getD]
    have hB : (BNat : ZMod q) = BStar := by
      simp only [BNat, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_zmod_val, addScaledNat_zmod_cast, hgetM, Nat.cast_zero, zero_add]
      rfl
    have hC : (CNat : ZMod q) = CStar := by
      simp only [CNat, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_zmod_val, addScaledNat_zmod_cast, hgetM, Nat.cast_zero, zero_add]
      rfl
    let hCoeffs := PrimeOrderGroupFamily.polyMulLinearMod q BNat CNat env.pre.fCoeffs
    let divRes := BonehBoyenSig.polyDivLinear q eStar.val hCoeffs
    have hremCast : (divRes.2 : ZMod q) = (BStar * (-eStar) + CStar) *
        (env.pre.fRoots.map fun (t : ℕ) => (t : ZMod q) - eStar).prod := by
      have hf : Polynomial.evalCoeffList (-eStar) (env.pre.fCoeffs.map (Nat.cast : ℕ → ZMod q)) =
          (env.pre.fRoots.map fun (t : ℕ) => (t : ZMod q) - eStar).prod := by
        dsimp only [env, bbsRedPrepareEnv]
        rw [BonehBoyenSig.evalCoeffList_polyProd hqPos]
        simp only [Nat.cast_one, one_mul]
        exact congrArg List.prod (List.map_congr_left fun t _ =>
          (sub_eq_neg_add (t : ZMod q) eStar).symm)
      rw [← ZMod.natCast_zmod_val eStar, ← evalCoeffList_neg_eq_rem hqPos eStar.val hCoeffs,
        ZMod.natCast_zmod_val, PrimeOrderGroupFamily.evalCoeffList_polyMulLinearMod,
        hB, hC, hf, mul_comm]
    have hremNat : divRes.2 ≠ 0 := fun h0 => by
      rw [h0, Nat.cast_zero] at hremCast
      exact hremNZ hremCast.symm
    have hrem' := hremNat
    dsimp -zetaDelta only [divRes, hCoeffs, BNat, CNat, mNats, q] at hrem'
    simp only [decide_eq_false hxe, beq_false_of_ne hrem', Bool.false_eq_true, ↓reduceIte]
    exact bbsRedPost_qsdhWin_of_rem_ne P r n d x b jStar exps hver hxe hB hC hremNat

/-! ### Statistical oracle hops and tape equivalence -/

private noncomputable def bbsUniformFunctionOracle (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) (req : Unit × List Bool) :
    StateT (List (ZMod (P.G₀.order d) × List Bool)) PMF (List Bool) := fun queried =>
  let q := P.G₀.order d
  match decodeMsgVector q r req.2 with
  | none => PMF.pure ([], queried)
  | some m =>
    (PMF.uniformOfFintype (ZMod q)).bind fun e =>
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
        if x + e = 0 then ([], (e, req.2) :: queried)
        else
          let s : ZMod q := (sRaw : ZMod q)
          (encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e s).A, e.val, s.val⟩,
            (e, req.2) :: queried)

private noncomputable def bbsUniformWordGame (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (Fin (r + 3) → ZMod q)).bind fun v =>
    let x := v 2
    let params := bbsKeyParamsOfVec P.toPairingGroupFamily d r v
    let pkWord := bbsKeyPKOfVec P.toPairingGroupFamily d r v
    (ProbOracleComp.runWith (bbsUniformFunctionOracle P n d r params x)
      (adversary n
        (encProd P.G₀.encDesc encBits (d, pkWord))) []).map fun ((msgWord, sigWord), queried) =>
      isMsgVector q r msgWord &&
        !((queried.map Prod.snd).contains msgWord) &&
        bbsVectorVerify P d r pkWord msgWord sigWord

private theorem bbsUniformFunctionOracle_closeTo_signing (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ) (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
    (x : ZMod (P.G₀.order d)) (req : Unit × List Bool)
    (st : List (ZMod (P.G₀.order d) × List Bool)) :
    let q := P.G₀.order d
    let params := toBBSParams P.toPairingGroupFamily d r g₀ h₀ h
    let skWord := encSKPayloadWord ⟨⟨P.G₀.encode d g₀, P.G₀.encode d h₀,
      List.ofFn fun i => P.G₀.encode d (h i)⟩, x.val⟩
    CloseTo ((bbsUniformFunctionOracle P n d r params x req st).map
        (Prod.map id (List.map Prod.snd)))
      (ProbComp.eval (SignatureScheme.signingOracleOn (isMsgVector q r)
        (bbsVectorSign P n d r) skWord req (st.map Prod.snd)))
      ((1 / 2 ^ n + 1 / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q params skWord
  dsimp only [bbsUniformFunctionOracle, SignatureScheme.signingOracleOn]
  rw [isMsgVector_eq_isSome_decodeMsgVector]
  cases hm : decodeMsgVector q r req.2 with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.pure_map]
    exact (CloseTo.refl _).mono bot_le
  | some m =>
    let f (e : ZMod q) : PMF (List Bool × List (List Bool)) :=
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
        if x + e = 0 then ([], req.2 :: st.map Prod.snd)
        else (encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
          e.val, (sRaw : ZMod q).val⟩, req.2 :: st.map Prod.snd)
    let g (z : ZMod q) : PMF (List Bool × List (List Bool)) :=
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
        let e := (if z + x = 0 then 1 else z + x) - x
        (encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
          e.val, (sRaw : ZMod q).val⟩, req.2 :: st.map Prod.snd)
    have hmapL : ((PMF.uniformOfFintype (ZMod q)).bind fun e =>
          (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
            if x + e = 0 then ([], (e, req.2) :: st)
            else (encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
              e.val, (sRaw : ZMod q).val⟩, (e, req.2) :: st)).map
          (Prod.map id (List.map Prod.snd)) =
        (PMF.uniformOfFintype (ZMod q)).bind f := by
      rw [PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun e => ?_)
      rw [PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun sRaw => by by_cases h0 : x + e = 0 <;> simp [h0])
    have hrhs : ProbComp.eval (do
          let sig ← bbsVectorSign P n d r skWord req.2
          return (sig, req.2 :: st.map Prod.snd)) =
        ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)).bind g := by
      rw [ProbComp.eval_bind,
        show bbsVectorSign P n d r skWord req.2 = bbsVectorSign P n d r skWord (encodeMsgVector m)
          from congrArg _ (encodeMsgVector_eq_of_decode_eq_some hm),
        bbsVectorSign_eval_eq, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun z => ?_)
      simp only [ProbComp.eval_pure, g, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
      rfl
    simp only [Option.isSome_some, ↓reduceIte]
    rw [hmapL, hrhs, ENNReal.coe_add, add_comm]
    have hhop1 : CloseTo ((PMF.uniformOfFintype (ZMod q)).bind f)
        ((PMF.uniformOfFintype (ZMod q)).bind g) (q : ℝ≥0∞)⁻¹ := by
      simpa only [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card] using
        Cslib.Interactive.CloseTo.bind_of_eq_on (PMF.uniformOfFintype (ZMod q)) f g {-x}
          fun e _ hne => by
            have h0 : x + e ≠ 0 := fun h => hne (add_eq_zero_iff_eq_neg'.mp h)
            have h1 : e + x ≠ 0 := by rwa [add_comm]
            simp [f, g, h0, h1]
    have hhop2 := (P.G₀.closeTo_uniform_sampleExp n d).bind_left g
    exact (hhop1.trans hhop2).mono (le_of_eq (by
      simp [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hprime.elim.ne_zero), add_comm, q]))

private noncomputable def bbsIdealKeyGame (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (adversary : Forger) (n : ℕ) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (Fin (r + 3) → ZMod q)).bind fun v =>
    let pkWord := bbsKeyPKOfVec P.toPairingGroupFamily d r v
    let skWord := bbsKeySKOfVec P.toPairingGroupFamily d r v
    (ProbOracleComp.runWith (fun req queried => ProbComp.eval
      (SignatureScheme.signingOracleOn (isMsgVector q r) (bbsVectorSign P n d r)
        skWord req queried)) (adversary n
          (encProd P.G₀.encDesc encBits (d, pkWord))) []).map fun ((msgWord, sigWord), queried) =>
      isMsgVector q r msgWord && !queried.contains msgWord &&
        bbsVectorVerify P d r pkWord msgWord sigWord

private theorem bbsUniformWordGame_closeTo_idealKeyGame (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r Q : ℕ) (adversary : Forger)
    (hQ : ∀ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (x : ZMod (P.G₀.order d)),
      (adversary n (encProd P.G₀.encDesc encBits (d, encPKPayloadWord ⟨⟨P.G₀.encode d g₀,
        P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩,
        P.G₁.encode d (x • P.G₁.generator d)⟩))).IsQueryBounded Q) :
    CloseTo (bbsUniformWordGame P d r adversary n) (bbsIdealKeyGame P d r adversary n)
      (((Q : ℝ≥0) * (1 / 2 ^ n + 1 / (P.G₀.order d : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  refine CloseTo.bind_right _ fun v _ => ?_
  let g₀ := v 0 • P.G₀.generator d
  let h₀ := v 1 • P.G₀.generator d
  let x := v 2
  let h : Fin r → P.G₀.Carrier d := fun i => v ⟨i.val + 3, by omega⟩ • P.G₀.generator d
  let params := bbsKeyParamsOfVec P.toPairingGroupFamily d r v
  let pkWord := bbsKeyPKOfVec P.toPairingGroupFamily d r v
  have hstep : ∀ req st,
      CloseTo ((bbsUniformFunctionOracle P n d r params x req st).map
          fun y => (y.1, y.2.map Prod.snd))
        (ProbComp.eval (SignatureScheme.signingOracleOn (isMsgVector q r) (bbsVectorSign P n d r)
          (bbsKeySKOfVec P.toPairingGroupFamily d r v) req (st.map Prod.snd)))
        ((1 / 2 ^ n + 1 / (q : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := fun req st =>
    bbsUniformFunctionOracle_closeTo_signing P n d r g₀ h₀ h x req st
  have hQ' : (adversary n (encProd P.G₀.encDesc encBits (d, pkWord))).IsQueryBounded Q :=
    hQ g₀ h₀ h x
  have hrun := ProbOracleComp.closeTo_runWith_map_of_isQueryBounded
    (bbsUniformFunctionOracle P n d r params x)
    (fun req queried => ProbComp.eval
      (SignatureScheme.signingOracleOn (isMsgVector q r) (bbsVectorSign P n d r)
        (bbsKeySKOfVec P.toPairingGroupFamily d r v) req queried))
    (List.map Prod.snd) _ hstep hQ' []
  rw [List.map_nil] at hrun
  have hmap := CloseTo.map hrun (fun ((msgWord, sigWord), queried) =>
    isMsgVector q r msgWord && !queried.contains msgWord &&
      bbsVectorVerify P d r pkWord msgWord sigWord)
  rw [PMF.map_comp] at hmap
  refine hmap.mono ?_
  simp [ENNReal.coe_mul, q]

private theorem bbsVectorEufCmaFixed_closeTo_uniform (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r Q : ℕ) (adversary : Forger)
    (hQ : ∀ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (x : ZMod (P.G₀.order d)),
      (adversary n (encProd P.G₀.encDesc encBits (d, encPKPayloadWord ⟨⟨P.G₀.encode d g₀,
        P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩,
        P.G₁.encode d (x • P.G₁.generator d)⟩))).IsQueryBounded Q) :
    CloseTo (bbsUniformWordGame P d r adversary n) (bbsVectorEufCmaFixed P d r adversary n)
      ((((r + 3 : ℕ) : ℝ≥0) / 2 ^ n +
        (Q : ℝ≥0) * (1 / 2 ^ n + 1 / (P.G₀.order d : ℝ≥0)) : ℝ≥0) : ℝ≥0∞) := by
  let q := P.G₀.order d
  have hhop1 := bbsUniformWordGame_closeTo_idealKeyGame P n d r Q adversary hQ
  let cont : (Fin (r + 3) → ZMod q) → Game := fun v =>
    let pkWord := bbsKeyPKOfVec P.toPairingGroupFamily d r v
    let skWord := bbsKeySKOfVec P.toPairingGroupFamily d r v
    (ProbOracleComp.runWith (fun req queried => ProbComp.eval
      (SignatureScheme.signingOracleOn (isMsgVector q r) (bbsVectorSign P n d r)
        skWord req queried)) (adversary n
          (encProd P.G₀.encDesc encBits (d, pkWord))) []).map fun ((msgWord, sigWord), queried) =>
      isMsgVector q r msgWord && !queried.contains msgWord &&
        bbsVectorVerify P d r pkWord msgWord sigWord
  have hkg : CloseTo ((PMF.uniformOfFintype (Fin (r + 3) → ZMod q)).bind cont)
      ((PMF.map (fun v i => (v i : ZMod q))
        (ProbComp.eval (OracleComp.replicateFin (r + 3) (P.G₀.sampleExp n d)))).bind cont)
      ((((r + 3 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simpa only [add_zero] using
      (P.G₀.closeTo_replicateFin_sampleExp n d (r + 3)).bind (fun v _ => CloseTo.refl (cont v))
  have hrhs : ((PMF.map (fun v i => (v i : ZMod q))
        (ProbComp.eval (OracleComp.replicateFin (r + 3) (P.G₀.sampleExp n d)))).bind cont) =
      bbsVectorEufCmaFixed P d r adversary n := by
    rw [bbsVectorEufCmaFixed, bbsVectorKeyGen_eval_eq,
      OracleComp.replicateFin_eq_pi, ProbComp.eval_pi_eq_piFin, PMF.bind_map, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun zs => ?_)
    have hx : ((zs 2 : ZMod q)).val = zs 2 % q := ZMod.val_natCast (n := q) (zs 2)
    simp only [Function.comp_def, cont, bbsKeyPKOfVec, bbsKeySKOfVec, bbsKeyTripleOfVec,
      bbsKeyParamsOfVec, toBBSParams, hx]
    rfl
  rw [hrhs] at hkg
  exact (hhop1.trans hkg).mono (le_of_eq (by
    simp [ENNReal.coe_add, add_comm]))

private noncomputable def bbsTapeListOracle (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) (req : Unit × List Bool) :
    StateT (List (ZMod (P.G₀.order d) × List Bool) × List (ZMod (P.G₀.order d))) PMF
      (List Bool) := fun (queried, rest) =>
  let q := P.G₀.order d
  match decodeMsgVector q r req.2 with
  | none => PMF.pure ([], (queried, rest))
  | some m =>
    let e := rest.headD 0
    (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
      if x + e = 0 then ([], ((e, req.2) :: queried, rest.tail))
      else
        let s : ZMod q := (sRaw : ZMod q)
        (encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e s).A, e.val, s.val⟩,
          ((e, req.2) :: queried, rest.tail))

private noncomputable def bbsTapeFunctionOracle (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    (req : Unit × List Bool) :
    StateT (List (ZMod (P.G₀.order d) × List Bool)) PMF (List Bool) := fun queried =>
  let q := P.G₀.order d
  match decodeMsgVector q r req.2 with
  | none => PMF.pure ([], queried)
  | some m =>
    let e := if h : queried.length < Q then es ⟨queried.length, h⟩ else 0
    (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
      if x + e = 0 then ([], (e, req.2) :: queried)
      else
        let s : ZMod q := (sRaw : ZMod q)
        (encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e s).A, e.val, s.val⟩,
          (e, req.2) :: queried)

private theorem runWith_bbsTapeList_take (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {α : Type} :
    ∀ {k : ℕ} {prog : FunctionOracleComp Unit α}, prog.IsQueryBounded k →
      ∀ (queried : List (ZMod (P.G₀.order d) × List Bool))
        (rest : List (ZMod (P.G₀.order d))), k ≤ rest.length →
      (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog (queried, rest)).map
          (fun (a, s') => (a, s'.1)) =
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
            (queried, rest.take k)).map
          (fun (a, s') => (a, s'.1))
  | k, prog, hQ, queried, rest, hk => by
    induction hQ generalizing queried rest with
    | pure a k => simp
    | liftBind q cont k hq ih =>
      rcases q with m | extQ
      · rw [show k + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inl m) = k from rfl]
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun v => by
          simpa only [← ProbOracleComp.runWith_eq_run_interpret] using ih v queried rest hk)
      · rw [show k + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inr extQ) = k + 1 from rfl] at hk ⊢
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map_bind]
        dsimp only [StateT.run, OracleComp.sumHandler_inr, bbsTapeListOracle]
        cases hm : decodeMsgVector (P.G₀.order d) r extQ.2 with
        | none =>
          simp only [PMF.pure_bind]
          have h1 : PMF.map (fun x => (x.1, x.2.1))
              (OracleComp.interpret
                (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                  (bbsTapeListOracle P n d r params x))
                (cont []) (queried, rest)) =
              PMF.map (fun x => (x.1, x.2.1))
              (OracleComp.interpret
                (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                  (bbsTapeListOracle P n d r params x))
                (cont []) (queried, rest.take k)) := by
            simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
              ih [] queried rest (by omega)
          have h2 : PMF.map (fun x => (x.1, x.2.1))
              (OracleComp.interpret
                (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                  (bbsTapeListOracle P n d r params x))
                (cont []) (queried, rest.take (k + 1))) =
              PMF.map (fun x => (x.1, x.2.1))
              (OracleComp.interpret
                (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
                  (bbsTapeListOracle P n d r params x))
                (cont []) (queried, (rest.take (k + 1)).take k)) := by
            simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
              ih [] queried (rest.take (k + 1)) (by simp [List.length_take]; omega)
          rw [List.take_take, Nat.min_eq_left (Nat.le_succ k)] at h2
          exact h1.trans h2.symm
        | some msg =>
          cases rest with
          | nil => simp at hk
          | cons a tl =>
            simp only [List.headD_cons, List.take_succ_cons, List.tail_cons, PMF.bind_map]
            refine congrArg (PMF.bind (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun sRaw => ?_)
            dsimp only [Function.comp_def]
            by_cases h0 : x + a = 0 <;>
              simp only [h0, ↓reduceIte] <;>
              simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
                ih _ _ tl (by simp at hk; omega)

private theorem bbsTapeList_drop_last_uniform (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {α : Type} {k : ℕ} (prog : FunctionOracleComp Unit α)
    (hQ : prog.IsQueryBounded k) (queried : List (ZMod (P.G₀.order d) × List Bool)) :
    (PMF.uniformOfFintype (Fin (k + 1) → ZMod (P.G₀.order d))).bind (fun es =>
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          (queried, List.ofFn es)).map (fun (a, s') => (a, s'.1))) =
      (PMF.uniformOfFintype (Fin k → ZMod (P.G₀.order d))).bind (fun es =>
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          (queried, List.ofFn es)).map (fun (a, s') => (a, s'.1))) := by
  have hcast : (PMF.uniformOfFintype (Fin (k + 1) → ZMod (P.G₀.order d))).map
      (fun es : Fin (k + 1) → ZMod (P.G₀.order d) => fun i : Fin k => es i.castSucc) =
      PMF.uniformOfFintype (Fin k → ZMod (P.G₀.order d)) := by
    let e := Fin.snocEquiv (fun _ : Fin (k + 1) => ZMod (P.G₀.order d))
    rw [show (fun es : Fin (k + 1) → ZMod (P.G₀.order d) =>
        fun i : Fin k => es i.castSucc) = Prod.snd ∘ e.symm from by
      funext es i; rfl]
    rw [← PMF.map_comp, PMF.uniformOfFintype_map_equiv e.symm,
      PMF.uniformOfFintype_prod_map_snd]
  have hsub : ∀ es : Fin (k + 1) → ZMod (P.G₀.order d),
      (List.ofFn es).take k = List.ofFn fun i : Fin k => es i.castSucc := fun es => by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_take, List.getElem_ofFn]
    rfl
  calc (PMF.uniformOfFintype (Fin (k + 1) → ZMod (P.G₀.order d))).bind (fun es =>
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          (queried, List.ofFn es)).map (fun (a, s') => (a, s'.1)))
      = (PMF.uniformOfFintype (Fin (k + 1) → ZMod (P.G₀.order d))).bind ((fun es =>
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          (queried, List.ofFn es)).map (fun (a, s') => (a, s'.1))) ∘
            (fun es i => es i.castSucc)) :=
        congrArg (PMF.bind _) (funext fun es => by
          rw [runWith_bbsTapeList_take P n d r params x hQ queried (List.ofFn es) (by simp),
            hsub]; rfl)
    _ = ((PMF.uniformOfFintype (Fin (k + 1) → ZMod (P.G₀.order d))).map
          (fun es i => es i.castSucc)).bind (fun es =>
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          (queried, List.ofFn es)).map (fun (a, s') => (a, s'.1))) := (PMF.bind_map _ _ _).symm
    _ = _ := by rw [hcast]

private theorem runWith_bbsTapeList_eq_uniform (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {α : Type} :
    ∀ {k : ℕ} {prog : FunctionOracleComp Unit α}, prog.IsQueryBounded k →
      ∀ (queried : List (ZMod (P.G₀.order d) × List Bool)),
      (PMF.uniformOfFintype (Fin k → ZMod (P.G₀.order d))).bind (fun es =>
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          (queried, List.ofFn es)).map (fun (a, s') => (a, s'.1))) =
      ProbOracleComp.runWith (bbsUniformFunctionOracle P n d r params x) prog queried
  | k, prog, hQ, queried => by
    induction hQ generalizing queried with
    | pure a k => simp
    | liftBind q cont k hq ih =>
      rcases q with m | extQ
      · rw [show k + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inl m) = k from rfl]
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map_bind]
        pmf_swap with v
        simpa only [← ProbOracleComp.runWith_eq_run_interpret] using ih v queried
      · rw [show k + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inr extQ) = k + 1 from rfl]
        simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.map_bind]
        dsimp only [StateT.run, OracleComp.sumHandler_inr, bbsTapeListOracle,
          bbsUniformFunctionOracle]
        cases hm : decodeMsgVector (P.G₀.order d) r extQ.2 with
        | none =>
          simp only [PMF.pure_bind]
          have hd := bbsTapeList_drop_last_uniform P n d r params x (cont []) (hq []) queried
          simp only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] at hd
          rw [hd]
          simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih [] queried
        | some msg =>
          dsimp only
          simp only [PMF.bind_map, Function.comp_def]
          let e := Fin.consEquiv (fun _ : Fin (k + 1) => ZMod (P.G₀.order d))
          let F (l : List (ZMod (P.G₀.order d))) :
              PMF (α × List (ZMod (P.G₀.order d) × List Bool)) :=
            (ProbComp.eval (P.G₀.sampleExp n d)).bind fun sRaw =>
              let res :=
                if x + l.headD 0 = 0 then
                  ([], (l.headD 0, extQ.2) :: queried, l.tail)
                else
                  (encSigPayloadWord ⟨P.G₀.encode d (signVal params x msg (l.headD 0)
                    (sRaw : ZMod (P.G₀.order d))).A, (l.headD 0).val,
                    (sRaw : ZMod (P.G₀.order d)).val⟩,
                    (l.headD 0, extQ.2) :: queried, l.tail)
              ((OracleComp.interpret
                (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
                  (bbsTapeListOracle P n d r params x))
                (cont res.1)).run res.2).map (fun p => (p.1, p.2.1))
          have hstep :
              (PMF.uniformOfFintype (Fin (k + 1) → ZMod (P.G₀.order d))).bind
                (fun es => F (List.ofFn es)) =
              (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun e₀ =>
                (PMF.uniformOfFintype (Fin k → ZMod (P.G₀.order d))).bind fun x₁ =>
                  F (e₀ :: List.ofFn x₁) := by
            relabel_uniform ← e with p
            rcases p with ⟨e₀, x₁⟩
            simp [e, List.ofFn_succ]
          change (PMF.uniformOfFintype (Fin (k + 1) → ZMod (P.G₀.order d))).bind
            (fun es => F (List.ofFn es)) = _
          rw [hstep]
          dsimp only [F, List.headD_cons, List.tail_cons]
          pmf_swap with e₀ sRaw
          by_cases h0 : x + e₀ = 0 <;>
            simp only [h0, ↓reduceIte] <;>
            simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using ih _ _

private theorem runWith_bbsTapeList_eq_tapeWord (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    {α : Type} (prog : FunctionOracleComp Unit α)
    (queried : List (ZMod (P.G₀.order d) × List Bool)) :
    (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
        (queried, (List.ofFn es).drop queried.length)).map (fun (a, s') => (a, s'.1)) =
      ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog queried := by
  refine ProbOracleComp.runWith_map_state_of_invariant _ _ Prod.fst
    (fun (q, rest) => rest = (List.ofFn es).drop q.length) ?_ ?_ prog _ rfl
  · rintro req ⟨q, rest⟩ hrest a ⟨q', rest'⟩ hmem
    dsimp only [bbsTapeListOracle] at hmem
    cases hm : decodeMsgVector (P.G₀.order d) r req.2 with
    | none =>
      simp only [hm, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, rfl, rfl⟩
      exact hrest
    | some msg =>
      simp only [hm, PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨sRaw, _, hs⟩
      by_cases h0 : x + rest.headD 0 = 0 <;>
        (simp only [h0, ↓reduceIte, Prod.mk.injEq] at hs; rcases hs with ⟨_, rfl, rfl⟩;
          subst hrest; simp [List.tail_drop])
  · rintro req ⟨q, rest⟩ hrest
    dsimp only [bbsTapeListOracle, bbsTapeFunctionOracle]
    cases hm : decodeMsgVector (P.G₀.order d) r req.2 with
    | none => simp
    | some msg =>
      subst hrest
      have hhd : ((List.ofFn es).drop q.length).headD 0 =
          if h : q.length < Q then es ⟨q.length, h⟩ else 0 := by
        by_cases hlt : q.length < Q
        · simp only [hlt, ↓reduceDIte]
          cases hdrop : (List.ofFn es).drop q.length with
          | nil => exact absurd (congrArg List.length hdrop) (by simp; omega)
          | cons a tl =>
            have ha := congrArg (·[0]?) hdrop
            simpa [List.getElem?_drop, hlt] using ha.symm
        · rw [List.drop_eq_nil_of_le (by simp; omega)]; simp [hlt]
      rw [hhd, List.tail_drop, PMF.map_comp]
      refine congrArg (fun fn : ℕ → List Bool × List (ZMod (P.G₀.order d) × List Bool) =>
        PMF.map fn (ProbComp.eval (P.G₀.sampleExp n d))) (funext fun sRaw => ?_)
      by_cases h0 : x + (if h : q.length < Q then es ⟨q.length, h⟩ else 0) = 0 <;> simp [h0]

private theorem runWith_bbsTapeWord_eq_uniform (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {Q : ℕ} {α : Type} (prog : FunctionOracleComp Unit α)
    (hQ : prog.IsQueryBounded Q) :
    (PMF.uniformOfFintype (Fin Q → ZMod (P.G₀.order d))).bind
        (fun es => ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog []) =
      ProbOracleComp.runWith (bbsUniformFunctionOracle P n d r params x) prog [] := by
  have heq : ∀ es : Fin Q → ZMod (P.G₀.order d),
      ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog [] =
        (ProbOracleComp.runWith (bbsTapeListOracle P n d r params x) prog
          ([], List.ofFn es)).map (fun (a, s') => (a, s'.1)) := fun es => by
    simpa using (runWith_bbsTapeList_eq_tapeWord P n d r params x es prog []).symm
  simp_rw [heq]
  exact runWith_bbsTapeList_eq_uniform P n d r params x hQ []

private def bbsIsType1E (q : ℕ) (x : ZMod q) (sigWord : List Bool)
    (queriedEs : List (ZMod q)) : Bool :=
  match sigPayloadDecoder.decode sigWord with
  | none => false
  | some ⟨_, eNat, _⟩ =>
    let e : ZMod q := (eNat : ZMod q)
    decide (x + e = 0 ∨ e ∉ queriedEs)

private noncomputable def bbsUniformWordGameType (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) (isType1 : Bool) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (Fin (r + 3) → ZMod q)).bind fun v =>
    let x := v 2
    let params := bbsKeyParamsOfVec P.toPairingGroupFamily d r v
    let pkWord := bbsKeyPKOfVec P.toPairingGroupFamily d r v
    (ProbOracleComp.runWith (bbsUniformFunctionOracle P n d r params x)
      (adversary n
        (encProd P.G₀.encDesc encBits (d, pkWord))) []).map fun ((msgWord, sigWord), queried) =>
      isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
        bbsVectorVerify P d r pkWord msgWord sigWord &&
        (bbsIsType1E q x sigWord (queried.map Prod.fst) == isType1)

private theorem bbsUniformWordGame_apply_true_le_type1_add_type2
    (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (r : ℕ) (adversary : Forger) (n : ℕ) :
    (bbsUniformWordGame P d r adversary n) true ≤
      (bbsUniformWordGameType P d r adversary n true) true +
        (bbsUniformWordGameType P d r adversary n false) true := by
  refine Probability.PMF.bind_apply_le_add_on_support _ true fun v _ =>
    Probability.PMF.map_true_le_add _ fun ⟨⟨_, sW⟩, st⟩ _ h => ?_
  dsimp only at h ⊢
  cases hb : bbsIsType1E (P.G₀.order d) (v 2) sW (st.map Prod.fst) <;>
    (rw [h]; decide)

/-! ### Shared `ℝ≥0∞`, fiber-environment, and reduction-side decomposition helpers -/

private abbrev BBSKeyTuple (q r : ℕ) := ZMod q × ZMod q × (Fin r → ZMod q)

private abbrev BBSMaskB (q r : ℕ) := ZMod q × (Fin r → ZMod q)

private abbrev BBSMask6 (q r : ℕ) :=
  ZMod q × ZMod q × ZMod q × ZMod q × (Fin r → ZMod q) × (Fin r → ZMod q)

private abbrev BBSMask7 (q r qMax : ℕ) :=
  ZMod q × ZMod q × ZMod q × ZMod q × (Fin r → ZMod q) × (Fin r → ZMod q) × (Fin qMax → ZMod q)

private theorem uniform_sum_mul_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ≥0∞) :
    (∑ _ : α, (↑(Fintype.card α) : ℝ≥0∞)⁻¹ * c) = c := by
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _), one_mul]

private theorem uniform_sum_mul_le {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ≥0∞)
    (c : ℝ≥0∞) (hf : ∀ a, f a ≤ c) :
    (∑ a : α, (↑(Fintype.card α) : ℝ≥0∞)⁻¹ * f a) ≤ c :=
  (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a) zero_le).trans_eq
    (uniform_sum_mul_const c)

private theorem uniform_pi_update_sum_eq {α : Type} [Fintype α] [Nonempty α]
    {m : ℕ} (i₀ : Fin m) (f : (Fin m → α) → ℝ≥0∞) :
    (∑ x : Fin m → α, (↑(Fintype.card (Fin m → α)) : ℝ≥0∞)⁻¹ * f x) =
      ∑ x : Fin m → α, (↑(Fintype.card (Fin m → α)) : ℝ≥0∞)⁻¹ *
        ∑ v : α, (↑(Fintype.card α) : ℝ≥0∞)⁻¹ * f (Function.update x i₀ v) := by
  let swap : (Fin m → α) × α ≃ (Fin m → α) × α :=
    ⟨fun p => (Function.update p.1 i₀ p.2, p.1 i₀),
     fun p => (Function.update p.1 i₀ p.2, p.1 i₀),
     fun p => Prod.ext (by simp) (by simp),
     fun p => Prod.ext (by simp) (by simp)⟩
  calc (∑ x : Fin m → α, (↑(Fintype.card (Fin m → α)) : ℝ≥0∞)⁻¹ * f x)
      = ∑ x : Fin m → α, (↑(Fintype.card (Fin m → α)) : ℝ≥0∞)⁻¹ *
          ∑ _v : α, (↑(Fintype.card α) : ℝ≥0∞)⁻¹ * f x :=
        Finset.sum_congr rfl fun x _ => by rw [uniform_sum_mul_const]
    _ = ∑ p : (Fin m → α) × α,
          (↑(Fintype.card (Fin m → α)) : ℝ≥0∞)⁻¹ * ((↑(Fintype.card α) : ℝ≥0∞)⁻¹ * f p.1) := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum]
    _ = ∑ p : (Fin m → α) × α,
          (↑(Fintype.card (Fin m → α)) : ℝ≥0∞)⁻¹ * ((↑(Fintype.card α) : ℝ≥0∞)⁻¹ * f (swap p).1) :=
        (Fintype.sum_equiv swap _ _ fun _ => rfl).symm
    _ = _ := by simp only [swap, Equiv.coe_fn_mk, Fintype.sum_prod_type, Finset.mul_sum]

private theorem zmod_avg_le_of_one_bad {q : ℕ} [Fact q.Prime] (c : ℝ≥0∞) (P : ZMod q → Bool)
    (vBad : ZMod q) (hgood : ∀ v : ZMod q, v ≠ vBad → P v = true) :
    c ≤ (∑ v : ZMod q, (q : ℝ≥0∞)⁻¹ * (if P v = true then c else 0)) + (q : ℝ≥0∞)⁻¹ * c := by
  have hpt : ∀ v : ZMod q, (q : ℝ≥0∞)⁻¹ * c ≤
      (q : ℝ≥0∞)⁻¹ * (if P v = true then c else 0) +
        (if v = vBad then (q : ℝ≥0∞)⁻¹ * c else 0) := fun v => by
    by_cases hv : v = vBad
    · simp [hv]
    · simp [hgood v hv]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun v _ => hpt v
  have hL : (∑ _v : ZMod q, (q : ℝ≥0∞)⁻¹ * c) = c := by
    simpa [ZMod.card] using uniform_sum_mul_const (α := ZMod q) c
  rw [hL, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ vBad] at hs
  simpa using hs

private theorem prod_ite_one_ne_zero {q Q : ℕ} [Fact q.Prime] (j₀ : Fin Q) (x : ZMod q)
    (es : Fin Q → ZMod q) (hGood : ∀ k : Fin Q, k ≠ j₀ → x + es k ≠ 0) :
    (∏ k : Fin Q, if k = j₀ then (1 : ZMod q) else x + es k) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ => by
    by_cases h : k = j₀
    · simp [h]
    · simp [h, hGood k h]

private theorem ennreal_tsum_mul_sum1 {ι α : Type} [Fintype α]
    (p : ι → ℝ≥0∞) (w : α → ℝ≥0∞) (f : ι → α → ℝ≥0∞) :
    (∑' i : ι, p i * ∑ a : α, w a * f i a) = ∑ a : α, w a * ∑' i : ι, p i * f i a := by
  have h : ∀ i : ι, p i * ∑ a : α, w a * f i a = ∑ a : α, w a * (p i * f i a) := fun i => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
  simp_rw [h, (Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable)]
  exact Finset.sum_congr rfl fun a _ => ENNReal.tsum_mul_left

private theorem ennreal_tsum_mul_sum3 {ι α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : ι → ℝ≥0∞) (w₁ : α → ℝ≥0∞) (w₂ : β → ℝ≥0∞) (w₃ : γ → ℝ≥0∞)
    (f : ι → α → β → γ → ℝ≥0∞) :
    (∑' i : ι, p i * ∑ a : α, w₁ a * ∑ b : β, w₂ b * ∑ c : γ, w₃ c * f i a b c) =
      ∑ a : α, w₁ a * ∑ b : β, w₂ b * ∑ c : γ, w₃ c * ∑' i : ι, p i * f i a b c := by
  rw [ennreal_tsum_mul_sum1 p w₁]
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  rw [ennreal_tsum_mul_sum1 p w₂]
  refine Finset.sum_congr rfl fun b _ => congrArg _ ?_
  exact ennreal_tsum_mul_sum1 p w₃ (fun i c => f i a b c)

private theorem ennreal_tsum_sum1_le_sum3_add {ι α β γ δ : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (μ : PMF ι) (w₀ : α → ℝ≥0∞) (w₁ : β → ℝ≥0∞) (w₂ : γ → ℝ≥0∞) (w₃ : δ → ℝ≥0∞)
    (f : ι → α → ℝ≥0∞) (g : ι → β → γ → δ → ℝ≥0∞) (err : ι → ℝ≥0∞) (B : ℝ≥0∞)
    (hpt : ∀ i, (∑ a, w₀ a * f i a) ≤
      (∑ b, w₁ b * ∑ c, w₂ c * ∑ d, w₃ d * g i b c d) + err i)
    (herr : (∑' i, μ i * err i) ≤ B) :
    (∑ a, w₀ a * ∑' i, μ i * f i a) ≤
      (∑ b, w₁ b * ∑ c, w₂ c * ∑ d, w₃ d * ∑' i, μ i * g i b c d) + B := by
  rw [← ennreal_tsum_mul_sum1 μ w₀ f]
  refine (tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (hpt i) zero_le).trans ?_
  simp_rw [mul_add]
  rw [tsum_add, ennreal_tsum_mul_sum3 μ w₁ w₂ w₃ g]
  exact add_le_add le_rfl herr

private noncomputable def bbsRedKeyParams (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) {r : ℕ} (w₀ w₁ : ZMod (P.G₀.order d))
    (wi : Fin r → ZMod (P.G₀.order d)) :
    Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r :=
  toBBSParams P.toPairingGroupFamily d r (w₀ • P.G₀.generator d)
    (w₁ • P.G₀.generator d) (fun i => wi i • P.G₀.generator d)

private noncomputable def bbsRedKeyPK (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) {r : ℕ} (w₀ w₁ x : ZMod (P.G₀.order d))
    (wi : Fin r → ZMod (P.G₀.order d)) : List Bool :=
  let params := bbsRedKeyParams P d w₀ w₁ wi
  encPKPayloadWord ⟨⟨P.G₀.encode d params.g₀, P.G₀.encode d params.h₀,
    List.ofFn fun i => P.G₀.encode d (params.h i)⟩,
    P.G₁.encode d (x • P.G₁.generator d)⟩

private def bbsRedMaskBijection {q : ℕ} [Fact q.Prime] (fVal b x : ZMod q) (hf : fVal ≠ 0) :
    ZMod q ≃ ZMod q where
  toFun g := fVal * (b * x + g)
  invFun w := fVal⁻¹ * w - b * x
  left_inv g := by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul, add_sub_cancel_left]
  right_inv w := by dsimp only; rw [add_sub_cancel, ← mul_assoc, mul_inv_cancel₀ hf, one_mul]

private theorem bbsRed_mask_lin {q r : ℕ} [Fact q.Prime] (fVal x : ZMod q) (hf : fVal ≠ 0)
    (bg b₀ w₀ w₁ s : ZMod q) (bs wi m : Fin r → ZMod q) :
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    φ bg w₀ + s * φ b₀ w₁ + ∑ i : Fin r, m i * φ (bs i) (wi i) =
      fVal⁻¹ * (w₀ + s * w₁ + ∑ i : Fin r, m i * wi i) -
        (bg + s * b₀ + ∑ i : Fin r, m i * bs i) * x := by
  intro φ
  have hsum : (∑ i : Fin r, m i * φ (bs i) (wi i)) =
      fVal⁻¹ * (∑ i : Fin r, m i * wi i) - (∑ i : Fin r, m i * bs i) * x := by
    have hpt : ∀ i : Fin r, m i * φ (bs i) (wi i) =
        fVal⁻¹ * (m i * wi i) - (m i * bs i) * x := fun i => by
      simp only [φ, bbsRedMaskBijection, Equiv.coe_fn_symm_mk]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum]; simp only [φ, bbsRedMaskBijection, Equiv.coe_fn_symm_mk]; ring

private noncomputable def bbsRedEnvOfVecs (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) (qMax : ℕ) (x : ZMod (P.G₀.order d))
    (b : Bool) (jStar : ℕ) (bg gg b₀ g₀Exp : ZMod (P.G₀.order d))
    (bs gs : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) : BBSRedEnv P.toPairingGroupFamily :=
  let pk₁Word := P.G₁.encode d (x • P.G₁.generator d)
  let powerWords := P.G₀.powerTable d (qMax + 1) x
  let exps := [bg.val, gg.val, b₀.val, g₀Exp.val] ++
    (List.ofFn fun i : Fin r => (bs i).val) ++
    (List.ofFn fun i : Fin r => (gs i).val) ++
    (List.ofFn fun i : Fin qMax => (es i).val)
  bbsRedPrepareEnv P r ⟨n, d, pk₁Word, powerWords⟩ b jStar exps

private noncomputable def bbsRedFiberEnv (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (b : Bool) (jStar : ℕ)
    {fVal : ZMod (P.G₀.order d)} (hf : fVal ≠ 0)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d)) (bs wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) : BBSRedEnv P.toPairingGroupFamily :=
  haveI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let φ (z : ZMod (P.G₀.order d)) := (bbsRedMaskBijection fVal z x hf).symm
  bbsRedEnvOfVecs P r n d qMax x b jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
    (fun i => φ (bs i) (wi i)) es

private noncomputable def bbsRedRunGame (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (adversary : Forger) (x : ZMod (P.G₀.order d))
    (env : BBSRedEnv P.toPairingGroupFamily) : Game :=
  ((ProbOracleComp.runWith (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
      (adversary env.base.n (encProd P.G₀.encDesc encBits (d, env.pre.pkWord))) []).map
    Prod.fst).map fun forged => bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged)

private theorem list_drop_headD_of_ofFn {q : ℕ} {m : ℕ} (zs : Fin m → ℕ)
    (idx : ℕ) (hidx : idx < m) :
    ((List.ofFn zs).drop idx).headD 0 % q = ((zs ⟨idx, hidx⟩ : ZMod q)).val := by
  cases h : (List.ofFn zs).drop idx with
  | nil => exact absurd (congrArg List.length h) (by simp; omega)
  | cons a tl =>
    have ha := congrArg (·[0]?) h
    simp only [List.getElem?_drop, add_zero, List.getElem?_ofFn, hidx, ↓reduceDIte,
      List.getElem?_cons_zero, Option.some.injEq] at ha
    simp [← ha, ZMod.val_natCast]

private theorem list_drop_take_map_of_ofFn {q : ℕ} {m : ℕ} (zs : Fin m → ℕ)
    (offset len : ℕ) (hle : offset + len ≤ m) :
    (((List.ofFn zs).drop offset).take len).map (· % q) =
      List.ofFn fun i : Fin len => ((zs ⟨offset + i.val, by omega⟩ : ZMod q)).val := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro i hi1 hi2
    simp only [List.length_map, List.length_take, List.length_drop, List.length_ofFn] at hi1 hi2
    rw [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
      List.getElem_ofFn, ZMod.val_natCast]

private theorem list_drop_take_of_three_ofFn (a b c d : ℕ) {m1 m2 m3 : ℕ}
    (xs1 : Fin m1 → ℕ) (xs2 : Fin m2 → ℕ) (xs3 : Fin m3 → ℕ) :
    let exps := [a, b, c, d] ++ List.ofFn xs1 ++ List.ofFn xs2 ++ List.ofFn xs3
    exps.headD 0 = a ∧ (exps.drop 1).headD 0 = b ∧ (exps.drop 2).headD 0 = c ∧
      (exps.drop 3).headD 0 = d ∧
      ((exps.drop 4).take m1 = List.ofFn xs1) ∧
      ((exps.drop (4 + m1)).take m2 = List.ofFn xs2) ∧
      ((exps.drop (4 + (m1 + m2))).take m3 = List.ofFn xs3) := by
  intro exps
  have hdr4 : exps.drop 4 = List.ofFn xs1 ++ (List.ofFn xs2 ++ List.ofFn xs3) := by
    simp [exps, List.append_assoc]
  have hdrM1 : exps.drop (4 + m1) = List.ofFn xs2 ++ List.ofFn xs3 := by
    rw [← List.drop_drop, hdr4, List.drop_append, List.drop_of_length_le (by simp),
      List.length_ofFn, Nat.sub_self, List.drop_zero, List.nil_append]
  have hdrM2 : exps.drop (4 + (m1 + m2)) = List.ofFn xs3 := by
    rw [← Nat.add_assoc, ← List.drop_drop, hdrM1, List.drop_append,
      List.drop_of_length_le (by simp), List.length_ofFn, Nat.sub_self, List.drop_zero,
      List.nil_append]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [hdr4, List.take_left' (by simp)]
  · rw [hdrM1, List.take_left' (by simp)]
  · rw [hdrM2, List.take_of_length_le (by simp)]

private theorem bbsRedPrepareEnv_congr (P : DecodablePairingGroupFamily) (r : ℕ)
    (base : BBSRedBase P.toPairingGroupFamily) (b : Bool) (jStar : ℕ) (e₁ e₂ : List ℕ)
    (hbg : e₁.headD 0 % P.G₀.order base.d = e₂.headD 0 % P.G₀.order base.d)
    (hgg : (e₁.drop 1).headD 0 % P.G₀.order base.d = (e₂.drop 1).headD 0 % P.G₀.order base.d)
    (hb₀ : (e₁.drop 2).headD 0 % P.G₀.order base.d = (e₂.drop 2).headD 0 % P.G₀.order base.d)
    (hg₀ : (e₁.drop 3).headD 0 % P.G₀.order base.d = (e₂.drop 3).headD 0 % P.G₀.order base.d)
    (hbs : ((e₁.drop 4).take r).map (· % P.G₀.order base.d) =
      ((e₂.drop 4).take r).map (· % P.G₀.order base.d))
    (hgs : ((e₁.drop (4 + r)).take r).map (· % P.G₀.order base.d) =
      ((e₂.drop (4 + r)).take r).map (· % P.G₀.order base.d))
    (hes : ((e₁.drop (4 + 2 * r)).take (base.powerWords.length - 2)).map (· % P.G₀.order base.d) =
      ((e₂.drop (4 + 2 * r)).take (base.powerWords.length - 2)).map (· % P.G₀.order base.d)) :
    bbsRedPrepareEnv P r base b jStar e₁ = bbsRedPrepareEnv P r base b jStar e₂ := by
  dsimp only [bbsRedPrepareEnv]
  rw [hbg, hgg, hb₀, hg₀, hbs, hgs, hes]

private theorem bbsRedPrepareEnv_ofFn_eq (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) (qMax : ℕ) (x : ZMod (P.G₀.order d)) (b : Bool) (jStar : ℕ)
    (zs : Fin (qMax + 2 * r + 4) → ℕ) :
    let pk₁Word := P.G₁.encode d (x • P.G₁.generator d)
    let powerWords := P.G₀.powerTable d (qMax + 1) x
    let v : Fin (qMax + 2 * r + 4) → ZMod (P.G₀.order d) := fun i => (zs i : ZMod (P.G₀.order d))
    bbsRedPrepareEnv P r ⟨n, d, pk₁Word, powerWords⟩ b jStar (List.ofFn zs) =
      bbsRedEnvOfVecs P r n d qMax x b jStar (v 0) (v 1) (v 2) (v 3)
        (fun i => v ⟨4 + i.val, by omega⟩) (fun i => v ⟨4 + r + i.val, by omega⟩)
        (fun i => v ⟨4 + 2 * r + i.val, by omega⟩) := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have : NeZero (P.G₀.order d) := ⟨hq.ne'⟩
  intro pk₁Word powerWords v
  have h2 := list_drop_take_of_three_ofFn (v 0).val (v 1).val (v 2).val (v 3).val
    (fun i : Fin r => (v ⟨4 + i.val, by omega⟩).val)
    (fun i : Fin r => (v ⟨4 + r + i.val, by omega⟩).val)
    (fun i : Fin qMax => (v ⟨4 + 2 * r + i.val, by omega⟩).val)
  rcases h2 with ⟨h2_0, h2_1, h2_2, h2_3, h2_bs, h2_gs, h2_es⟩
  have h2_es' :
      (((([(v 0).val, (v 1).val, (v 2).val, (v 3).val] ++
        (List.ofFn fun i : Fin r => (v ⟨4 + i.val, by omega⟩).val)) ++
        (List.ofFn fun i : Fin r => (v ⟨4 + r + i.val, by omega⟩).val)) ++
        (List.ofFn fun i : Fin qMax => (v ⟨4 + 2 * r + i.val, by omega⟩).val)).drop
          (4 + 2 * r)).take qMax =
        List.ofFn fun i : Fin qMax => (v ⟨4 + 2 * r + i.val, by omega⟩).val := by
    simpa only [show 4 + 2 * r = 4 + (r + r) by omega] using h2_es
  refine bbsRedPrepareEnv_congr P r ⟨n, d, pk₁Word, powerWords⟩ b jStar _ _ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  · simp [v, ZMod.val_natCast]
  · rw [list_drop_headD_of_ofFn (q := P.G₀.order d) zs 1 (by omega), h2_1,
      Nat.mod_eq_of_lt (ZMod.val_lt _)]; rfl
  · rw [list_drop_headD_of_ofFn (q := P.G₀.order d) zs 2 (by omega), h2_2,
      Nat.mod_eq_of_lt (ZMod.val_lt _)]; rfl
  · rw [list_drop_headD_of_ofFn (q := P.G₀.order d) zs 3 (by omega), h2_3,
      Nat.mod_eq_of_lt (ZMod.val_lt _)]; rfl
  · rw [list_drop_take_map_of_ofFn (q := P.G₀.order d) zs 4 r (by omega), h2_bs, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_def, v, ZMod.val_natCast, Nat.mod_mod]
  · rw [list_drop_take_map_of_ofFn (q := P.G₀.order d) zs (4 + r) r (by omega), h2_gs,
      List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_def, v, ZMod.val_natCast, Nat.mod_mod]
  · have hlen : powerWords.length - 2 = qMax := by simp [powerWords]
    rw [hlen, list_drop_take_map_of_ofFn (q := P.G₀.order d) zs (4 + 2 * r) qMax (by omega),
      h2_es', List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_def, v, ZMod.val_natCast, Nat.mod_mod]

private def bbsRedVecsEquiv (q qMax r : ℕ) :
    BBSMask7 q r qMax ≃ (Fin (qMax + 2 * r + 4) → ZMod q) where
  toFun p k :=
    if h0 : k.val = 0 then p.1
    else if h1 : k.val = 1 then p.2.1
    else if h2 : k.val = 2 then p.2.2.1
    else if h3 : k.val = 3 then p.2.2.2.1
    else if h4 : k.val < 4 + r then p.2.2.2.2.1 ⟨k.val - 4, by omega⟩
    else if h5 : k.val < 4 + 2 * r then p.2.2.2.2.2.1 ⟨k.val - (4 + r), by omega⟩
    else p.2.2.2.2.2.2 ⟨k.val - (4 + 2 * r), by omega⟩
  invFun v :=
    (v 0, v 1, v 2, v 3,
      fun i => v ⟨4 + i.val, by omega⟩,
      fun i => v ⟨4 + r + i.val, by omega⟩,
      fun i => v ⟨4 + 2 * r + i.val, by omega⟩)
  left_inv p := by
    rcases p with ⟨bg, gg, b₀, g₀Exp, bs, gs, es⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
      (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))))) <;>
    · dsimp only
      split_ifs with h0 h1 h2 h3 h4 h5 <;>
        first
        | (exfalso; omega)
        | exact congrArg _ (Fin.ext (by dsimp; omega))
  right_inv v := by
    ext k
    rcases k with ⟨k, hk⟩
    have hfin : ∀ (a : ℕ) (ha : a < qMax + 2 * r + 4), a = k → v ⟨a, ha⟩ = v ⟨k, hk⟩ :=
      fun a ha h => congrArg v (Fin.ext h)
    dsimp only
    split_ifs with h0 h1 h2 h3 h4 h5
    · exact congrArg v (Fin.ext (by dsimp [Fin.val_ofNat]; exact h0.symm))
    · exact congrArg v
        (Fin.ext (by dsimp [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact h1.symm))
    · exact congrArg v
        (Fin.ext (by dsimp [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact h2.symm))
    · exact congrArg v
        (Fin.ext (by dsimp [Fin.val_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact h3.symm))
    · exact hfin (4 + (k - 4)) (by omega) (by omega)
    · exact hfin (4 + r + (k - (4 + r))) (by omega) (by omega)
    · exact hfin (4 + 2 * r + (k - (4 + 2 * r))) (by omega) (by omega)

private noncomputable def bbsQsdhIdealVecBranch (P : DecodablePairingGroupFamily)
    (r n : ℕ) (d : P.G₀.Desc) (qMax : ℕ) (adversary : Forger) (b : Bool) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (ZMod q)).bind fun x =>
    (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
      (PMF.uniformOfFintype (BBSMask7 q r qMax)).bind fun (bg, gg, b₀, g₀Exp, bs, gs, es) =>
        bbsRedRunGame P d r adversary x
          (bbsRedEnvOfVecs P r n d qMax x b jStar.val bg gg b₀ g₀Exp bs gs es)

private def bbsRedTupleEsSwapEquiv (q r qMax : ℕ) :
    ((Fin qMax → ZMod q) × BBSMask6 q r) ≃ BBSMask7 q r qMax where
  toFun p := (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2, p.1)
  invFun p := (p.2.2.2.2.2.2, (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem bbsQsdhIdealVecBranch_eq_es_bind (P : DecodablePairingGroupFamily)
    (r n : ℕ) (d : P.G₀.Desc) (qMax : ℕ) (adversary : Forger) (b : Bool) :
    let q := P.G₀.order d
    bbsQsdhIdealVecBranch P r n d qMax adversary b =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
          (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
            (PMF.uniformOfFintype (BBSMask6 q r)).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
              bbsRedRunGame P d r adversary x
                (bbsRedEnvOfVecs P r n d qMax x b jStar.val bg gg b₀ g₀Exp bs gs es) := by
  intro q
  refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun jStar => ?_))
  relabel_uniform ← (bbsRedTupleEsSwapEquiv q r qMax) with p

private noncomputable def bbsQsdhIdealVecGame (P : DecodablePairingGroupFamily)
    (r n : ℕ) (d : P.G₀.Desc) (qMax : ℕ) (adversary : Forger) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (ZMod q)).bind fun x =>
    (PMF.uniformOfFintype Bool).bind fun b =>
      (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
        (PMF.uniformOfFintype (BBSMask7 q r qMax)).bind fun (bg, gg, b₀, g₀Exp, bs, gs, es) =>
          bbsRedRunGame P d r adversary x
            (bbsRedEnvOfVecs P r n d qMax x b jStar.val bg gg b₀ g₀Exp bs gs es)

private theorem bbsQsdhExp_closeTo_vecGame (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) (qMax : ℕ) (adversary : Forger) :
    CloseTo (bbsQsdhIdealVecGame P r n d qMax adversary)
      (qsdhExperimentAt P.toPairingGroupFamily d qMax (bbsToQSDHAdversary P r adversary) n)
      ((((qMax + 2 * r + 4 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let q := P.G₀.order d
  let runTuple (x : ZMod q) (b : Bool) (jStar : Fin (dyadicSize qMax))
      (p : BBSMask7 q r qMax) : Game :=
    bbsRedRunGame P d r adversary x
      (bbsRedEnvOfVecs P r n d qMax x b jStar.val p.1 p.2.1 p.2.2.1 p.2.2.2.1
        p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
  let runVec (x : ZMod q) (b : Bool) (jStar : Fin (dyadicSize qMax))
      (v : Fin (qMax + 2 * r + 4) → ZMod q) : Game :=
    runTuple x b jStar ((bbsRedVecsEquiv q qMax r).symm v)
  have hlhs : bbsQsdhIdealVecGame P r n d qMax adversary =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
            (PMF.uniformOfFintype (Fin (qMax + 2 * r + 4) → ZMod q)).bind
              (runVec x b jStar) := by
    dsimp only [bbsQsdhIdealVecGame]
    refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun b =>
      congrArg (PMF.bind _) (funext fun jStar => ?_)))
    rw [show (fun (p : BBSMask7 q r qMax) =>
        match p with
        | (bg, gg, b₀, g₀Exp, bs, gs, es) =>
          bbsRedRunGame P d r adversary x
            (bbsRedEnvOfVecs P r n d qMax x b jStar.val bg gg b₀ g₀Exp bs gs es)) =
        runTuple x b jStar from funext fun ⟨_, _, _, _, _, _, _⟩ => rfl]
    exact (Probability.PMF.uniformOfFintype_bind_bijective
      (bbsRedVecsEquiv q qMax r).symm.bijective fun _ => rfl).symm
  have hrhs : qsdhExperimentAt P.toPairingGroupFamily d qMax (bbsToQSDHAdversary P r adversary) n =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
            ((ProbComp.eval (OracleComp.replicateFin (qMax + 2 * r + 4)
                (P.G₀.sampleExp n d))).map fun v i => (v i : ZMod q)).bind
              (runVec x b jStar) := by
    dsimp only [qsdhExperimentAt, BonehBoyenSig.qsdhGame, bbsToQSDHAdversary, bbsRedRunAndPost]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    simp only [PrimeOrderGroupFamily.length_powerTable, show qMax + 1 + 1 - 2 = qMax by omega,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_sampleDyadicIndex,
      ← OracleComp.map_ofFn_replicateFin, ProbComp.eval_map, ProbComp.eval_pure, pmf_norm,
      Function.comp_def, ProbOracleComp.eval_run_interpret_eq_runWith, bbsRedPrepareEnv_ofFn_eq]
    have hbasen : ∀ x b j bg gg b₀ g₀ bs gs es,
        (bbsRedEnvOfVecs P r n d qMax x b j bg gg b₀ g₀ bs gs es).base.n = n :=
      fun _ _ _ _ _ _ _ _ _ _ => rfl
    have hbased : ∀ x b j bg gg b₀ g₀ bs gs es,
        (bbsRedEnvOfVecs P r n d qMax x b j bg gg b₀ g₀ bs gs es).base.d = d :=
      fun _ _ _ _ _ _ _ _ _ _ => rfl
    refine congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun jStar =>
      congrArg (PMF.bind _) (funext fun zs => ?_)))
    dsimp only [runVec, runTuple, bbsRedRunGame, bbsRedVecsEquiv, bbsQsdhWin]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rw [hbasen, hbased]
    rfl
  rw [hlhs, hrhs]
  peel_binds
  simpa only [add_zero] using
    (P.G₀.closeTo_replicateFin_sampleExp n d (qMax + 2 * r + 4)).bind
      (fun v _ => CloseTo.refl (runVec x b jStar v))

private theorem qsdhIdealVecGame_two_mul_apply_true (P : DecodablePairingGroupFamily)
    (r n : ℕ) (d : P.G₀.Desc) (qMax : ℕ) (adversary : Forger) :
    let branch := bbsQsdhIdealVecBranch P r n d qMax adversary
    (2 : ℝ≥0∞) * (bbsQsdhIdealVecGame P r n d qMax adversary) true =
      (branch false) true + (branch true) true := by
  intro branch
  let q := P.G₀.order d
  have hs : (bbsQsdhIdealVecGame P r n d qMax adversary) true =
      (2 : ℝ≥0∞)⁻¹ * (branch false) true + (2 : ℝ≥0∞)⁻¹ * (branch true) true := by
    dsimp only [bbsQsdhIdealVecGame, branch, bbsQsdhIdealVecBranch]
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, Fintype.card_bool,
      Nat.cast_ofNat]
    rw [Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _, Finset.sum_comm, Fintype.sum_bool,
      add_comm]
    have hpull : ∀ F : ZMod q → ℝ≥0∞,
        (∑ x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * F x)) =
          (2 : ℝ≥0∞)⁻¹ * (∑ x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ * F x) := fun F => by
      simp_rw [mul_left_comm (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ (2 : ℝ≥0∞)⁻¹]
      exact (Finset.mul_sum _ _ _).symm
    rw [hpull, hpull]
  rw [hs, mul_add, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero (by simp),
    one_mul, one_mul]

private theorem decodeMsgVector_eq_some_iff_natList {q r : ℕ} [Fact q.Prime] (w : List Bool)
    (mNats : List ℕ) :
    natListDecoder.decode w = some mNats ∧ mNats.length = r ∧ mNats.all (· < q) = true ↔
      ∃ m : Fin r → ZMod q, decodeMsgVector q r w = some m ∧
        mNats = (List.ofFn fun i => (m i).val) ∧ w = encodeMsgVector m := by
  constructor
  · rintro ⟨hdec, hlen, hall⟩
    have hall' : ∀ v ∈ mNats, v < q := fun v hv =>
      decide_eq_true_eq.mp (List.all_eq_true.mp hall v hv)
    let m : Fin r → ZMod q := fun i => (mNats.getD i.val 0 : ZMod q)
    have hmList : mNats = List.ofFn fun i : Fin r => (m i).val :=
      List.ext_getElem (by simp [hlen]) fun i hi1 _ => by
        have hiLt := hall' mNats[i] (List.getElem_mem hi1)
        simp [m, ZMod.val_natCast, Nat.mod_eq_of_lt hiLt, List.getD_eq_getElem?_getD, hi1]
    have hw : w = encodeMsgVector m := by
      rw [← (natListDecoder.decode_eq_some_iff w mNats).mp hdec, hmList]; rfl
    exact ⟨m, by rw [hw]; exact decodeMsgVector_encode m, hmList, hw⟩
  · rintro ⟨m, _, rfl, rfl⟩
    exact ⟨natListDecoder.decode_enc _, List.length_ofFn, list_ofFn_zmodVal_all_lt m⟩

private noncomputable def bbsStateProj (q : ℕ) (st : List (ℕ × List ℕ)) :
    List (ZMod q × List Bool) :=
  st.map fun p => ((p.1 : ZMod q), encList encNat p.2)

private theorem runWith_bbsTapeWord_tapeInv (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    {α : Type} {k : ℕ} {prog : FunctionOracleComp Unit α} (hQ : prog.IsQueryBounded k)
    (st : List (ZMod (P.G₀.order d) × List Bool)) (hk : st.length + k ≤ Q)
    (hinv : (st.map Prod.fst).reverse = (List.ofFn fun i : Fin Q => es i).take st.length)
    {out : α} {st' : List (ZMod (P.G₀.order d) × List Bool)}
    (hmem : (out, st') ∈ (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es)
      prog st).support) :
    st'.length ≤ Q ∧
      (st'.map Prod.fst).reverse = (List.ofFn fun i : Fin Q => es i).take st'.length := by
  let inv (rem : ℕ) (s : List (ZMod (P.G₀.order d) × List Bool)) : Prop :=
    s.length + rem ≤ Q ∧ (s.map Prod.fst).reverse = (List.ofFn fun i : Fin Q => es i).take s.length
  have hres : inv 0 st' :=
    hQ.run_interpret_invariant (bbsTapeFunctionOracle P n d r params x es) inv
      (fun _ _ h => ⟨by omega, h.2⟩) (fun rem q s hs a s₁ ha => by
        dsimp only [bbsTapeFunctionOracle] at ha
        cases hm : decodeMsgVector (P.G₀.order d) r q.2 with
        | none =>
          simp only [hm, PMF.mem_support_pure_iff, Prod.mk.injEq] at ha
          exact ⟨by rw [ha.2]; omega, by rw [ha.2]; exact hs.2⟩
        | some msg =>
          simp only [hm, PMF.mem_support_map_iff] at ha
          rcases ha with ⟨sRaw, -, hEq⟩
          have hlt : s.length < Q := by omega
          have hs₁ : s₁ = (es ⟨s.length, hlt⟩, q.2) :: s := by
            simp only [hlt, ↓reduceDIte] at hEq
            split_ifs at hEq <;> exact (Prod.mk.inj hEq).2.symm
          refine ⟨by rw [hs₁]; simp; omega, ?_⟩
          rw [hs₁, List.map_cons, Prod.fst, List.reverse_cons, List.length_cons, hs.2,
            List.take_succ_eq_append_getElem (by simp [hlt])]
          simp)
      ⟨hk, hinv⟩ out st' (by simpa only [← ProbOracleComp.runWith_eq_run_interpret] using hmem)
  exact ⟨by simpa using hres.1, hres.2⟩

private theorem bbsTapeWord_queriedEs_iff {q Q : ℕ} (es : Fin Q → ZMod q)
    (st : List (ZMod q × List Bool))
    (hinv : (st.map Prod.fst).reverse = (List.ofFn fun i : Fin Q => es i).take st.length)
    (eStar : ZMod q) :
    eStar ∈ st.map Prod.fst ↔ ∃ k : Fin Q, k.val < st.length ∧ es k = eStar := by
  have hmemRev : eStar ∈ st.map Prod.fst ↔ eStar ∈ (st.map Prod.fst).reverse := by
    rw [List.mem_reverse]
  rw [hmemRev, hinv]
  constructor
  · intro hm
    rcases List.mem_iff_getElem.mp hm with ⟨i, hi, hei⟩
    simp only [List.length_take, List.length_ofFn, lt_min_iff] at hi
    refine ⟨⟨i, hi.2⟩, hi.1, ?_⟩
    simpa [List.getElem_take, List.getElem_ofFn] using hei
  · rintro ⟨k, hk, rfl⟩
    have : es k = ((List.ofFn fun i : Fin Q => es i).take st.length)[k.val]'(by
        simp [List.length_take, List.length_ofFn, hk, k.isLt]) := by
      simp [List.getElem_take]
    rw [this]
    exact List.getElem_mem _

private theorem runWith_bbsTapeWord_suffix (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    {α : Type} (prog : FunctionOracleComp Unit α)
    (st : List (ZMod (P.G₀.order d) × List Bool)) {out : α}
    {st' : List (ZMod (P.G₀.order d) × List Bool)}
    (h : (out, st') ∈ (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es)
      prog st).support) :
    st <:+ st' := by
  refine ProbOracleComp.runWith_invariant _ (st <:+ ·) (fun q s hs a s' hm => ?_) prog st
    (List.suffix_refl st) out st' h
  dsimp only [bbsTapeFunctionOracle] at hm
  cases hdec : decodeMsgVector (P.G₀.order d) r q.2 with
  | none =>
    simp only [hdec, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
    exact hm.2 ▸ hs
  | some msg =>
    simp only [hdec, PMF.mem_support_map_iff] at hm
    rcases hm with ⟨sRaw, -, hEq⟩
    split_ifs at hEq <;> exact (Prod.mk.inj hEq).2 ▸ hs.trans (List.suffix_cons _ _)

private theorem runWith_bbsTapeWord_update_unused (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    (k₀ : Fin Q) (v : ZMod (P.G₀.order d)) {α : Type} (prog : FunctionOracleComp Unit α) :
    ∀ (st : List (ZMod (P.G₀.order d) × List Bool)) (out : α)
      (st' : List (ZMod (P.G₀.order d) × List Bool)), st'.length ≤ k₀.val →
      (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x
          (Function.update es k₀ v)) prog st) (out, st') =
        (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog st)
          (out, st') := by
  induction prog using OracleComp.induction with
  | pure a => intro st out st' _; simp [ProbOracleComp.runWith_pure]
  | query_bind q cont ih =>
    intro st out st' hlen
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q with
    | inl m =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm, PMF.bind_apply]
      refine tsum_congr fun w => congrArg _ ?_
      simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
        ih w st out st' hlen
    | inr extQ =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
      dsimp only [StateT.run, OracleComp.sumHandler_inr, bbsTapeFunctionOracle]
      cases hm : decodeMsgVector (P.G₀.order d) r extQ.2 with
      | none =>
        simp only [PMF.pure_bind]
        simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run] using
          ih [] st out st' hlen
      | some msg =>
        by_cases hlt : st.length < Q
        · by_cases hltK : st.length < k₀.val
          · have hne : (⟨st.length, hlt⟩ : Fin Q) ≠ k₀ := fun h => by
              rw [← h] at hltK; exact Nat.lt_irrefl _ hltK
            simp only [hlt, ↓reduceDIte, Function.update_of_ne hne, PMF.bind_map, PMF.bind_apply]
            refine tsum_congr fun sRaw => congrArg (_ * ·) ?_
            simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run,
              Function.comp_def] using ih _ _ out st' hlen
          · have hzero : ∀ (es' : Fin Q → ZMod (P.G₀.order d))
                (a : List Bool) (e : ZMod (P.G₀.order d)),
                (OracleComp.interpret (OracleComp.sumHandler
                  (fun n => StateT.lift (ProbComp.unifOracle n))
                  (bbsTapeFunctionOracle P n d r params x es')) (cont a)
                  ((e, extQ.2) :: st)) (out, st') = 0 := by
              by_contra hne
              push Not at hne
              rcases hne with ⟨es', a, e, hne⟩
              have hsupp := (PMF.mem_support_iff _ (out, st')).mpr hne
              have hlen2 := (runWith_bbsTapeWord_suffix P n d r params x es' (cont a)
                ((e, extQ.2) :: st) (by
                  simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run]
                    using hsupp)).length_le
              simp only [List.length_cons] at hlen2
              omega
            simp only [PMF.bind_map, PMF.bind_apply, Function.comp_def]
            trans (0 : ℝ≥0∞)
            · convert tsum_zero with sRaw
              split_ifs <;> simp [hzero (Function.update es k₀ v)]
            · symm
              convert tsum_zero with sRaw
              split_ifs <;> simp [hzero es]
        · simp only [hlt, ↓reduceDIte, PMF.bind_map, PMF.bind_apply]
          refine tsum_congr fun sRaw => congrArg (_ * ·) ?_
          simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run, Function.comp_def] using
            ih _ _ out st' hlen

private theorem mod_addScaledNat_ofFn {q : ℕ} [NeZero q] {r : ℕ}
    (b b₀ s : ZMod q) (m bs : Fin r → ZMod q) :
    (b.val + s.val * b₀.val + addScaledNat q r 0
      (List.ofFn fun i => (m i).val) (List.ofFn fun i => (bs i).val)) % q =
      (b + s * b₀ + ∑ i : Fin r, m i * bs i).val := by
  rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
    addScaledNat_zmod_cast, Nat.cast_zero, zero_add]
  simp [List.getD_eq_getElem?_getD]

private theorem bbsRedEnvOfVecs_fields (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d))
    (b : Bool) (jStar : ℕ) (bg gg b₀ g₀Exp : ZMod (P.G₀.order d))
    (bs gs : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d)) :
    let env := bbsRedEnvOfVecs P r n d qMax x b jStar bg gg b₀ g₀Exp bs gs es
    env.masks.bg = bg.val ∧ env.masks.gg = gg.val ∧
      env.masks.b₀ = b₀.val ∧ env.masks.g₀Exp = g₀Exp.val ∧
      env.vecs.bs = (List.ofFn fun i => (bs i).val) ∧
      env.vecs.gs = (List.ofFn fun i => (gs i).val) ∧
      env.vecs.es = (List.ofFn fun i => (es i).val) := by
  have hq : 0 < P.G₀.order d := (P.G₀.prime_order d).pos
  have : NeZero (P.G₀.order d) := ⟨hq.ne'⟩
  have ht := list_drop_take_of_three_ofFn bg.val gg.val b₀.val g₀Exp.val
    (fun i : Fin r => (bs i).val) (fun i : Fin r => (gs i).val)
    (fun i : Fin qMax => (es i).val)
  rcases ht with ⟨h0, h1, h2, h3, hbs, hgs, hes⟩
  have hpw : (P.G₀.powerTable d (qMax + 1) x).length - 2 =
      qMax := by simp [PrimeOrderGroupFamily.length_powerTable]
  dsimp only [bbsRedEnvOfVecs, bbsRedPrepareEnv]
  rw [h0, h1, h2, h3, hbs, hpw, show 4 + 2 * r = 4 + (r + r) by omega, hgs, hes]
  simp [List.map_ofFn, Function.comp_def, Nat.mod_eq_of_lt (ZMod.val_lt _)]

private theorem bbsRedEnv_params_of_fRoots (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (b : Bool) (jStar : ℕ)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    {fVal : ZMod (P.G₀.order d)} (hf : fVal ≠ 0)
    (hfRoots : ((bbsRedFiberEnv P r n d x b jStar hf bg b₀ w₀ w₁ bs wi es).pre.fRoots.map
        fun (t : ℕ) => x + (t : ZMod (P.G₀.order d))).prod = fVal) :
    let q := P.G₀.order d
    let env := bbsRedFiberEnv P r n d x b jStar hf bg b₀ w₀ w₁ bs wi es
    let params := bbsRedKeyParams P d w₀ w₁ wi
    (env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod q)).prod = fVal ∧
    bbsRedParamsOf P.toPairingGroupFamily d r x fVal env.masks.bg env.masks.gg
        env.masks.b₀ env.masks.g₀Exp
        (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
        (fun i => (env.vecs.gs.getD i.val 0 : ZMod q)) = params ∧
    env.pre.pkWord = bbsRedKeyPK P d w₀ w₁ x wi := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q env params
  let φ (z : ZMod q) := (bbsRedMaskBijection fVal z x hf).symm
  have henv : bbsRedEnvOfVecs P r n d qMax x b jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es = env := rfl
  obtain ⟨hbg, hgg, hb₀, hg₀, hbsL, hgsL, _⟩ :=
    bbsRedEnvOfVecs_fields P r n d x b jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
  rw [henv] at hbg hgg hb₀ hg₀ hbsL hgsL
  have hparams : bbsRedParamsOf P.toPairingGroupFamily d r x fVal env.masks.bg env.masks.gg
      env.masks.b₀ env.masks.g₀Exp
      (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
      (fun i => (env.vecs.gs.getD i.val 0 : ZMod q)) = params := by
    have hbs : ∀ i : Fin r, (env.vecs.bs.getD i.val 0 : ZMod q) = bs i := fun i => by
      rw [hbsL]; simp [List.getD_eq_getElem?_getD]
    have hgs : ∀ i : Fin r, (env.vecs.gs.getD i.val 0 : ZMod q) = φ (bs i) (wi i) := fun i => by
      rw [hgsL]; simp [List.getD_eq_getElem?_getD]
    dsimp only [bbsRedParamsOf, params, bbsRedKeyParams]
    rw [hbg, hgg, hb₀, hg₀]
    simp only [ZMod.natCast_zmod_val, hbs, hgs, φ]
    simp [bbsRedMaskBijection, ← mul_assoc, mul_inv_cancel₀ hf]
  refine ⟨hfRoots, hparams, ?_⟩
  have hpk := bbsRedPrepareEnv_pkWord P r n d (qMax := qMax) x b jStar
    ([bg.val, (φ bg w₀).val, b₀.val, (φ b₀ w₁).val] ++
      (List.ofFn fun i : Fin r => (bs i).val) ++
      (List.ofFn fun i : Fin r => (φ (bs i) (wi i)).val) ++
      (List.ofFn fun i : Fin qMax => (es i).val))
  have henvPrep : bbsRedPrepareEnv P r
      ⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₀.powerTable d (qMax + 1) x⟩ b jStar
      ([bg.val, (φ bg w₀).val, b₀.val, (φ b₀ w₁).val] ++
        (List.ofFn fun i : Fin r => (bs i).val) ++
        (List.ofFn fun i : Fin r => (φ (bs i) (wi i)).val) ++
        (List.ofFn fun i : Fin qMax => (es i).val)) = env := rfl
  dsimp only at hpk
  rw [henvPrep] at hpk
  rw [hpk, hfRoots, hparams]; rfl

private theorem bbsRedEnv_false_params (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (jStar : ℕ)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ j : Fin qMax, x + es j ≠ 0) :
    let q := P.G₀.order d
    let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
    let env := bbsRedFiberEnv P r n d x false jStar hf bg b₀ w₀ w₁ bs wi es
    let params := bbsRedKeyParams P d w₀ w₁ wi
    (env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod q)).prod = fVal ∧
    bbsRedParamsOf P.toPairingGroupFamily d r x fVal env.masks.bg env.masks.gg
        env.masks.b₀ env.masks.g₀Exp
        (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
        (fun i => (env.vecs.gs.getD i.val 0 : ZMod q)) = params ∧
    env.pre.pkWord = bbsRedKeyPK P d w₀ w₁ x wi := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf env params
  refine bbsRedEnv_params_of_fRoots P r n d x false jStar bg b₀ w₀ w₁ bs wi es hf ?_
  have hesL := (bbsRedEnvOfVecs_fields P r n d x false jStar bg
    ((bbsRedMaskBijection fVal bg x hf).symm w₀) b₀
    ((bbsRedMaskBijection fVal b₀ x hf).symm w₁) bs
    (fun i => (bbsRedMaskBijection fVal (bs i) x hf).symm (wi i)) es).2.2.2.2.2.2
  have hfR_eq : env.pre.fRoots = env.vecs.es := rfl
  change (env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod q)).prod = fVal
  rw [hfR_eq, show env.vecs.es = _ from hesL, List.map_ofFn, List.prod_ofFn]
  simp [fVal]

private theorem eval_bbsRedHandler_none (P : DecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (req : Unit × List Bool)
    (st : List (ℕ × List ℕ))
    (hm : decodeMsgVector (P.G₀.order env.base.d) r req.2 = none) :
    ProbComp.eval (bbsRedHandler P r env req st) = PMF.pure ([], st) := by
  have hprime : Fact (P.G₀.order env.base.d).Prime := ⟨P.G₀.prime_order env.base.d⟩
  let q := P.G₀.order env.base.d
  dsimp only [bbsRedHandler]
  cases hnat : natListDecoder.decode req.2 with
  | none => simp only [ProbComp.eval_pure]
  | some mNats =>
    have hbad : ¬(mNats.length = r ∧ mNats.all (· < q) = true) := fun h => by
      rcases (decodeMsgVector_eq_some_iff_natList req.2 mNats).mp ⟨hnat, h⟩ with ⟨m, hm', _⟩
      change decodeMsgVector q r req.2 = none at hm
      rw [hm] at hm'; cases hm'
    have hif : ((mNats.length == r) && mNats.all (· < q)) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases hl : mNats.length = r
      · right; rw [← Bool.not_eq_true]; exact fun ha => hbad ⟨hl, ha⟩
      · left; exact hl
    dsimp only; rw [hif]
    simp only [Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

private theorem eval_bbsRedHandler_some (P : DecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (req : Unit × List Bool)
    (st : List (ℕ × List ℕ)) (m : Fin r → ZMod (P.G₀.order env.base.d))
    (hm : decodeMsgVector (P.G₀.order env.base.d) r req.2 = some m) :
    ProbComp.eval (bbsRedHandler P r env req st) =
      (ProbComp.eval (P.G₀.sampleExp env.base.n env.base.d)).map fun sRaw : ℕ =>
        bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val) sRaw st := by
  have hprime : Fact (P.G₀.order env.base.d).Prime := ⟨P.G₀.prime_order env.base.d⟩
  have hw := encodeMsgVector_eq_of_decode_eq_some hm
  rcases (decodeMsgVector_eq_some_iff_natList req.2 _).mpr ⟨m, hm, rfl, hw⟩ with
    ⟨hnat, _, hmall⟩
  dsimp only [bbsRedHandler]; rw [hnat]; dsimp only
  have hmlen : (List.ofFn fun i : Fin r => (m i).val).length = r := List.length_ofFn
  rw [hmlen, beq_self_eq_true, Bool.true_and, hmall]
  simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure]; rfl

private theorem evalPowers_bbsRedCommit_eq (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {r qMax : ℕ} (x : ZMod (P.G₀.order d)) (env : BBSRedEnv P.toPairingGroupFamily)
    (fVal : ZMod (P.G₀.order d)) (hf : fVal ≠ 0)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d)) (bs wi : Fin r → ZMod (P.G₀.order d))
    (hbg : env.masks.bg = bg.val)
    (hgg : env.masks.gg = ((bbsRedMaskBijection fVal bg x hf).symm w₀).val)
    (hb₀ : env.masks.b₀ = b₀.val)
    (hg₀ : env.masks.g₀Exp = ((bbsRedMaskBijection fVal b₀ x hf).symm w₁).val)
    (hbsL : env.vecs.bs = List.ofFn fun i => (bs i).val)
    (hgsL : env.vecs.gs = List.ofFn fun i =>
      ((bbsRedMaskBijection fVal (bs i) x hf).symm (wi i)).val)
    (hpw : env.base.powerWords = P.G₀.powerTable d (qMax + 1) x)
    (e s : ZMod (P.G₀.order d)) (m : Fin r → ZMod (P.G₀.order d)) (roots : List ℕ)
    (hlenR : roots.length ≤ qMax)
    (hom : (roots.map fun (t : ℕ) => x + (t : ZMod (P.G₀.order d))).prod = (x + e)⁻¹ * fVal) :
    let q := P.G₀.order d
    let mNats := List.ofFn fun i : Fin r => (m i).val
    let BNat := (env.masks.bg + s.val * env.masks.b₀ + addScaledNat q r 0 mNats env.vecs.bs) % q
    let CNat := (env.masks.gg + s.val * env.masks.g₀Exp + addScaledNat q r 0 mNats env.vecs.gs) % q
    let params := bbsRedKeyParams P d w₀ w₁ wi
    P.G₀.evalPowers (P.G₀.elemLenBound d) d
        (PrimeOrderGroupFamily.polyMulLinearMod q BNat CNat (BonehBoyenSig.polyProd q 1 roots))
        env.base.powerWords =
      P.G₀.encode d ((x + e)⁻¹ • msgCommit params s m) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  intro q mNats BNat CNat params
  let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
  have hB : (BNat : ZMod q) = bg + s * b₀ + ∑ i : Fin r, m i * bs i := by
    simp only [BNat]
    rw [hbg, hb₀, hbsL, mod_addScaledNat_ofFn bg b₀ s m bs, ZMod.natCast_zmod_val]
  have hC : (CNat : ZMod q) = φ bg w₀ + s * φ b₀ w₁ + ∑ i : Fin r, m i * φ (bs i) (wi i) := by
    simp only [CNat]
    rw [hgg, hg₀, hgsL, mod_addScaledNat_ofFn (φ bg w₀) (φ b₀ w₁) s m (fun i => φ (bs i) (wi i)),
      ZMod.natCast_zmod_val]
  have hmc := msgCommit_bbsRedParamsOf P.toPairingGroupFamily d r x fVal bg (φ bg w₀)
    b₀ (φ b₀ w₁) bs (fun i => φ (bs i) (wi i)) s m
  have hpar2 : bbsRedParamsOf P.toPairingGroupFamily d r x fVal bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) = params := by
    dsimp only [bbsRedParamsOf, params, bbsRedKeyParams, toBBSParams]
    simp [φ, bbsRedMaskBijection, ← mul_assoc, mul_inv_cancel₀ hf]
  rw [hpar2] at hmc
  rw [evalPowers_polyMulLinearMod P d x BNat CNat roots hlenR env.base.powerWords hpw,
    hom, hB, hC, mul_assoc, ← smul_smul, ← hmc]

private theorem bbsRedEnv_step_nonSpecial_post (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (b : Bool) (jStar : ℕ)
    {fVal : ZMod (P.G₀.order d)} (hf : fVal ≠ 0)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d)) (bs wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d))
    (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ)
    (st : List (ℕ × List ℕ)) (hlen : st.length < qMax)
    (hnotSpec : ¬(b = true ∧ st.length = jStar ∧ jStar < qMax))
    (hroots :
      let rootsJ := if b && (jStar < qMax) then
        omitTwoIdx jStar st.length (List.ofFn fun i : Fin qMax => (es i).val)
      else (List.ofFn fun i : Fin qMax => (es i).val).eraseIdx st.length
      rootsJ.length ≤ qMax ∧
        (rootsJ.map fun (t : ℕ) => x + (t : ZMod (P.G₀.order d))).prod =
          (x + es ⟨st.length, hlen⟩)⁻¹ * fVal) :
    let q := P.G₀.order d
    let env := bbsRedFiberEnv P r n d x b jStar hf bg b₀ w₀ w₁ bs wi es
    let params := bbsRedKeyParams P d w₀ w₁ wi
    let mNats := List.ofFn fun i : Fin r => (m i).val
    let e := es ⟨st.length, hlen⟩
    let s : ZMod q := (sRaw : ZMod q)
    bbsRedHandlerPost P r env st.length mNats sRaw st =
      (encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e s).A, e.val, s.val⟩,
        (e.val, mNats) :: st) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  intro q env params mNats e s
  let φ (z : ZMod q) := (bbsRedMaskBijection fVal z x hf).symm
  obtain ⟨hbg, hgg, hb₀, hg₀, hbsL, hgsL, hesL⟩ :=
    bbsRedEnvOfVecs_fields P r n d x b jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
  have hqM : env.vecs.es.length = qMax := by
    change (bbsRedEnvOfVecs P r n d qMax x b jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es).vecs.es.length = qMax
    rw [hesL, List.length_ofFn]
  have hesGet : env.vecs.es.getD st.length 0 = e.val := by
    change (bbsRedEnvOfVecs P r n d qMax x b jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es).vecs.es.getD st.length 0 = e.val
    rw [hesL]; simp [e, List.getD_eq_getElem?_getD, hlen]
  let rootsJ := if b && (jStar < qMax) then
    omitTwoIdx jStar st.length (List.ofFn fun i : Fin qMax => (es i).val)
  else (List.ofFn fun i : Fin qMax => (es i).val).eraseIdx st.length
  have ha := evalPowers_bbsRedCommit_eq P d x env fVal hf bg b₀ w₀ w₁ bs wi
    hbg hgg hb₀ hg₀ hbsL hgsL rfl e s m rootsJ hroots.1 hroots.2
  have hcondF : (env.pre.b && (st.length == env.vecs.jStar) &&
      (env.vecs.jStar < env.vecs.es.length)) = false := by
    simp only [show env.pre.b = b from rfl, show env.vecs.jStar = jStar from rfl, hqM]
    simpa [Bool.and_eq_true, beq_iff_eq] using hnotSpec
  have hrootsEq : (if env.pre.b && (env.vecs.jStar < env.vecs.es.length) then
      omitTwoIdx env.vecs.jStar st.length env.vecs.es else env.vecs.es.eraseIdx st.length) =
      rootsJ := by
    rw [show env.pre.b = b from rfl, show env.vecs.jStar = jStar from rfl, hqM,
      show env.vecs.es = _ from hesL]
  dsimp only [bbsRedHandlerPost]
  rw [show env.base.d = d from rfl, hcondF, hrootsEq, hesGet]
  simp only [s, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt _), Bool.false_eq_true, ↓reduceIte]
    at ha ⊢
  exact Prod.ext (congrArg (fun aw => encSigPayloadWord ⟨aw, e.val, sRaw % q⟩) ha) rfl

private theorem bbsRedEnv_step_nonSpecial_eval (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (b : Bool) (jStar : ℕ)
    {fVal : ZMod (P.G₀.order d)} (hf : fVal ≠ 0)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d)) (bs wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d))
    (req : Unit × List Bool) (m : Fin r → ZMod (P.G₀.order d))
    (hm : decodeMsgVector (P.G₀.order d) r req.2 = some m)
    (st : List (ℕ × List ℕ)) (hlen : st.length < qMax)
    (hnotSpec : ¬(b = true ∧ st.length = jStar ∧ jStar < qMax))
    (hroots :
      let rootsJ := if b && (jStar < qMax) then
        omitTwoIdx jStar st.length (List.ofFn fun i : Fin qMax => (es i).val)
      else (List.ofFn fun i : Fin qMax => (es i).val).eraseIdx st.length
      rootsJ.length ≤ qMax ∧
        (rootsJ.map fun (t : ℕ) => x + (t : ZMod (P.G₀.order d))).prod =
          (x + es ⟨st.length, hlen⟩)⁻¹ * fVal) :
    let q := P.G₀.order d
    let env := bbsRedFiberEnv P r n d x b jStar hf bg b₀ w₀ w₁ bs wi es
    let params := bbsRedKeyParams P d w₀ w₁ wi
    let e := es ⟨st.length, hlen⟩
    let mNats := List.ofFn fun i : Fin r => (m i).val
    ProbComp.eval (bbsRedHandler P r env req st) =
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
        (encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
            e.val, (sRaw : ZMod q).val⟩,
          (e.val, mNats) :: st) := by
  intro q env params e mNats
  rw [eval_bbsRedHandler_some P r env req st m hm]
  exact congrArg (PMF.map · _) (funext fun sRaw =>
    bbsRedEnv_step_nonSpecial_post P r n d x b jStar hf bg b₀ w₀ w₁ bs wi es m sRaw st hlen
      hnotSpec hroots)

private theorem bbsRedEnv_step_nonSpecial (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (b : Bool) (jStar : ℕ)
    {fVal : ZMod (P.G₀.order d)} (hf : fVal ≠ 0)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d)) (bs wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d))
    (req : Unit × List Bool) (st : List (ℕ × List ℕ)) (hlen : st.length < qMax)
    (heNZ : x + es ⟨st.length, hlen⟩ ≠ 0)
    (hnotSpec : ¬(b = true ∧ st.length = jStar ∧ jStar < qMax))
    (hroots :
      let rootsJ := if b && (jStar < qMax) then
        omitTwoIdx jStar st.length (List.ofFn fun i : Fin qMax => (es i).val)
      else (List.ofFn fun i : Fin qMax => (es i).val).eraseIdx st.length
      rootsJ.length ≤ qMax ∧
        (rootsJ.map fun (t : ℕ) => x + (t : ZMod (P.G₀.order d))).prod =
          (x + es ⟨st.length, hlen⟩)⁻¹ * fVal) :
    let q := P.G₀.order d
    let env := bbsRedFiberEnv P r n d x b jStar hf bg b₀ w₀ w₁ bs wi es
    let params := bbsRedKeyParams P d w₀ w₁ wi
    ((ProbComp.eval (bbsRedHandler P r env req st)).map (fun (a, s') => (a, bbsStateProj q s'))) =
      bbsTapeFunctionOracle P n d r params x es req (bbsStateProj q st) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  intro q env params
  cases hm : decodeMsgVector q r req.2 with
  | none =>
    rw [eval_bbsRedHandler_none P r env req st hm]
    dsimp only [bbsTapeFunctionOracle]
    rw [hm]
    simp
  | some m =>
    have hw := encodeMsgVector_eq_of_decode_eq_some hm
    have hlenProj : (bbsStateProj q st).length = st.length := by simp [bbsStateProj]
    rw [bbsRedEnv_step_nonSpecial_eval P r n d x b jStar hf bg b₀ w₀ w₁ bs wi es req m hm st
      hlen hnotSpec hroots, PMF.map_comp]
    dsimp only [bbsTapeFunctionOracle]
    rw [hm]
    simp only [hlenProj, hlen, ↓reduceDIte, heNZ, ↓reduceIte]
    refine congrArg (PMF.map · _) (funext fun sRaw => ?_)
    simp only [Function.comp_def, bbsStateProj, List.map_cons, ZMod.natCast_zmod_val, hw]
    rfl

private theorem bbsRedEnv_false_roots {q qMax : ℕ} [Fact q.Prime] (x : ZMod q)
    (es : Fin qMax → ZMod q) (hGood : ∀ j : Fin qMax, x + es j ≠ 0)
    (j : ℕ) (hlen : j < qMax) :
    let roots := (List.ofFn fun i : Fin qMax => (es i).val).eraseIdx j
    roots.length ≤ qMax ∧
      (roots.map fun (t : ℕ) => x + (t : ZMod q)).prod =
        (x + es ⟨j, hlen⟩)⁻¹ * (∏ k : Fin qMax, (x + es k)) := by
  intro roots
  refine ⟨(List.length_eraseIdx_le _ _).trans (by simp), ?_⟩
  have hprod := eraseIdx_prod_roots x j (List.ofFn fun i : Fin qMax => (es i).val) (by simp [hlen])
  have hget : (List.ofFn fun i : Fin qMax => (es i).val).getD j 0 = (es ⟨j, hlen⟩).val := by
    simp [List.getD_eq_getElem?_getD, hlen]
  have hall : ((List.ofFn fun i : Fin qMax => (es i).val).map
        fun (t : ℕ) => x + (t : ZMod q)).prod =
      ∏ k : Fin qMax, (x + es k) := by
    rw [List.map_ofFn, List.prod_ofFn]; simp
  rw [hget, ZMod.natCast_zmod_val, hall] at hprod
  exact (eq_inv_mul_iff_mul_eq₀ (hGood ⟨j, hlen⟩)).mpr hprod

private theorem bbsRedHandler_length_bounds (P : DecodablePairingGroupFamily) (r : ℕ)
    (env : BBSRedEnv P.toPairingGroupFamily) (req : Unit × List Bool)
    (st : List (ℕ × List ℕ)) {a : List Bool} {s' : List (ℕ × List ℕ)}
    (hmem : (a, s') ∈ (ProbComp.eval (bbsRedHandler P r env req st)).support) :
    st.length ≤ s'.length ∧ s'.length ≤ st.length + 1 := by
  dsimp only [bbsRedHandler] at hmem
  cases hnat : natListDecoder.decode req.2 with
  | none =>
    simp only [hnat, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    rw [hmem.2]; exact ⟨le_rfl, Nat.le_succ _⟩
  | some mNats =>
    rw [hnat] at hmem
    by_cases hchk : (mNats.length == r && mNats.all (· < P.G₀.order env.base.d)) = true
    · dsimp only at hmem
      rw [ite_eq_left hchk] at hmem
      supp_cases hmem with ⟨sRaw, -, hs⟩
      dsimp only [bbsRedHandlerPost] at hs
      split_ifs at hs <;> (have h2 := congrArg Prod.snd hs; dsimp only at h2; rw [h2]; simp)
    · have hchkF : (mNats.length == r && mNats.all (· < P.G₀.order env.base.d)) = false :=
        Bool.eq_false_iff.mpr hchk
      simp only [hchkF, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      rw [hmem.2]; exact ⟨le_rfl, Nat.le_succ _⟩

private theorem bbsRedEnv_runWith_of_step (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d))
    (env : BBSRedEnv P.toPairingGroupFamily)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (es : Fin qMax → ZMod (P.G₀.order d)) (lo : ℕ)
    (hstep : ∀ req (st : List (ℕ × List ℕ)), lo ≤ st.length → st.length < qMax →
      ((ProbComp.eval (bbsRedHandler P r env req st)).map
          (fun (a, s') => (a, bbsStateProj (P.G₀.order d) s'))) =
        bbsTapeFunctionOracle P n d r params x es req (bbsStateProj (P.G₀.order d) st))
    {α : Type} {k : ℕ} {prog : FunctionOracleComp Unit α} (hQ : prog.IsQueryBounded k)
    (st : List (ℕ × List ℕ)) (hlo : lo ≤ st.length) (hk : st.length + k ≤ qMax) :
    (ProbOracleComp.runWith (fun req s => ProbComp.eval (bbsRedHandler P r env req s)) prog st).map
        (fun (a, s') => (a, bbsStateProj (P.G₀.order d) s')) =
      ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog
        (bbsStateProj (P.G₀.order d) st) := by
  let q := P.G₀.order d
  let inv (rem : ℕ) (s : List (ℕ × List ℕ)) : Prop := lo ≤ s.length ∧ s.length + rem ≤ qMax
  have hcomm := (hQ.run_interpret_bind_comm_of_invariant
    (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
    (fun (_ : Unit) => bbsTapeFunctionOracle P n d r params x es)
    (fun _ => PMF.pure ()) (bbsStateProj q) inv (fun _ _ h => ⟨h.1, by omega⟩)
    (fun rem req s hs => by
      refine ⟨?_, fun ans s' hm => ?_⟩
      · simp only [PMF.pure_map, PMF.pure_bind]
        rw [← hstep req s hs.1 (by omega), PMF.map_comp]; rfl
      · obtain ⟨h1, h2⟩ := bbsRedHandler_length_bounds P r env req s hm
        exact ⟨hs.1.trans h1, by omega⟩) ⟨hlo, hk⟩).1
  have hproj := congrArg (PMF.map Prod.snd) hcomm
  simp only [PMF.pure_map, PMF.pure_bind, PMF.map_bind,
    ← ProbOracleComp.runWith_eq_run_interpret] at hproj
  simpa only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, Prod.eta,
    PMF.bind_pure] using hproj

private def bbsKeyTupleEquiv (q r : ℕ) :
    (ZMod q × ZMod q × ZMod q × (Fin r → ZMod q)) ≃ (Fin (r + 3) → ZMod q) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) (Fin.consEquiv fun _ : Fin (r + 1) => ZMod q)).trans
      (Fin.consEquiv fun _ : Fin (r + 2) => ZMod q))).trans
    (Fin.consEquiv fun _ : Fin (r + 3) => ZMod q)

private theorem succProbability_type1_unused_k_le (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r qMax : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) (prog : FunctionOracleComp Unit (List Bool × List Bool))
    (k₀ : Fin qMax) :
    let q := P.G₀.order d
    ((PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
      (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog []).map
        fun ((_, sigWord), queried) =>
          (sigPayloadDecoder.decode sigWord).elim false fun ⟨_, eNat, _⟩ =>
            decide (queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) true ≤
      (q : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  rw [uniform_pi_update_sum_eq k₀]
  refine uniform_sum_mul_le _ _ fun es => ?_
  let p := ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog []
  let pred (v : ZMod q) (y : (List Bool × List Bool) × List (ZMod q × List Bool)) : Bool :=
    (sigPayloadDecoder.decode y.1.2).elim false fun ⟨_, eNat, _⟩ =>
      decide (y.2.length ≤ k₀.val ∧ (eNat : ZMod q) = v)
  have hrewrite : ∀ v : ZMod q,
      ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x (Function.update es k₀ v))
          prog []).map fun ((_, sigWord), queried) =>
        (sigPayloadDecoder.decode sigWord).elim false fun ⟨_, eNat, _⟩ =>
          decide (queried.length ≤ k₀.val ∧ (eNat : ZMod q) = Function.update es k₀ v k₀)) true =
        ∑' y, p y * (if pred v y then 1 else 0) := fun v => by
    rw [Probability.PMF.map_apply_true]
    refine tsum_congr fun ⟨⟨mW, sW⟩, st⟩ => ?_
    cases hdec : sigPayloadDecoder.decode sW with
    | none => simp [pred, hdec]
    | some dec =>
      rcases dec with ⟨_, eNat, _⟩
      by_cases hl : st.length ≤ k₀.val
      · rw [runWith_bbsTapeWord_update_unused P n d r params x es k₀ v prog [] (mW, sW) st hl]
        simp [pred, hdec, hl, p]
      · simp [pred, hdec, hl]
  simp_rw [ZMod.card, hrewrite, ← ennreal_tsum_mul_sum1]
  have hpt : ∀ y, p y * ∑ v : ZMod q, (q : ℝ≥0∞)⁻¹ * (if pred v y then 1 else 0) ≤
      p y * (q : ℝ≥0∞)⁻¹ := fun ⟨⟨_, sW⟩, st⟩ => by
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    cases hdec : sigPayloadDecoder.decode sW with
    | none => simp [pred, hdec]
    | some dec =>
      rcases dec with ⟨_, eNat, _⟩
      by_cases hl : st.length ≤ k₀.val
      · simp only [pred, hdec, Option.elim_some, hl, true_and, decide_eq_true_eq, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, le_rfl]
      · simp [pred, hdec, hl]
  exact (tsum_le_tsum hpt).trans_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])

private theorem succProbability_type1_unused_le (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) (r qMax : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) (prog : FunctionOracleComp Unit (List Bool × List Bool)) :
    let q := P.G₀.order d
    ((PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
      (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog []).map
        fun ((_, sigWord), queried) =>
          (sigPayloadDecoder.decode sigWord).elim false fun ⟨_, eNat, _⟩ =>
            decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) true ≤
      (qMax : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
  intro q
  have hsplit : ∀ es : Fin qMax → ZMod q,
      ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog []).map
        fun ((_, sigWord), queried) =>
          (sigPayloadDecoder.decode sigWord).elim false fun ⟨_, eNat, _⟩ =>
            decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) true ≤
        ∑ k₀ : Fin qMax,
          ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog []).map
            fun ((_, sigWord), queried) =>
              (sigPayloadDecoder.decode sigWord).elim false fun ⟨_, eNat, _⟩ =>
                decide (queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) true := fun es =>
    Probability.PMF.map_true_le_sum _ Finset.univ fun ⟨⟨_, sW⟩, st⟩ _ h => by
      cases hdec : sigPayloadDecoder.decode sW with
      | none => simp [hdec] at h
      | some dec =>
        rcases dec with ⟨_, eNat, _⟩
        simp only [hdec, Option.elim_some, decide_eq_true_eq] at h ⊢
        rcases h with ⟨k₀, hk₀⟩
        exact ⟨k₀, Finset.mem_univ k₀, hk₀⟩
  calc ((PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es => _) true
      ≤ ∑ k₀ : Fin qMax, ((PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
          (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog []).map
            fun ((_, sigWord), queried) =>
              (sigPayloadDecoder.decode sigWord).elim false fun ⟨_, eNat, _⟩ =>
                decide (queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) true := by
        simp only [PMF.bind_apply, tsum_fintype]
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun es _ => by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hsplit es) zero_le
    _ ≤ ∑ _k₀ : Fin qMax, (P.G₀.order d : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum fun k₀ _ =>
          succProbability_type1_unused_k_le P n d r qMax params x prog k₀
    _ = (qMax : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by simp

private theorem bbsRed_uniform_badGood_le {q : ℕ} [Fact q.Prime] (qMax : ℕ)
    (x : ZMod q) :
    ((PMF.uniformOfFintype (Fin qMax → ZMod q)).map fun es =>
      decide (∃ j : Fin qMax, x + es j = 0)) true ≤
      (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
  have hunion : ((PMF.uniformOfFintype (Fin qMax → ZMod q)).map fun es =>
        decide (∃ j : Fin qMax, x + es j = 0)) true ≤
      ∑ j : Fin qMax, ((PMF.uniformOfFintype (Fin qMax → ZMod q)).map fun es =>
        decide (x + es j = 0)) true :=
    Probability.PMF.map_true_le_sum _ Finset.univ fun es _ h => by
      rcases decide_eq_true_eq.mp h with ⟨j, hj⟩
      exact ⟨j, Finset.mem_univ j, decide_eq_true hj⟩
  refine hunion.trans ((Finset.sum_le_sum (g := fun _ => (q : ℝ≥0∞)⁻¹) fun j _ => ?_).trans_eq
    (by simp))
  rw [← Probability.PMF.uniformOfFintype_update (γ := ZMod q) j, PMF.map_bind]
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, Function.update_self,
    PMF.bind_const]
  have hdec : (fun v : ZMod q => decide (x + v = 0)) = fun v => decide (v = -x) :=
    funext fun v => decide_eq_decide.mpr add_eq_zero_iff_eq_neg'
  change ((PMF.uniformOfFintype (ZMod q)).map fun v => decide (x + v = 0)) true ≤ _
  rw [hdec, Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ZMod.card]

private theorem bbsRedFiberEnv_post_win (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (b : Bool) (jStar : ℕ)
    {fVal : ZMod (P.G₀.order d)} (hf : fVal ≠ 0)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d)) (bs wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d))
    {mStar : Fin r → ZMod (P.G₀.order d)} {aStar : P.G₀.Carrier d}
    {eStar sStar : ZMod (P.G₀.order d)}
    (hfRoots : ((bbsRedFiberEnv P r n d x b jStar hf bg b₀ w₀ w₁ bs wi es).pre.fRoots.map
        fun (t : ℕ) => x + (t : ZMod (P.G₀.order d))).prod = fVal)
    (hver : Verify (bbsRedKeyParams P d w₀ w₁ wi) (x • P.G₁.generator d) mStar
      ⟨aStar, eStar, sStar⟩)
    (hok :
      let q := P.G₀.order d
      let env := bbsRedFiberEnv P r n d x b jStar hf bg b₀ w₀ w₁ bs wi es
      x + eStar = 0 ∨
        ((bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs i) * (-eStar) +
          (fVal⁻¹ * (w₀ + sStar * w₁ + ∑ i : Fin r, mStar i * wi i) -
            (bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs i) * x)) *
          (env.pre.fRoots.map fun (t : ℕ) => (t : ZMod q) - eStar).prod ≠ 0) :
    let env := bbsRedFiberEnv P r n d x b jStar hf bg b₀ w₀ w₁ bs wi es
    bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env
      (encodeMsgVector mStar, encSigPayloadWord ⟨P.G₀.encode d aStar, eStar.val, sStar.val⟩)) =
      true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro env
  let q := P.G₀.order d
  let φ (z : ZMod q) := (bbsRedMaskBijection fVal z x hf).symm
  obtain ⟨_, hparams, _⟩ :=
    bbsRedEnv_params_of_fRoots P r n d x b jStar bg b₀ w₀ w₁ bs wi es hf hfRoots
  obtain ⟨hbg, hgg, hb₀, hg₀, hbsL, hgsL, _⟩ :=
    bbsRedEnvOfVecs_fields P r n d x b jStar bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
  have hB' : (env.masks.bg : ZMod q) + sStar * (env.masks.b₀ : ZMod q) +
      ∑ i : Fin r, mStar i * (env.vecs.bs.getD i.val 0 : ZMod q) =
      bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs i := by
    rw [show env.masks.bg = bg.val from hbg, show env.masks.b₀ = b₀.val from hb₀,
      show env.vecs.bs = _ from hbsL]
    simp [List.getD_eq_getElem?_getD]
  have hC' : (env.masks.gg : ZMod q) + sStar * (env.masks.g₀Exp : ZMod q) +
      ∑ i : Fin r, mStar i * (env.vecs.gs.getD i.val 0 : ZMod q) =
      fVal⁻¹ * (w₀ + sStar * w₁ + ∑ i : Fin r, mStar i * wi i) -
        (bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs i) * x := by
    rw [show env.masks.gg = (φ bg w₀).val from hgg, show env.masks.g₀Exp = (φ b₀ w₁).val from hg₀,
      show env.vecs.gs = _ from hgsL]
    simp only [ZMod.natCast_zmod_val, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt,
      ↓reduceDIte, Option.getD_some]
    exact bbsRed_mask_lin fVal x hf bg b₀ w₀ w₁ sStar bs wi mStar
  exact bbsRedPost_qsdhWin_of_verify P r n d (qMax := qMax) x b jStar _
    (mStar := mStar) (aStar := aStar) (eStar := eStar) (sStar := sStar)
    (by change Verify (bbsRedParamsOf P.toPairingGroupFamily d r x
          ((env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod q)).prod) env.masks.bg env.masks.gg
          env.masks.b₀ env.masks.g₀Exp (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
          (fun i => (env.vecs.gs.getD i.val 0 : ZMod q))) _ _ _
        rw [hfRoots, hparams]; exact hver)
    (by
      change x + eStar = 0 ∨ (((env.masks.bg : ZMod q) + sStar * (env.masks.b₀ : ZMod q) +
          ∑ i : Fin r, mStar i * (env.vecs.bs.getD i.val 0 : ZMod q)) * (-eStar) +
        ((env.masks.gg : ZMod q) + sStar * (env.masks.g₀Exp : ZMod q) +
          ∑ i : Fin r, mStar i * (env.vecs.gs.getD i.val 0 : ZMod q))) *
        (env.pre.fRoots.map fun (t : ℕ) => (t : ZMod q) - eStar).prod ≠ 0
      rw [hB', hC']; exact hok)

private theorem bbsRedEnv_false_badBg_notMem {q qMax : ℕ} [Fact q.Prime]
    {sigWord : List Bool} {aWord : List Bool} {eStar : ZMod q} {sNat : ℕ}
    (hsigDec : sigPayloadDecoder.decode sigWord = some ⟨aWord, eStar.val, sNat⟩)
    {es : Fin qMax → ZMod q} {queried : List (ZMod q × List Bool)}
    (hinvQ : (queried.map Prod.fst).reverse =
      (List.ofFn fun i : Fin qMax => es i).take queried.length)
    (hnotMem : eStar ∉ queried.map Prod.fst)
    (hused : ¬((sigPayloadDecoder.decode sigWord).elim false fun ⟨_, eNat, _⟩ =>
      decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) = true) :
    ((List.ofFn fun i : Fin qMax => (es i).val).map fun (t : ℕ) => (t : ZMod q) - eStar).prod ≠
      0 := by
  intro hp0
  rw [List.prod_eq_zero_iff] at hp0
  simp only [List.mem_map, List.mem_ofFn] at hp0
  rcases hp0 with ⟨t, ⟨k₀, rfl⟩, htEq⟩
  have hesK : es k₀ = eStar := sub_eq_zero.mp (by simpa [ZMod.natCast_zmod_val] using htEq)
  have hleK : queried.length ≤ k₀.val := by
    by_contra hltK
    exact hnotMem ((bbsTapeWord_queriedEs_iff es queried hinvQ eStar).mpr ⟨k₀, by omega, hesK⟩)
  apply hused
  rw [hsigDec]
  simp only [Option.elim_some, ZMod.natCast_zmod_val, decide_eq_true_eq]
  exact ⟨k₀, hleK, hesK.symm⟩

private theorem bbsRedEnv_false_badBg_exists (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (jStar : ℕ)
    (b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ j : Fin qMax, x + es j ≠ 0)
    {msgWord sigWord : List Bool} {queried : List (ZMod (P.G₀.order d) × List Bool)}
    (hinvQ : (queried.map Prod.fst).reverse =
      (List.ofFn fun i : Fin qMax => es i).take queried.length)
    (htype1 : (let q := P.G₀.order d
      let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
      isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
        bbsVectorVerify P d r pkWord msgWord sigWord &&
        (bbsIsType1E q x sigWord (queried.map Prod.fst) == true)) = true)
    (hused : ¬((sigPayloadDecoder.decode sigWord).elim false fun ⟨_, eNat, _⟩ =>
      decide (∃ k₀ : Fin qMax,
        queried.length ≤ k₀.val ∧ (eNat : ZMod (P.G₀.order d)) = es k₀)) = true) :
    let q := P.G₀.order d
    let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
    ∃ bg₀ : ZMod q, ∀ bg : ZMod q, bg ≠ bg₀ →
      let env := bbsRedFiberEnv P r n d x false jStar hf bg b₀ w₀ w₁ bs wi es
      bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (msgWord, sigWord)) = true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf
  simp only [Bool.and_eq_true, beq_iff_eq] at htype1
  rcases htype1 with ⟨⟨⟨_, _⟩, hver⟩, hT1⟩
  obtain ⟨mStar, aStar, eStar, sStar, rfl, rfl, hverP⟩ :=
    bbsVectorVerify_unpack P d r (w₀ • P.G₀.generator d) (w₁ • P.G₀.generator d)
      (fun i => wi i • P.G₀.generator d) (x • P.G₁.generator d) msgWord sigWord hver
  have hsigDec : sigPayloadDecoder.decode
      (encSigPayloadWord ⟨P.G₀.encode d aStar, eStar.val, sStar.val⟩) =
      some ⟨P.G₀.encode d aStar, eStar.val, sStar.val⟩ := sigPayloadDecoder.decode_enc _
  let c₀ := fVal⁻¹ * (w₀ + sStar * w₁ + ∑ i : Fin r, mStar i * wi i) -
    (sStar * b₀ + ∑ i : Fin r, mStar i * bs i) * (x + eStar)
  refine ⟨if x + eStar = 0 then 0 else (x + eStar)⁻¹ * c₀, fun bg hbgNe => ?_⟩
  have hfRoots := (bbsRedEnv_false_params P r n d x jStar bg b₀ w₀ w₁ bs wi es hGood).1
  refine bbsRedFiberEnv_post_win P r n d x false jStar hf bg b₀ w₀ w₁ bs wi es hfRoots hverP ?_
  by_cases hxe : x + eStar = 0
  · exact Or.inl hxe
  · right
    have hnotMem : eStar ∉ queried.map Prod.fst := by
      dsimp only [bbsIsType1E] at hT1; rw [hsigDec] at hT1
      simp only [ZMod.natCast_zmod_val, decide_eq_true_eq] at hT1
      exact hT1.resolve_left hxe
    have hprodNZ : ((bbsRedFiberEnv P r n d x false jStar hf bg b₀ w₀ w₁ bs wi es).pre.fRoots.map
        fun (t : ℕ) => (t : ZMod q) - eStar).prod ≠ 0 := by
      have hesL := (bbsRedEnvOfVecs_fields P r n d x false jStar bg
        ((bbsRedMaskBijection fVal bg x hf).symm w₀) b₀
        ((bbsRedMaskBijection fVal b₀ x hf).symm w₁) bs
        (fun i => (bbsRedMaskBijection fVal (bs i) x hf).symm (wi i)) es).2.2.2.2.2.2
      rw [show (bbsRedFiberEnv P r n d x false jStar hf bg b₀ w₀ w₁ bs wi es).pre.fRoots =
        (bbsRedFiberEnv P r n d x false jStar hf bg b₀ w₀ w₁ bs wi es).vecs.es from rfl,
        show (bbsRedFiberEnv P r n d x false jStar hf bg b₀ w₀ w₁ bs wi es).vecs.es = _ from hesL]
      exact bbsRedEnv_false_badBg_notMem hsigDec hinvQ hnotMem hused
    refine mul_ne_zero (fun hlin => hbgNe ?_) hprodNZ
    rw [ite_eq_right hxe]
    have hmul : bg * (x + eStar) = c₀ := by dsimp only [c₀]; linear_combination -hlin
    calc bg = bg * (x + eStar) * (x + eStar)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hxe, mul_one]
      _ = (x + eStar)⁻¹ * c₀ := by rw [hmul, mul_comm]

private def bbsRedFalseFiberEquiv (q r : ℕ) [Fact q.Prime] (fVal x : ZMod q) (hf : fVal ≠ 0) :
    BBSMask6 q r ≃ BBSMask6 q r where
  toFun p :=
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    (p.1, φ p.1 p.2.1, p.2.2.1, φ p.2.2.1 p.2.2.2.1, p.2.2.2.2.1,
      fun i => φ (p.2.2.2.2.1 i) (p.2.2.2.2.2 i))
  invFun p :=
    let ψ (b : ZMod q) := bbsRedMaskBijection fVal b x hf
    (p.1, ψ p.1 p.2.1, p.2.2.1, ψ p.2.2.1 p.2.2.2.1, p.2.2.2.2.1,
      fun i => ψ (p.2.2.2.2.1 i) (p.2.2.2.2.2 i))
  left_inv p := by
    rcases p with ⟨bg, w₀, b₀, w₁, bs, wi⟩
    refine Prod.ext rfl (Prod.ext (Equiv.apply_symm_apply _ _)
      (Prod.ext rfl (Prod.ext (Equiv.apply_symm_apply _ _)
        (Prod.ext rfl (funext fun i => Equiv.apply_symm_apply _ _)))))
  right_inv p := by
    rcases p with ⟨bg, gg, b₀, g₀, bs, gs⟩
    refine Prod.ext rfl (Prod.ext (Equiv.symm_apply_apply _ _)
      (Prod.ext rfl (Prod.ext (Equiv.symm_apply_apply _ _)
        (Prod.ext rfl (funext fun i => Equiv.symm_apply_apply _ _)))))

private theorem bbsRed_false_type1_pt_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n
        (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w₀ w₁ x wi))).IsQueryBounded qMax)
    (jStar : ℕ) (x b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ j : Fin qMax, x + es j ≠ 0)
    (msgWord sigWord : List Bool) (queried : List (ZMod (P.G₀.order d) × List Bool))
    (hsupp : (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r (bbsRedKeyParams P d w₀ w₁ wi)
        x es) (adversary n (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w₀ w₁ x wi))) [])
        ((msgWord, sigWord), queried) ≠ 0) :
    let q := P.G₀.order d
    let params := bbsRedKeyParams P d w₀ w₁ wi
    let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
    let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
    let p := ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es)
      (adversary n (encProd P.G₀.encDesc encBits (d, pkWord))) []
    (if (isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
        bbsVectorVerify P d r pkWord msgWord sigWord &&
        (bbsIsType1E q x sigWord (queried.map Prod.fst) == true)) = true then
        p ((msgWord, sigWord), queried) else 0) ≤
      (∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
        if bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
            (bbsRedFiberEnv P r n d x false jStar hf bg b₀ w₀ w₁ bs wi es)
            (msgWord, sigWord)) = true then
          p ((msgWord, sigWord), queried) else 0) +
      (if (sigPayloadDecoder.decode sigWord).elim false (fun ⟨_, eNat, _⟩ =>
          decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) = true then
          p ((msgWord, sigWord), queried) else 0) +
      (q : ℝ≥0∞)⁻¹ * p ((msgWord, sigWord), queried) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q params pkWord fVal hf p
  by_cases hT1 : (isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
      bbsVectorVerify P d r pkWord msgWord sigWord &&
      (bbsIsType1E q x sigWord (queried.map Prod.fst) == true)) = true
  · by_cases hused : ((sigPayloadDecoder.decode sigWord).elim false fun ⟨_, eNat, _⟩ =>
        decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) = true
    · simp only [hT1, hused, ↓reduceIte]
      exact le_add_self.trans le_self_add
    · have hinv := runWith_bbsTapeWord_tapeInv P n d r params x es
        (hQ w₀ w₁ x wi) [] (by simp) rfl
        ((PMF.mem_support_iff p ((msgWord, sigWord), queried)).mpr hsupp)
      obtain ⟨bg₀, hbg₀⟩ := bbsRedEnv_false_badBg_exists P r n d x jStar b₀ w₀ w₁ bs wi es
        hGood hinv.2 hT1 hused
      rw [ite_eq_left hT1, ite_eq_right hused, add_zero]
      exact zmod_avg_le_of_one_bad (p ((msgWord, sigWord), queried)) _ bg₀ hbg₀
  · rw [ite_eq_right hT1]; exact zero_le

private theorem bbsRed_false_type1_fiber_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n
        (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w₀ w₁ x wi))).IsQueryBounded qMax)
    (jStar : ℕ) (x b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ j : Fin qMax, x + es j ≠ 0) :
    let q := P.G₀.order d
    let params := bbsRedKeyParams P d w₀ w₁ wi
    let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
    let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
    let p := ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es)
      (adversary n (encProd P.G₀.encDesc encBits (d, pkWord))) []
    (p.map fun ((msgWord, sigWord), queried) =>
        isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
          bbsVectorVerify P d r pkWord msgWord sigWord &&
          (bbsIsType1E q x sigWord (queried.map Prod.fst) == true)) true ≤
      (∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
        (p.map fun ((msgWord, sigWord), _) =>
          bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
            (bbsRedFiberEnv P r n d x false jStar hf bg b₀ w₀ w₁ bs wi es)
            (msgWord, sigWord))) true) +
      (p.map fun ((_, sigWord), queried) =>
        (sigPayloadDecoder.decode sigWord).elim false fun ⟨_, eNat, _⟩ =>
          decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) true +
      (q : ℝ≥0∞)⁻¹ := by
  intro q params pkWord fVal hf p
  simp only [Probability.PMF.map_apply_true, mul_ite, mul_one, mul_zero]
  have hptSum : ∀ a : (List Bool × List Bool) × List (ZMod q × List Bool),
      (if (isMsgVector q r a.1.1 && !((a.2.map Prod.snd).contains a.1.1) &&
          bbsVectorVerify P d r pkWord a.1.1 a.1.2 &&
          (bbsIsType1E q x a.1.2 (a.2.map Prod.fst) == true)) = true then p a else 0) ≤
      (∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
          if bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
              (bbsRedFiberEnv P r n d x false jStar hf bg b₀ w₀ w₁ bs wi es) a.1) = true then
            p a else 0) +
        (if (sigPayloadDecoder.decode a.1.2).elim false (fun ⟨_, eNat, _⟩ =>
            decide (∃ k₀ : Fin qMax, a.2.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) = true then
          p a else 0) +
        (q : ℝ≥0∞)⁻¹ * p a := by
    rintro ⟨⟨mW, sW⟩, st⟩
    by_cases hp0 : p ((mW, sW), st) = 0
    · simp [hp0]
    · exact bbsRed_false_type1_pt_le P d r n qMax adversary hQ jStar x b₀ w₀ w₁ bs wi es
        hGood mW sW st hp0
  refine (tsum_le_tsum hptSum).trans_eq ?_
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have hswap := ennreal_tsum_mul_sum1
    (fun _ : (List Bool × List Bool) × List (ZMod q × List Bool) => (1 : ℝ≥0∞))
    (fun _ : ZMod q => (q : ℝ≥0∞)⁻¹)
    (fun a bg => if bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
        (bbsRedFiberEnv P r n d x false jStar hf bg b₀ w₀ w₁ bs wi es) a.1) = true then p a else 0)
  simp only [one_mul] at hswap
  rw [hswap]

private theorem bbsRed_false_branch_fiber_eq (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n
        (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w₀ w₁ x wi))).IsQueryBounded qMax)
    (x : ZMod (P.G₀.order d)) (jStar : Fin (dyadicSize qMax))
    (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ j : Fin qMax, x + es j ≠ 0) :
    let q := P.G₀.order d
    let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
    let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
    ((PMF.uniformOfFintype (BBSMask6 q r)).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
      bbsRedRunGame P d r adversary x
        (bbsRedEnvOfVecs P r n d qMax x false jStar.val bg gg b₀ g₀Exp bs gs es)) =
    (PMF.uniformOfFintype (BBSMask6 q r)).bind fun (bg, w₀, b₀, w₁, bs, wi) =>
      let params := bbsRedKeyParams P d w₀ w₁ wi
      let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
      let env := bbsRedFiberEnv P r n d x false jStar.val hf bg b₀ w₀ w₁ bs wi es
      (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es)
          (adversary n (encProd P.G₀.encDesc encBits (d, pkWord))) []).map fun ((mW, sW), _) =>
        bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW)) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf
  relabel_uniform ← (bbsRedFalseFiberEquiv q r fVal x hf) with p
  rcases p with ⟨bg, w₀, b₀, w₁, bs, wi⟩
  obtain ⟨_, _, hpk⟩ := bbsRedEnv_false_params P r n d x jStar.val bg b₀ w₀ w₁ bs wi es hGood
  have hrw := bbsRedEnv_runWith_of_step P r n d x
    (bbsRedFiberEnv P r n d x false jStar.val hf bg b₀ w₀ w₁ bs wi es)
    (bbsRedKeyParams P d w₀ w₁ wi) es 0
    (fun req st _ hlt => bbsRedEnv_step_nonSpecial P r n d x false jStar.val hf bg b₀ w₀ w₁ bs wi
      es req st hlt (hGood ⟨st.length, hlt⟩) (by simp)
      (by simpa using bbsRedEnv_false_roots x es hGood st.length hlt))
    (hQ w₀ w₁ x wi) [] (Nat.zero_le _) (by simp)
  dsimp only [bbsRedRunGame, bbsRedFalseFiberEquiv, Equiv.coe_fn_mk]
  change ((ProbOracleComp.runWith
      (fun req st => ProbComp.eval (bbsRedHandler P r
        (bbsRedFiberEnv P r n d x false jStar.val hf bg b₀ w₀ w₁ bs wi es) req st))
      (adversary n (encProd P.G₀.encDesc encBits
        (d, (bbsRedFiberEnv P r n d x false jStar.val hf bg b₀ w₀ w₁ bs wi es).pre.pkWord))) []).map
      Prod.fst).map _ = _
  simp only [bbsStateProj, List.map_nil] at hrw
  rw [hpk, PMF.map_comp, ← hrw, PMF.map_comp]
  rfl

private theorem bbsRed_false_branch_good_ge (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n
        (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w₀ w₁ x wi))).IsQueryBounded qMax) :
    let q := P.G₀.order d
    (((PMF.uniformOfFintype (ZMod q)).bind fun x =>
      (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
        (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
          if hGood : ∀ j : Fin qMax, x + es j ≠ 0 then
            let fVal : ZMod q := Finset.univ.prod fun j : Fin qMax => x + es j
            let hf : fVal ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
            (PMF.uniformOfFintype (BBSMask6 q r)).bind fun (bg, w₀, b₀, w₁, bs, wi) =>
              let params := bbsRedKeyParams P d w₀ w₁ wi
              let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
              let env := bbsRedFiberEnv P r n d x false jStar.val hf bg b₀ w₀ w₁ bs wi es
              (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es)
                  (adversary n
                    (encProd P.G₀.encDesc encBits (d, pkWord))) []).map fun ((mW, sW), _) =>
                bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))
          else PMF.pure false) true) ≤
      (bbsQsdhIdealVecBranch P r n d qMax adversary false) true := by
  intro q
  rw [bbsQsdhIdealVecBranch_eq_es_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun x _ =>
    Probability.PMF.bind_apply_mono_on_support _ true fun jStar _ =>
      Probability.PMF.bind_apply_mono_on_support _ true fun es _ => ?_
  by_cases hGood : ∀ j : Fin qMax, x + es j ≠ 0
  · rw [dite_eq_left_of_eq_true (eq_true hGood),
      bbsRed_false_branch_fiber_eq P d r n qMax adversary hQ x jStar es hGood]
  · rw [dite_eq_right_of_eq_false (eq_false hGood)]
    simp

private def bbsRedSplit6Equiv (q r : ℕ) :
    (BBSKeyTuple q r × BBSMaskB q r × ZMod q) ≃ BBSMask6 q r where
  toFun p := (p.2.2, p.1.1, p.2.1.1, p.1.2.1, p.2.1.2, p.1.2.2)
  invFun p := ((p.2.1, p.2.2.2.1, p.2.2.2.2.2), (p.2.2.1, p.2.2.2.2.1), p.1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem bbsKeyTupleEquiv_apply {q r : ℕ} (w₀ w₁ x : ZMod q) (wi : Fin r → ZMod q) :
    bbsKeyTupleEquiv q r (w₀, w₁, x, wi) 0 = w₀ ∧
      bbsKeyTupleEquiv q r (w₀, w₁, x, wi) 1 = w₁ ∧
      bbsKeyTupleEquiv q r (w₀, w₁, x, wi) 2 = x ∧
      (∀ (i : Fin r) (hi : i.val + 3 < r + 3),
        bbsKeyTupleEquiv q r (w₀, w₁, x, wi) ⟨i.val + 3, hi⟩ = wi i) := by
  refine ⟨by simp [bbsKeyTupleEquiv], by simp [bbsKeyTupleEquiv], ?_, fun i hi => ?_⟩
  · have h2 : (2 : Fin (r + 3)) = ((0 : Fin (r + 1)).succ).succ := Fin.ext rfl
    rw [h2]
    simp only [bbsKeyTupleEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map_apply, Fin.consEquiv_apply, Fin.cons_succ, Fin.cons_zero]
  · have hfin : (⟨i.val + 3, hi⟩ : Fin (r + 3)) = i.succ.succ.succ := Fin.ext rfl
    rw [hfin]; simp [bbsKeyTupleEquiv]

private theorem bbsRed_evalType_pmf_eq (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n
        (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w₀ w₁ x wi))).IsQueryBounded qMax)
    (isType1 : Bool) :
    let q := P.G₀.order d
    bbsUniformWordGameType P d r adversary n isType1 =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
          (PMF.uniformOfFintype (BBSKeyTuple q r)).bind fun (w₀, w₁, wi) =>
            let params := bbsRedKeyParams P d w₀ w₁ wi
            let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
            (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es)
                (adversary n
                  (encProd P.G₀.encDesc encBits
                    (d, pkWord))) []).map fun ((msgWord, sigWord), queried) =>
              isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
                bbsVectorVerify P d r pkWord msgWord sigWord &&
                (bbsIsType1E q x sigWord (queried.map Prod.fst) == isType1) := by
  intro q
  let eKey : (ZMod q × BBSKeyTuple q r) ≃ (Fin (r + 3) → ZMod q) :=
    Equiv.trans (Equiv.mk (fun p => (p.2.1, p.2.2.1, p.1, p.2.2.2))
      (fun p => (p.2.2.1, p.1, p.2.1, p.2.2.2)) (fun _ => rfl) (fun _ => rfl))
      (bbsKeyTupleEquiv q r)
  have h1 : bbsUniformWordGameType P d r adversary n isType1 =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (BBSKeyTuple q r)).bind fun (w₀, w₁, wi) =>
          let params := bbsRedKeyParams P d w₀ w₁ wi
          let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
          (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
            (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es)
                (adversary n
                  (encProd P.G₀.encDesc encBits
                    (d, pkWord))) []).map fun ((msgWord, sigWord), queried) =>
              isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
                bbsVectorVerify P d r pkWord msgWord sigWord &&
                (bbsIsType1E q x sigWord (queried.map Prod.fst) == isType1) := by
    dsimp only [bbsUniformWordGameType]
    relabel_uniform ← eKey with p
    rcases p with ⟨x, w₀, w₁, wi⟩
    have hk := bbsKeyTupleEquiv_apply w₀ w₁ x wi
    have hpar : bbsKeyParamsOfVec P.toPairingGroupFamily d r
        (bbsKeyTupleEquiv q r (w₀, w₁, x, wi)) = bbsRedKeyParams P d w₀ w₁ wi := by
      simp [bbsKeyParamsOfVec, bbsRedKeyParams, hk.1, hk.2.1, hk.2.2.2]
    have hpk : bbsKeyPKOfVec P.toPairingGroupFamily d r
        (bbsKeyTupleEquiv q r (w₀, w₁, x, wi)) = bbsRedKeyPK P d w₀ w₁ x wi := by
      simp [bbsKeyPKOfVec, bbsKeyTripleOfVec, bbsRedKeyPK, hpar, hk.2.2.1]
    simp only [eKey, Equiv.trans_apply, Equiv.coe_fn_mk, hk.2.2.1, hpar, hpk]
    rw [← runWith_bbsTapeWord_eq_uniform P n d r _ x _ (hQ w₀ w₁ x wi), PMF.map_bind]
  rw [h1]
  pmf_swap

private theorem bbsRed_false_evalType_eq (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n
        (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w₀ w₁ x wi))).IsQueryBounded qMax) :
    let q := P.G₀.order d
    (bbsUniformWordGameType P d r adversary n true) true =
      ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun _jStar =>
          (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
            (PMF.uniformOfFintype (BBSKeyTuple q r)).bind fun (w₀, w₁, wi) =>
              (PMF.uniformOfFintype (BBSMaskB q r)).bind fun (_b₀, _bs) =>
                let params := bbsRedKeyParams P d w₀ w₁ wi
                let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
                (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es)
                    (adversary n
                      (encProd P.G₀.encDesc encBits
                        (d, pkWord))) []).map fun ((msgWord, sigWord), queried) =>
                  isMsgVector q r msgWord && !((queried.map Prod.snd).contains msgWord) &&
                    bbsVectorVerify P d r pkWord msgWord sigWord &&
                    (bbsIsType1E q x sigWord (queried.map Prod.fst) == true)) true := by
  intro q
  rw [bbsRed_evalType_pmf_eq P d r n qMax adversary hQ true]
  symm
  refine congrArg (fun g => g true) (congrArg (PMF.bind _) (funext fun x => ?_))
  rw [PMF.bind_const]
  refine congrArg (PMF.bind _) (funext fun es => congrArg (PMF.bind _) (funext fun _ => ?_))
  exact PMF.bind_const _ _

private theorem bbsRed_false_unused_avg_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger) :
    let q := P.G₀.order d
    ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
      (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun _jStar =>
        (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
          (PMF.uniformOfFintype (BBSKeyTuple q r)).bind fun (w₀, w₁, wi) =>
            (PMF.uniformOfFintype (BBSMaskB q r)).bind fun (_b₀, _bs) =>
              let params := bbsRedKeyParams P d w₀ w₁ wi
              let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
              (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es)
                  (adversary n
                    (encProd P.G₀.encDesc encBits
                      (d, pkWord))) []).map fun ((_, sigWord), queried) =>
                (sigPayloadDecoder.decode sigWord).elim false fun ⟨_, eNat, _⟩ =>
                  decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀))
      true ≤ (qMax : ℝ≥0∞) * (P.G₀.order d : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  have hdrop : ∀ x,
      ((PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun _jStar =>
        (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
          (PMF.uniformOfFintype (BBSKeyTuple q r)).bind fun (w₀, w₁, wi) =>
            (PMF.uniformOfFintype (BBSMaskB q r)).bind fun (_b₀, _bs) =>
              let params := bbsRedKeyParams P d w₀ w₁ wi
              let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
              (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es)
                  (adversary n
                    (encProd P.G₀.encDesc encBits
                      (d, pkWord))) []).map fun ((_, sigWord), queried) =>
                (sigPayloadDecoder.decode sigWord).elim false fun ⟨_, eNat, _⟩ =>
                  decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) =
      (PMF.uniformOfFintype (BBSKeyTuple q r)).bind fun (w₀, w₁, wi) =>
        (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
          let params := bbsRedKeyParams P d w₀ w₁ wi
          let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
          (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es)
              (adversary n
                (encProd P.G₀.encDesc encBits (d, pkWord))) []).map fun ((_, sigWord), queried) =>
            (sigPayloadDecoder.decode sigWord).elim false fun ⟨_, eNat, _⟩ =>
              decide (∃ k₀ : Fin qMax, queried.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀) := by
    intro x
    simp_rw [PMF.bind_const]
    exact PMF.bind_comm _ _ _
  simp_rw [hdrop, PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  exact uniform_sum_mul_le _ _ fun x => uniform_sum_mul_le _ _ fun (w₀, w₁, wi) => by
    simpa only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype] using
      succProbability_type1_unused_le P n d r qMax _ x (adversary n _)

private theorem bbsRed_badGood_avg_es_le {q : ℕ} [Fact q.Prime] (qMax : ℕ) (x : ZMod q) :
    (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      if ∀ j : Fin qMax, x + es j ≠ 0 then (0 : ℝ≥0∞) else 1) ≤
      (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
  refine le_trans ?_ (bbsRed_uniform_badGood_le qMax x)
  rw [Probability.PMF.map_apply_true, tsum_fintype]
  refine Finset.sum_le_sum fun es _ => ?_
  simp only [PMF.uniformOfFintype_apply]
  by_cases h : ∀ j : Fin qMax, x + es j ≠ 0
  · simp [h]
  · have h' : ∃ j : Fin qMax, x + es j = 0 := by_contra fun hn => h fun j hj => hn ⟨j, hj⟩
    simp [h, h']

private theorem bbsRed_false_avg_inner_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n
        (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w₀ w₁ x wi))).IsQueryBounded qMax)
    (x : ZMod (P.G₀.order d)) (jStar : Fin (dyadicSize qMax))
    (es : Fin qMax → ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    (∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ *
      ∑ _b : BBSMaskB q r, (↑(Fintype.card (BBSMaskB q r)) : ℝ≥0∞)⁻¹ *
        ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r
            (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
            (adversary n
              (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map
          fun ((mW, sW), st) =>
            isMsgVector q r mW && !((st.map Prod.snd).contains mW) &&
              bbsVectorVerify P d r (bbsRedKeyPK P d w.1 w.2.1 x w.2.2) mW sW &&
              (bbsIsType1E q x sW (st.map Prod.fst) == true)) true) ≤
      (∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ *
        ∑ b : BBSMaskB q r, (↑(Fintype.card (BBSMaskB q r)) : ℝ≥0∞)⁻¹ *
          if hGood : ∀ j : Fin qMax, x + es j ≠ 0 then
            let hf : (Finset.univ.prod fun j : Fin qMax => x + es j) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
            ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
              ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r
                  (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
                  (adversary n
                    (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map
                fun ((mW, sW), _) =>
                  bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
                    (bbsRedFiberEnv P r n d x false jStar.val hf bg b.1 w.1 w.2.1 b.2 w.2.2 es)
                    (mW, sW))) true
          else 0) +
      (∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ *
        ∑ _b : BBSMaskB q r, (↑(Fintype.card (BBSMaskB q r)) : ℝ≥0∞)⁻¹ *
          ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r
              (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
              (adversary n
                (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map
            fun ((_, sW), st) =>
              (sigPayloadDecoder.decode sW).elim false fun ⟨_, eNat, _⟩ =>
                decide (∃ k₀ : Fin qMax, st.length ≤ k₀.val ∧ (eNat : ZMod q) = es k₀)) true) +
      (q : ℝ≥0∞)⁻¹ + (if ∀ j : Fin qMax, x + es j ≠ 0 then 0 else (1 : ℝ≥0∞)) := by
  intro q
  by_cases hGood : ∀ j : Fin qMax, x + es j ≠ 0
  · refine (Finset.sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left
          (bbsRed_false_type1_fiber_le P d r n qMax adversary hQ jStar.val x b.1 w.1 w.2.1
            b.2 w.2.2 es hGood) zero_le) zero_le).trans_eq ?_
    simp only [mul_add, Finset.sum_add_distrib, uniform_sum_mul_const,
      dite_eq_left_of_eq_true (eq_true hGood), ite_eq_left hGood, add_zero]
    rfl
  · rw [ite_eq_right hGood]
    exact (uniform_sum_mul_le _ _ fun _ => uniform_sum_mul_le _ _ fun _ =>
      PMF.coe_le_one _ true).trans le_add_self

private theorem bbsRed_false_branch_good_sum_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n
        (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w₀ w₁ x wi))).IsQueryBounded qMax) :
    let q := P.G₀.order d
    (∑ x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
      ∑ jStar : Fin (dyadicSize qMax), (↑(Fintype.card (Fin (dyadicSize qMax))) : ℝ≥0∞)⁻¹ *
        ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ *
            ∑ b : BBSMaskB q r, (↑(Fintype.card (BBSMaskB q r)) : ℝ≥0∞)⁻¹ *
              if hGood : ∀ j : Fin qMax, x + es j ≠ 0 then
                let hf : (Finset.univ.prod fun j : Fin qMax => x + es j) ≠ 0 :=
                  Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
                ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
                  ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r
                      (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
                      (adversary n
                        (encProd P.G₀.encDesc encBits
                          (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map
                    fun ((mW, sW), _) =>
                      bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
                        (bbsRedFiberEnv P r n d x false jStar.val hf bg b.1 w.1 w.2.1 b.2 w.2.2 es)
                        (mW, sW))) true
              else 0) ≤
      (bbsQsdhIdealVecBranch P r n d qMax adversary false) true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  refine le_trans ?_ (bbsRed_false_branch_good_ge P d r n qMax adversary hQ)
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  gcongr with x _ jStar _ es _
  by_cases hGood : ∀ j : Fin qMax, x + es j ≠ 0
  · simp_rw [dite_eq_left_of_eq_true (eq_true hGood)]
    have hrel :
        (PMF.uniformOfFintype (BBSMask6 q r)).bind (fun (bg, w₀, b₀, w₁, bs, wi) =>
            let hf : (Finset.univ.prod fun j : Fin qMax => x + es j) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
            (ProbOracleComp.runWith
                (bbsTapeFunctionOracle P n d r (bbsRedKeyParams P d w₀ w₁ wi) x es)
                (adversary n (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w₀ w₁ x wi))) []).map
              fun ((mW, sW), _) =>
                bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
                  (bbsRedFiberEnv P r n d x false jStar.val hf bg b₀ w₀ w₁ bs wi es) (mW, sW))) =
        (PMF.uniformOfFintype (BBSKeyTuple q r)).bind fun w =>
          (PMF.uniformOfFintype (BBSMaskB q r)).bind fun b =>
            (PMF.uniformOfFintype (ZMod q)).bind fun bg =>
              let hf : (Finset.univ.prod fun j : Fin qMax => x + es j) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun j _ => hGood j
              (ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r
                  (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
                  (adversary n
                    (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map
                fun ((mW, sW), _) =>
                  bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
                    (bbsRedFiberEnv P r n d x false jStar.val hf bg b.1 w.1 w.2.1 b.2 w.2.2 es)
                    (mW, sW)) := by
      relabel_uniform ← (bbsRedSplit6Equiv q r) with p
    rw [hrel]
    simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, ZMod.card]
    exact le_rfl
  · simp [hGood]

private theorem bbsRed_false_avg_type1_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n
        (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w₀ w₁ x wi))).IsQueryBounded qMax) :
    let q := P.G₀.order d
    (bbsUniformWordGameType P d r adversary n true) true ≤
      (bbsQsdhIdealVecBranch P r n d qMax adversary false) true +
        ((2 * qMax + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  have hbrBound := bbsRed_false_branch_good_sum_le P d r n qMax adversary hQ
  have hunBound := bbsRed_false_unused_avg_le P d r n qMax adversary
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype,
    uniform_sum_mul_const] at hunBound
  have hbgBound :
      (∑ x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
        ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
          if ∀ j : Fin qMax, x + es j ≠ 0 then (0 : ℝ≥0∞) else 1) ≤
      (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ :=
    uniform_sum_mul_le _ _ fun x => bbsRed_badGood_avg_es_le qMax x
  have hev := bbsRed_false_evalType_eq P d r n qMax adversary hQ
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype] at hev
  have hcoeff : (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ + (q : ℝ≥0∞)⁻¹ + (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ =
      ((2 * qMax + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
  rw [hev]
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun jStar _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun es _ => mul_le_mul_of_nonneg_left
        (bbsRed_false_avg_inner_le P d r n qMax adversary hQ x jStar es) zero_le)
      zero_le) zero_le).trans ?_
  simp only [mul_add, Finset.sum_add_distrib, uniform_sum_mul_const]
  refine (add_le_add (add_le_add (add_le_add hbrBound hunBound) le_rfl) hbgBound).trans_eq ?_
  simp only [add_assoc] at hcoeff ⊢
  rw [hcoeff]

/-! ### Reduction-side Type-2 (`b = true`) bound and fixed-parameter security -/

private theorem list_prod_map_eraseIdx {q : ℕ} (f : ℕ → ZMod q) :
    ∀ (k : ℕ) (xs : List ℕ), k < xs.length →
      ((xs.eraseIdx k).map f).prod = ∏ j : Fin xs.length, if j.val = k then 1 else f xs[j.val]
  | _, [], h => by simp at h
  | 0, a :: xs, _ => by
    have hof : (List.ofFn fun j : Fin xs.length => f xs[j.val]) = xs.map f :=
      List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    have hp : (xs.map f).prod = ∏ j : Fin xs.length, f xs[j.val] := by
      rw [← hof, List.prod_ofFn]
    simp only [List.eraseIdx_zero, List.tail_cons, List.length_cons, Fin.prod_univ_succ,
      Fin.val_zero, ↓reduceIte, one_mul, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      List.getElem_cons_succ]
    exact hp
  | k + 1, a :: xs, h => by
    have ih := list_prod_map_eraseIdx f k xs (by simpa using h)
    rw [List.eraseIdx_cons_succ, List.map_cons, List.prod_cons, ih]
    simp only [List.length_cons, Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ, add_left_inj]
    rfl

private theorem list_prod_eraseIdx_ofFn_zmod {q Q : ℕ} [NeZero q] (j₀ : Fin Q) (f : ZMod q → ZMod q)
    (es : Fin Q → ZMod q) :
    (((List.ofFn fun i : Fin Q => (es i).val).eraseIdx j₀.val).map
        fun t : ℕ => f (t : ZMod q)).prod =
      ∏ k : Fin Q, if k = j₀ then 1 else f (es k) := by
  have hlt : j₀.val < (List.ofFn fun i : Fin Q => (es i).val).length := by simp [j₀.isLt]
  rw [list_prod_map_eraseIdx (fun t : ℕ => f (t : ZMod q)) j₀.val _ hlt]
  refine Fintype.prod_equiv (finCongr (by simp)) _ _ fun i => ?_
  simp only [finCongr_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.ext h1) h2
  · exact absurd (congrArg Fin.val h2) h1
  · rw [List.getElem_ofFn, ZMod.natCast_zmod_val]; rfl

private theorem bbsTapeWord_runWith_gt_update (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (r : ℕ)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (x : ZMod (P.G₀.order d)) {Q : ℕ} (es : Fin Q → ZMod (P.G₀.order d))
    (k₀ : Fin Q) (v : ZMod (P.G₀.order d)) {α : Type} (prog : FunctionOracleComp Unit α)
    (st : List (ZMod (P.G₀.order d) × List Bool)) (hlt : k₀.val < st.length) :
    ProbOracleComp.runWith
        (bbsTapeFunctionOracle P n d r params x (Function.update es k₀ v)) prog st =
      ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog st := by
  have h := ProbOracleComp.runWith_map_state_of_invariant
    (bbsTapeFunctionOracle P n d r params x (Function.update es k₀ v))
    (bbsTapeFunctionOracle P n d r params x es) id (fun s => k₀.val < s.length)
    (fun req s hs a s' hm => by
      dsimp only [bbsTapeFunctionOracle] at hm
      cases hdec : decodeMsgVector (P.G₀.order d) r req.2 with
      | none =>
        simp only [hdec, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
        exact hm.2 ▸ hs
      | some msg =>
        simp only [hdec, PMF.mem_support_map_iff] at hm
        rcases hm with ⟨sRaw, -, hEq⟩
        split_ifs at hEq <;> (rw [← (Prod.mk.inj hEq).2]; simp; omega))
    (fun req s hs => by
      rw [show (fun x : List Bool × List (ZMod (P.G₀.order d) × List Bool) => (x.1, id x.2)) = id
        from funext fun ⟨_, _⟩ => rfl, PMF.map_id]
      dsimp only [bbsTapeFunctionOracle]
      cases decodeMsgVector (P.G₀.order d) r req.2 with
      | none => rfl
      | some msg =>
        by_cases hlen : s.length < Q
        · have hne : (⟨s.length, hlen⟩ : Fin Q) ≠ k₀ := fun h => by
            rw [← h] at hs; exact Nat.lt_irrefl _ hs
          simp [hlen, Function.update_of_ne hne]
        · simp [hlen])
    prog st hlt
  rwa [show (fun x : α × List (ZMod (P.G₀.order d) × List Bool) => (x.1, id x.2)) = id
    from funext fun ⟨_, _⟩ => rfl, PMF.map_id] at h

private theorem bbsRedEnv_true_params (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (bg b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w₀ w₁ bs wi es
    let params := bbsRedKeyParams P d w₀ w₁ wi
    (env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod q)).prod = fVal ∧
    bbsRedParamsOf P.toPairingGroupFamily d r x fVal env.masks.bg env.masks.gg
        env.masks.b₀ env.masks.g₀Exp
        (fun i => (env.vecs.bs.getD i.val 0 : ZMod q))
        (fun i => (env.vecs.gs.getD i.val 0 : ZMod q)) = params ∧
    env.pre.pkWord = bbsRedKeyPK P d w₀ w₁ x wi := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf env params
  refine bbsRedEnv_params_of_fRoots P r n d x true j₀.val bg b₀ w₀ w₁ bs wi es hf ?_
  have hesL := (bbsRedEnvOfVecs_fields P r n d x true j₀.val bg
    ((bbsRedMaskBijection fVal bg x hf).symm w₀) b₀
    ((bbsRedMaskBijection fVal b₀ x hf).symm w₁) bs
    (fun i => (bbsRedMaskBijection fVal (bs i) x hf).symm (wi i)) es).2.2.2.2.2.2
  have hfR_eq : env.pre.fRoots = env.vecs.es.eraseIdx j₀.val := by
    dsimp only [env, bbsRedFiberEnv, bbsRedEnvOfVecs, bbsRedPrepareEnv]
    simp [j₀.isLt]
  change (env.pre.fRoots.map fun (t : ℕ) => x + (t : ZMod q)).prod = fVal
  rw [hfR_eq, show env.vecs.es = _ from hesL]
  exact list_prod_eraseIdx_ofFn_zmod j₀ (fun z => x + z) es

private theorem bbsRedEnv_true_roots {q qMax : ℕ} [Fact q.Prime] (x : ZMod q)
    (j₀ : Fin qMax) (es : Fin qMax → ZMod q)
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (j : ℕ) (hlen : j < qMax) (hneJ : j ≠ j₀.val) :
    let roots := omitTwoIdx j₀.val j (List.ofFn fun i : Fin qMax => (es i).val)
    roots.length ≤ qMax ∧
      (roots.map fun (t : ℕ) => x + (t : ZMod q)).prod =
        (x + es ⟨j, hlen⟩)⁻¹ * (∏ k : Fin qMax, if k = j₀ then 1 else x + es k) := by
  intro roots
  refine ⟨by dsimp only [roots, omitTwoIdx]; split_ifs <;>
    exact (List.length_eraseIdx_le _ _).trans ((List.length_eraseIdx_le _ _).trans (by simp)), ?_⟩
  have hprod := omitTwoIdx_prod_roots x (jStar := j₀.val) (j := j)
    (xs := List.ofFn fun i : Fin qMax => (es i).val) (by simp [j₀.isLt]) (by simp [hlen]) hneJ
  have hget : (List.ofFn fun i : Fin qMax => (es i).val).getD j 0 = (es ⟨j, hlen⟩).val := by
    simp [List.getD_eq_getElem?_getD, hlen]
  have heNZ : x + es ⟨j, hlen⟩ ≠ 0 := hGood ⟨j, hlen⟩ (fun h => hneJ (congrArg Fin.val h))
  rw [hget, ZMod.natCast_zmod_val, list_prod_eraseIdx_ofFn_zmod j₀ (fun z => x + z) es] at hprod
  exact (eq_inv_mul_iff_mul_eq₀ heNZ).mpr hprod

private theorem bbsRed_true_step_e_eq (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ) (e₀ : ZMod (P.G₀.order d))
    (hxe₀ : x + e₀ ≠ 0)
    (hW : w₀ + (sRaw : ZMod (P.G₀.order d)) * w₁ + ∑ i : Fin r, m i * wi i ≠ 0) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let W := w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i
    let B₀ := fVal⁻¹ * W * (x + e₀)⁻¹
    let bg := B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)
    let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w₀ w₁ bs wi es
    let mNats := List.ofFn fun i : Fin r => (m i).val
    let BNat := (env.masks.bg + (sRaw % q) * env.masks.b₀ +
      addScaledNat q r 0 mNats env.vecs.bs) % q
    let CNat := (env.masks.gg + (sRaw % q) * env.masks.g₀Exp +
      addScaledNat q r 0 mNats env.vecs.gs) % q
    BNat = B₀.val ∧ B₀.val ≠ 0 ∧ (CNat * BinaryGcd.modInv B₀.val q) % q = e₀.val := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hq : 0 < P.G₀.order d := hprime.elim.pos
  have : NeZero (P.G₀.order d) := ⟨hq.ne'⟩
  intro q fVal hf W B₀ bg env mNats BNat CNat
  let φ (z : ZMod q) := (bbsRedMaskBijection fVal z x hf).symm
  obtain ⟨hbg, hgg, hb₀, hg₀, hbsL, hgsL, _⟩ :=
    bbsRedEnvOfVecs_fields P r n d x true j₀.val bg (φ bg w₀) b₀ (φ b₀ w₁) bs
      (fun i => φ (bs i) (wi i)) es
  have hsNat : sRaw % q = ((sRaw : ZMod q)).val := by rw [ZMod.val_natCast]
  have hB₀_ne : B₀ ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero hf) hW) (inv_ne_zero hxe₀)
  have hBcast : (BNat : ZMod q) = B₀ := by
    dsimp only [BNat]
    rw [hsNat, show env.masks.bg = bg.val from hbg, show env.masks.b₀ = b₀.val from hb₀,
      show env.vecs.bs = _ from hbsL, mod_addScaledNat_ofFn bg b₀ (sRaw : ZMod q) m bs,
      ZMod.natCast_zmod_val]
    dsimp only [bg]; ring
  have hBnat_eq : BNat = B₀.val := by
    have hlt : BNat < q := Nat.mod_lt _ hq
    rw [← Nat.mod_eq_of_lt hlt, ← ZMod.val_natCast, hBcast]
  have hBnat_ne : B₀.val ≠ 0 := fun h => hB₀_ne ((ZMod.val_eq_zero B₀).mp h)
  have hcop : Nat.Coprime B₀.val q :=
    (hprime.elim.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hBnat_ne) (ZMod.val_lt B₀))).symm
  have hinvB : ((BinaryGcd.modInv B₀.val q : ℕ) : ZMod q) = B₀⁻¹ := by
    rw [BinaryGcd.modInv_eq_zmod_inv_val hq hcop, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hCcast : (CNat : ZMod q) = fVal⁻¹ * W - B₀ * x := by
    dsimp only [CNat]
    rw [hsNat, show env.masks.gg = (φ bg w₀).val from hgg,
      show env.masks.g₀Exp = (φ b₀ w₁).val from hg₀, show env.vecs.gs = _ from hgsL,
      mod_addScaledNat_ofFn (φ bg w₀) (φ b₀ w₁) (sRaw : ZMod q) m (fun i => φ (bs i) (wi i)),
      ZMod.natCast_zmod_val, bbsRed_mask_lin fVal x hf bg b₀ w₀ w₁ (sRaw : ZMod q) bs wi m]
    dsimp only [bg, W]; ring
  have heCast : (((CNat * BinaryGcd.modInv B₀.val q) % q : ℕ) : ZMod q) = e₀ := by
    rw [ZMod.natCast_mod, Nat.cast_mul, hCcast, hinvB, sub_mul,
      mul_right_comm B₀ x B₀⁻¹, mul_inv_cancel₀ hB₀_ne, one_mul]
    have hBinv : B₀⁻¹ = fVal * W⁻¹ * (x + e₀) := by
      dsimp only [B₀]; rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv]; ring
    rw [hBinv]
    calc (fVal⁻¹ * W) * (fVal * W⁻¹ * (x + e₀)) - x
        = (fVal⁻¹ * fVal) * (W * W⁻¹) * (x + e₀) - x := by ring
      _ = 1 * 1 * (x + e₀) - x := by rw [inv_mul_cancel₀ hf, mul_inv_cancel₀ hW]
      _ = e₀ := by ring
  exact ⟨hBnat_eq, hBnat_ne, by
    rw [← Nat.mod_eq_of_lt (Nat.mod_lt _ hq), ← ZMod.val_natCast, heCast]⟩

private theorem bbsRedEnv_true_step_eq (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (b₀ w₀ w₁ : ZMod (P.G₀.order d))
    (bs wi : Fin r → ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ) (e₀ : ZMod (P.G₀.order d))
    (hxe₀ : x + e₀ ≠ 0)
    (hW : w₀ + (sRaw : ZMod (P.G₀.order d)) * w₁ + ∑ i : Fin r, m i * wi i ≠ 0) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let W := w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i
    let B₀ := fVal⁻¹ * W * (x + e₀)⁻¹
    let bg := B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)
    let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w₀ w₁ bs wi es
    let params := bbsRedKeyParams P d w₀ w₁ wi
    ∀ (st : List (ℕ × List ℕ)), st.length = j₀.val →
      let mNats := List.ofFn fun i : Fin r => (m i).val
      let res := bbsRedHandlerPost P r env st.length mNats sRaw st
      let s : ZMod q := (sRaw : ZMod q)
      res.1 = encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e₀ s).A, e₀.val, s.val⟩ ∧
        bbsStateProj q res.2 = (e₀, encodeMsgVector m) :: bbsStateProj q st ∧
        res.2.length = st.length + 1 := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  intro q fVal hf W B₀ bg env params st hlen mNats res s
  obtain ⟨hfRoots, _, _⟩ := bbsRedEnv_true_params P r n d x j₀ bg b₀ w₀ w₁ bs wi es hGood
  have hesL := (bbsRedEnvOfVecs_fields P r n d x true j₀.val bg
    ((bbsRedMaskBijection fVal bg x hf).symm w₀) b₀
    ((bbsRedMaskBijection fVal b₀ x hf).symm w₁) bs
    (fun i => (bbsRedMaskBijection fVal (bs i) x hf).symm (wi i)) es).2.2.2.2.2.2
  obtain ⟨hBnat_eq, hBnat_ne, heNat_eq⟩ :=
    bbsRed_true_step_e_eq P r n d x j₀ b₀ w₀ w₁ bs wi es hGood m sRaw e₀ hxe₀ hW
  have hlenF : env.pre.fRoots.length ≤ qMax :=
    bbsRedPrepareEnv_fRoots_len_powerTable P r n d qMax x true j₀.val _
  have haEq : P.G₀.evalPowers (P.G₀.elemLenBound d) d
      (PrimeOrderGroupFamily.polyMulLinearMod q 0 B₀.val env.pre.fCoeffs) env.base.powerWords =
      P.G₀.encode d (signVal params x m e₀ s).A := by
    rw [show env.pre.fCoeffs = BonehBoyenSig.polyProd q 1 env.pre.fRoots from rfl,
      evalPowers_polyMulLinearMod P d x 0 B₀.val env.pre.fRoots hlenF env.base.powerWords rfl,
      hfRoots]
    have hmsgC : msgCommit params s m = W • P.G₀.generator d := by
      dsimp only [params, bbsRedKeyParams, msgCommit, toBBSParams, W, s]
      simp only [smul_smul, ← Finset.sum_smul, ← add_smul]
    dsimp only [signVal]
    rw [hmsgC, smul_smul]
    congr 2
    simp only [Nat.cast_zero, zero_mul, zero_add, ZMod.natCast_zmod_val]
    calc fVal * B₀ = (fVal * fVal⁻¹) * (W * (x + e₀)⁻¹) := by dsimp only [B₀]; ring
      _ = (x + e₀)⁻¹ * W := by rw [mul_inv_cancel₀ hf, one_mul, mul_comm]
  have hcond : (env.pre.b && (st.length == env.vecs.jStar) &&
      (env.vecs.jStar < env.vecs.es.length)) = true := by
    simp [show env.pre.b = true from rfl, show env.vecs.jStar = j₀.val from rfl,
      hlen, show env.vecs.es.length = qMax by rw [show env.vecs.es = _ from hesL, List.length_ofFn],
      j₀.isLt]
  have hsNat : sRaw % q = s.val := by rw [ZMod.val_natCast]
  dsimp only [res, bbsRedHandlerPost]
  rw [show env.base.d = d from rfl, hcond, hBnat_eq, heNat_eq, hsNat, beq_false_of_ne hBnat_ne]
  simp only [↓reduceIte, Bool.false_eq_true]
  refine ⟨congrArg (fun a => encSigPayloadWord ⟨a, e₀.val, s.val⟩) haEq, ?_, rfl⟩
  simp only [bbsStateProj, List.map_cons, ZMod.natCast_zmod_val]; rfl

private theorem bbsRed_true_W_zero_le (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) {r : ℕ} (w₀ w₁ : ZMod (P.G₀.order d))
    (wi m : Fin r → ZMod (P.G₀.order d)) (hw₁ : w₁ ≠ 0) :
    let q := P.G₀.order d
    ((ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
      decide (w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i = 0)) true ≤
      (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  let badS : ZMod q := -(w₀ + ∑ i : Fin r, m i * wi i) * w₁⁻¹
  have heq : ∀ s : ZMod q, (w₀ + s * w₁ + ∑ i : Fin r, m i * wi i = 0) ↔ s = badS := fun s => by
    constructor
    · intro h
      have hs : s * w₁ = -(w₀ + ∑ i : Fin r, m i * wi i) := by linear_combination h
      calc s = (s * w₁) * w₁⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hw₁, mul_one]
        _ = badS := by rw [hs]
    · intro h; rw [h]; dsimp only [badS]; rw [mul_assoc, inv_mul_cancel₀ hw₁, mul_one]; ring
  have hclose : CloseTo (PMF.uniformOfFintype (ZMod q))
      ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod q))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_one, ENNReal.coe_pow,
      ENNReal.coe_ofNat] using P.G₀.closeTo_uniform_sampleExp n d
  have hdiff := (hclose.symm.map (fun s : ZMod q => decide (s = badS))) {true}
  simp only [PMF.toOuterMeasure_apply_singleton, PMF.map_comp, Function.comp_def,
    Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply, ZMod.card] at hdiff
  have hcast : (fun sRaw : ℕ => decide (w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i = 0)) =
      (fun sRaw : ℕ => decide ((sRaw : ZMod q) = badS)) :=
    funext fun sRaw => decide_eq_decide.mpr (heq (sRaw : ZMod q))
  rwa [hcast]

private theorem bbsRed_true_rem_identity {q r : ℕ} [Fact q.Prime] (fVal : ZMod q)
    (hf : fVal ≠ 0)
    (x e₀ b₀ w₀ w₁ s sStar B₀ : ZMod q) (wi m mStar bs : Fin r → ZMod q)
    (i₀ : Fin r) (v : ZMod q) :
    let bs' := Function.update bs i₀ v
    let bg := B₀ - (s * b₀ + ∑ i : Fin r, m i * bs' i)
    let WStar := w₀ + sStar * w₁ + ∑ i : Fin r, mStar i * wi i
    let B_rest := B₀ + (sStar - s) * b₀ + ∑ i : Fin r, if i = i₀ then 0 else (mStar i - m i) * bs i
    fVal * ((bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs' i) * (-e₀) +
        (fVal⁻¹ * WStar - (bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs' i) * x)) =
      WStar - fVal * (x + e₀) * (B_rest + (mStar i₀ - m i₀) * v) := by
  intro bs' bg WStar B_rest
  have hBsplit : bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs' i =
      B_rest + (mStar i₀ - m i₀) * v := by
    have hsum : ∑ i : Fin r, (mStar i - m i) * bs' i =
        (mStar i₀ - m i₀) * v + ∑ i : Fin r, if i = i₀ then 0 else (mStar i - m i) * bs i := by
      have hite : (∑ i : Fin r, if i = i₀ then 0 else (mStar i - m i) * bs i) =
          ∑ i ∈ Finset.univ.erase i₀, (mStar i - m i) * bs i := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      rw [hite, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [bs', Function.update_self]
      congr 1; exact Finset.sum_congr rfl fun i hi => by
        simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    have h1 : bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs' i =
        B₀ + (sStar - s) * b₀ + ∑ i : Fin r, (mStar i - m i) * bs' i := by
      dsimp only [bg]; simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [h1, hsum]; dsimp only [B_rest]; ring
  rw [hBsplit]
  calc fVal * ((B_rest + (mStar i₀ - m i₀) * v) * (-e₀) +
        (fVal⁻¹ * WStar - (B_rest + (mStar i₀ - m i₀) * v) * x))
      = (fVal * fVal⁻¹) * WStar - fVal * (x + e₀) * (B_rest + (mStar i₀ - m i₀) * v) := by ring
    _ = WStar - fVal * (x + e₀) * (B_rest + (mStar i₀ - m i₀) * v) := by
        rw [mul_inv_cancel₀ hf, one_mul]

private theorem bbsRed_true_post_bad_rem_pt (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (b₀ w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (e₀ : ZMod (P.G₀.order d)) (hxe₀ : x + e₀ ≠ 0)
    (hesNe : ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀)
    (m mStar : Fin r → ZMod (P.G₀.order d)) (aStar : P.G₀.Carrier d) (s sStar : ZMod (P.G₀.order d))
    (B₀ : ZMod (P.G₀.order d)) (i₀ : Fin r) (hi₀ : mStar i₀ ≠ m i₀)
    (bs : Fin r → ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let params := bbsRedKeyParams P d w₀ w₁ wi
    Verify params (x • P.G₁.generator d) mStar ⟨aStar, e₀, sStar⟩ →
    ∃ vBad : ZMod q, ∀ v : ZMod q, v ≠ vBad →
      let bs' := Function.update bs i₀ v
      let bg := B₀ - (s * b₀ + ∑ i : Fin r, m i * bs' i)
      let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w₀ w₁ bs' wi es
      bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env
        (encodeMsgVector mStar, encSigPayloadWord ⟨P.G₀.encode d aStar, e₀.val, sStar.val⟩)) =
        true := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  intro q fVal hf params hver
  let WStar : ZMod q := w₀ + sStar * w₁ + ∑ i : Fin r, mStar i * wi i
  let dm : ZMod q := mStar i₀ - m i₀
  have hdm : dm ≠ 0 := sub_ne_zero.mpr hi₀
  let B_rest : ZMod q := B₀ + (sStar - s) * b₀ +
    ∑ i : Fin r, if i = i₀ then 0 else (mStar i - m i) * bs i
  refine ⟨dm⁻¹ * ((fVal * (x + e₀))⁻¹ * WStar - B_rest), fun v hv => ?_⟩
  intro bs' bg env
  have hfRoots := (bbsRedEnv_true_params P r n d x j₀ bg b₀ w₀ w₁ bs' wi es hGood).1
  refine bbsRedFiberEnv_post_win P r n d x true j₀.val hf bg b₀ w₀ w₁ bs' wi es hfRoots hver
    (Or.inr (mul_ne_zero ?_ ?_))
  · intro hlin
    have hz : fVal * ((bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs' i) * (-e₀) +
        (fVal⁻¹ * WStar - (bg + sStar * b₀ + ∑ i : Fin r, mStar i * bs' i) * x)) = 0 := by
      rw [hlin, mul_zero]
    rw [bbsRed_true_rem_identity fVal hf x e₀ b₀ w₀ w₁ s sStar B₀ wi m mStar bs i₀ v] at hz
    apply hv
    have hfx : fVal * (x + e₀) ≠ 0 := mul_ne_zero hf hxe₀
    have h1 : B_rest + dm * v = (fVal * (x + e₀))⁻¹ * WStar := by
      calc B_rest + dm * v = (fVal * (x + e₀))⁻¹ * (fVal * (x + e₀) * (B_rest + dm * v)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hfx, one_mul]
        _ = (fVal * (x + e₀))⁻¹ * WStar := by
            rw [show fVal * (x + e₀) * (B_rest + dm * v) = WStar from (sub_eq_zero.mp hz).symm]
    calc v = dm⁻¹ * (dm * v) := by rw [← mul_assoc, inv_mul_cancel₀ hdm, one_mul]
      _ = dm⁻¹ * ((fVal * (x + e₀))⁻¹ * WStar - B_rest) := by rw [eq_sub_of_add_eq' h1]
  · have hesL := (bbsRedEnvOfVecs_fields P r n d x true j₀.val bg
      ((bbsRedMaskBijection fVal bg x hf).symm w₀) b₀
      ((bbsRedMaskBijection fVal b₀ x hf).symm w₁) bs'
      (fun i => (bbsRedMaskBijection fVal (bs' i) x hf).symm (wi i)) es).2.2.2.2.2.2
    have hfR_eq : env.pre.fRoots = env.vecs.es.eraseIdx j₀.val := by
      dsimp only [env, bbsRedFiberEnv, bbsRedEnvOfVecs, bbsRedPrepareEnv]; simp [j₀.isLt]
    rw [hfR_eq, show env.vecs.es = _ from hesL,
      list_prod_eraseIdx_ofFn_zmod j₀ (fun z => z - e₀) es]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by
      split_ifs with h
      · exact one_ne_zero
      · exact sub_ne_zero.mpr (hesNe k h)

private theorem bbsRed_true_post_bad_rem_le (P : DecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (e₀ : ZMod (P.G₀.order d)) (hxe₀ : x + e₀ ≠ 0)
    (hesNe : ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀)
    (m : Fin r → ZMod (P.G₀.order d)) (s B₀ : ZMod (P.G₀.order d))
    (mW sW : List Bool) (st' : List (ZMod (P.G₀.order d) × List Bool))
    (hnmem : !((st'.map Prod.snd).contains mW) = true)
    (hmemM : encodeMsgVector m ∈ st'.map Prod.snd)
    (hverW : bbsVectorVerify P d r (bbsRedKeyPK P d w₀ w₁ x wi) mW sW = true)
    (heS : (sigPayloadDecoder.decode sW).elim false
      (fun ⟨_, eNat, _⟩ => decide ((eNat : ZMod (P.G₀.order d)) = e₀)) = true) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    (1 : ℝ≥0∞) ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          if bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
              (bbsRedFiberEnv P r n d x true j₀.val hf
                (B₀ - (s * b₀ + ∑ i : Fin r, m i * bs i)) b₀ w₀ w₁ bs wi es)
              (mW, sW)) = true then 1 else 0) +
        (q : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf
  obtain ⟨mStar, aStar, eStar, sStar, rfl, rfl, hver⟩ :=
    bbsVectorVerify_unpack P d r (w₀ • P.G₀.generator d) (w₁ • P.G₀.generator d)
      (fun i => wi i • P.G₀.generator d) (x • P.G₁.generator d) mW sW hverW
  have heEq : eStar = e₀ := by
    rw [sigPayloadDecoder.decode_enc] at heS
    simpa [ZMod.natCast_zmod_val] using heS
  subst heEq
  have hmne : mStar ≠ m := fun h => absurd hmemM (by simpa [h] using hnmem)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin r, mStar i₀ ≠ m i₀ := by
    by_contra h; push Not at h; exact hmne (funext h)
  let g (b₀ : ZMod q) (bs : Fin r → ZMod q) : Bool :=
    bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
      (bbsRedFiberEnv P r n d x true j₀.val hf
        (B₀ - (s * b₀ + ∑ i : Fin r, m i * bs i)) b₀ w₀ w₁ bs wi es)
      (encodeMsgVector mStar, encSigPayloadWord ⟨P.G₀.encode d aStar, eStar.val, sStar.val⟩))
  have h1 : ∀ b₀ : ZMod q, (1 : ℝ≥0∞) ≤
      (∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
        if g b₀ bs = true then 1 else 0) + (q : ℝ≥0∞)⁻¹ := fun b₀ => by
    rw [uniform_pi_update_sum_eq i₀]
    calc (1 : ℝ≥0∞)
        = ∑ _bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ * 1 :=
          (uniform_sum_mul_const 1).symm
      _ ≤ ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
            ((∑ v : ZMod q, (q : ℝ≥0∞)⁻¹ * if g b₀ (Function.update bs i₀ v) = true then 1 else 0) +
              (q : ℝ≥0∞)⁻¹) := Finset.sum_le_sum fun bs _ => by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          obtain ⟨vBad, hvBad⟩ := bbsRed_true_post_bad_rem_pt P r n d x j₀ b₀ w₀ w₁ wi es hGood
            eStar hxe₀ hesNe m mStar aStar s sStar B₀ i₀ hi₀ bs hver
          simpa only [mul_one] using zmod_avg_le_of_one_bad 1
            (fun v => g b₀ (Function.update bs i₀ v)) vBad hvBad
      _ = _ := by simp only [ZMod.card, mul_add, Finset.sum_add_distrib, uniform_sum_mul_const]
  calc (1 : ℝ≥0∞)
      = ∑ _b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ * 1 := by
        simpa [ZMod.card] using (uniform_sum_mul_const (α := ZMod q) 1).symm
    _ ≤ ∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
          ((∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
            if g b₀ bs = true then 1 else 0) + (q : ℝ≥0∞)⁻¹) :=
        Finset.sum_le_sum fun b₀ _ => mul_le_mul_of_nonneg_left (h1 b₀) zero_le
    _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [show (∑ _b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) = (q : ℝ≥0∞)⁻¹ by
          simpa [ZMod.card] using uniform_sum_mul_const (α := ZMod q) (q : ℝ≥0∞)⁻¹]

private theorem bbsRed_true_goodE_inj {q : ℕ} [Fact q.Prime] (fVal W x shift : ZMod q)
    (hf : fVal ≠ 0) (hW : W ≠ 0) :
    Function.Injective (fun e₀ : ZMod q => fVal⁻¹ * W * (x + e₀)⁻¹ - shift) := by
  intro e₁ e₂ heq
  exact add_left_cancel (inv_injective
    (mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hf) hW) (sub_left_inj.mp heq)))

private noncomputable def bbsType2WinE (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {r qMax : ℕ} (x w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (j₀ : Fin qMax) (e₀ : ZMod (P.G₀.order d))
    (res : (List Bool × List Bool) × List (ZMod (P.G₀.order d) × List Bool)) : Bool :=
  let q := P.G₀.order d
  let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
  let ((mW, sW), st') := res
  isMsgVector q r mW && !((st'.map Prod.snd).contains mW) &&
    bbsVectorVerify P d r pkWord mW sW && !(bbsIsType1E q x sW (st'.map Prod.fst)) &&
    (sigPayloadDecoder.decode sW).elim false (fun ⟨_, eNat, _⟩ => decide ((eNat : ZMod q) = e₀)) &&
    decide (∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀)

private theorem ennreal_sum2_tsum_swap {α β γ : Type} [Fintype α] [Fintype β]
    (μ : PMF γ) (w₁ : α → ℝ≥0∞) (w₂ : β → ℝ≥0∞) (f : α → β → γ → Bool) :
    (∑ a : α, w₁ a * ∑ b : β, w₂ b * (μ.map (f a b)) true) =
      ∑' y : γ, μ y * ∑ a : α, w₁ a * ∑ b : β, w₂ b * if f a b y = true then 1 else 0 := by
  simp_rw [Probability.PMF.map_apply_true, ← ennreal_tsum_mul_sum1 μ w₂,
    ← ennreal_tsum_mul_sum1 μ w₁]

private theorem ennreal_tsum_le_sum2_map {α β γ : Type} [Fintype α] [Fintype β]
    (μ : PMF γ) (g : γ → Bool) (w₁ : α → ℝ≥0∞) (w₂ : β → ℝ≥0∞) (c : ℝ≥0∞)
    (f : α → β → γ → Bool)
    (hpt : ∀ y : γ, μ y * (if g y = true then 1 else 0) ≤
      μ y * ((∑ a : α, w₁ a * ∑ b : β, w₂ b * if f a b y = true then 1 else 0) + c)) :
    (μ.map g) true ≤ (∑ a : α, w₁ a * ∑ b : β, w₂ b * (μ.map (f a b)) true) + c := by
  rw [Probability.PMF.map_apply_true]
  refine (tsum_le_tsum hpt).trans_eq ?_
  simp_rw [mul_add]
  rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    ← ennreal_sum2_tsum_swap μ w₁ w₂ f]

private noncomputable def bbsRedTrueTermR (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (x : ZMod (P.G₀.order d)) (env : BBSRedEnv P.toPairingGroupFamily)
    (prog : FunctionOracleComp Unit (List Bool × List Bool)) (st : List (ℕ × List ℕ)) :
    ℝ≥0∞ :=
  ((ProbOracleComp.runWith
    (fun req s => ProbComp.eval (bbsRedHandler P r env req s)) prog st).map
    fun ((mW, sW), _) =>
      bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true

private theorem bbsRed_true_type2_at_j_sum (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ) (e₀ : ZMod (P.G₀.order d)) (hxe₀ : x + e₀ ≠ 0)
    (hesNe : ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀) (B₀ : ZMod (P.G₀.order d))
    (sig : List Bool) (stNext : List (ZMod (P.G₀.order d) × List Bool))
    (hmemInit : encodeMsgVector m ∈ stNext.map Prod.snd)
    (cont : List Bool → FunctionOracleComp Unit (List Bool × List Bool)) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let params := bbsRedKeyParams P d w₀ w₁ wi
    let μ := ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) (cont sig) stNext
    (μ.map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          (μ.map fun ((mW, sW), _) => bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
            (bbsRedFiberEnv P r n d x true j₀.val hf
              (B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)) b₀ w₀ w₁ bs wi es)
            (mW, sW))) true) +
        (q : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf params μ
  refine ennreal_tsum_le_sum2_map μ (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)
    (fun _ => (q : ℝ≥0∞)⁻¹) (fun _ => (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹)
    (q : ℝ≥0∞)⁻¹ (fun b₀ bs ((mW, sW), _) => bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r
      (bbsRedFiberEnv P r n d x true j₀.val hf
        (B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)) b₀ w₀ w₁ bs wi es)
      (mW, sW))) fun ((mW, sW), st') => ?_
  by_cases h0 : μ ((mW, sW), st') = 0
  · simp [h0]
  · by_cases hw : bbsType2WinE P d x w₀ w₁ wi es j₀ e₀ ((mW, sW), st') = true
    · have hmemM : encodeMsgVector m ∈ st'.map Prod.snd :=
        ((runWith_bbsTapeWord_suffix P n d r params x es (cont sig) stNext
          ((PMF.mem_support_iff μ _).mpr h0)).map Prod.snd).subset hmemInit
      have hw0 := hw
      dsimp only [bbsType2WinE] at hw
      simp only [Bool.and_eq_true] at hw
      have hbad := bbsRed_true_post_bad_rem_le P r n d x j₀ w₀ w₁ wi es hGood e₀ hxe₀ hesNe
        m (sRaw : ZMod q) B₀ mW sW st' hw.1.1.1.1.2 hmemM hw.1.1.1.2 hw.1.2
      simp only [hw0, ↓reduceIte, mul_one]
      exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hbad zero_le)
    · simp [hw]

private theorem pmf_map_proj_fst_eq {α₁ α₂ β γ δ : Type} {p : PMF ((α₁ × α₂) × β)}
    {q : PMF ((α₁ × α₂) × γ)} {proj : β → γ} (h : p.map (fun x => (x.1, proj x.2)) = q)
    (f : α₁ × α₂ → δ) :
    (q.map fun ((a, b), _) => f (a, b)) = p.map fun ((a, b), _) => f (a, b) := by
  rw [← h, PMF.map_comp]
  exact congrArg (PMF.map · p) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)

private theorem bbsRed_true_type2_at_j_pt (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ)
    (hW : w₀ + (sRaw : ZMod (P.G₀.order d)) * w₁ + ∑ i : Fin r, m i * wi i ≠ 0)
    (cont : List Bool → FunctionOracleComp Unit (List Bool × List Bool)) {k : ℕ}
    (hcont : ∀ a, (cont a).IsQueryBounded k) (st : List (ℕ × List ℕ)) (hlen : st.length = j₀.val)
    (hk : st.length + 1 + k ≤ qMax) (e₀ : ZMod (P.G₀.order d)) (hxe₀ : x + e₀ ≠ 0)
    (hesNe : ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let params := bbsRedKeyParams P d w₀ w₁ wi
    let W := w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i
    let B₀ := fVal⁻¹ * W * (x + e₀)⁻¹
    let sig := encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e₀ (sRaw : ZMod q)).A,
      e₀.val, (sRaw : ZMod q).val⟩
    let stNext := (e₀, encodeMsgVector m) :: bbsStateProj q st
    ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x (Function.update es j₀ e₀))
      (cont sig) stNext).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          let bg := B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)
          let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w₀ w₁ bs wi es
          let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val)
            sRaw st
          bbsRedTrueTermR P d r x env (cont res.1) res.2) +
        (q : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf params W B₀ sig stNext
  rw [bbsTapeWord_runWith_gt_update P n d r params x es j₀ e₀ (cont sig) stNext
    (by simp [stNext, bbsStateProj, hlen])]
  have hsum := bbsRed_true_type2_at_j_sum P d r n qMax x j₀ w₀ w₁ wi es hGood m sRaw e₀ hxe₀
    hesNe B₀ sig stNext (by simp [stNext]) cont
  refine hsum.trans_eq (congrArg (· + (q : ℝ≥0∞)⁻¹) ?_)
  refine Finset.sum_congr rfl fun b₀ _ => congrArg _ (Finset.sum_congr rfl fun bs _ => ?_)
  congr 1
  let bg := B₀ - ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)
  let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w₀ w₁ bs wi es
  let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val) sRaw st
  obtain ⟨hsig, hst, hlen2⟩ := bbsRedEnv_true_step_eq P r n d x j₀ b₀ w₀ w₁ bs wi es hGood m sRaw
    e₀ hxe₀ hW st hlen
  have hrw := bbsRedEnv_runWith_of_step P r n d x env params es (j₀.val + 1)
    (fun req s hlo hlt =>
      have hne : s.length ≠ j₀.val := by omega
      bbsRedEnv_step_nonSpecial P r n d x true j₀.val hf bg b₀ w₀ w₁ bs wi es req s hlt
        (hGood ⟨s.length, hlt⟩ (fun h => hne (congrArg Fin.val h))) (by simp [hne])
        (by simpa [j₀.isLt] using bbsRedEnv_true_roots x j₀ es hGood s.length hlt hne))
    (hcont res.1) res.2 (hlen2 ▸ by omega) (hlen2 ▸ hk)
  dsimp only at hsig hst hrw
  have hrw2 : (ProbOracleComp.runWith
      (fun req s => ProbComp.eval (bbsRedHandler P r env req s)) (cont res.1) res.2).map
      (fun x => (x.1, bbsStateProj q x.2)) =
      ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) (cont sig) stNext := by
    rw [hsig, hst] at hrw; rw [hsig]; exact hrw
  exact congrArg (· true) (pmf_map_proj_fst_eq hrw2
    (fun p => bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env p)))

private theorem bbsRed_true_inj_sum_le {q : ℕ} [Fact q.Prime] (fVal W x : ZMod q)
    (hf : fVal ≠ 0) (hW : W ≠ 0) (goodE : Finset (ZMod q)) (shift : ZMod q) (F : ZMod q → ℝ≥0∞) :
    (∑ e₀ ∈ goodE, (q : ℝ≥0∞)⁻¹ * F (fVal⁻¹ * W * (x + e₀)⁻¹ - shift)) ≤
      ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ * F bg := by
  let fn : ZMod q → ZMod q := fun e₀ => fVal⁻¹ * W * (x + e₀)⁻¹ - shift
  calc (∑ e₀ ∈ goodE, (q : ℝ≥0∞)⁻¹ * F (fn e₀))
      = ∑ bg ∈ goodE.image fn, (q : ℝ≥0∞)⁻¹ * F bg :=
        (Finset.sum_image (f := fun bg => (q : ℝ≥0∞)⁻¹ * F bg) fun _ _ _ _ heq =>
          bbsRed_true_goodE_inj fVal W x shift hf hW heq).symm
    _ ≤ ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ * F bg := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem bbsRed_true_type2_at_j_sRaw_le (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (m : Fin r → ZMod (P.G₀.order d)) (sRaw : ℕ)
    (hW : w₀ + (sRaw : ZMod (P.G₀.order d)) * w₁ + ∑ i : Fin r, m i * wi i ≠ 0)
    (cont : List Bool → FunctionOracleComp Unit (List Bool × List Bool)) {k : ℕ}
    (hcont : ∀ a, (cont a).IsQueryBounded k) (st : List (ℕ × List ℕ)) (hlen : st.length = j₀.val)
    (hk : st.length + 1 + k ≤ qMax) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let params := bbsRedKeyParams P d w₀ w₁ wi
    (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
      if x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ then
        let sig := encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e₀ (sRaw : ZMod q)).A,
          e₀.val, (sRaw : ZMod q).val⟩
        let stNext := (e₀, encodeMsgVector m) :: bbsStateProj q st
        ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x (Function.update es j₀ e₀))
          (cont sig) stNext).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true
      else 0) ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
            let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w₀ w₁ bs wi es
            let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val)
              sRaw st
            bbsRedTrueTermR P d r x env (cont res.1) res.2) +
        (q : ℝ≥0∞)⁻¹ := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf params
  let W := w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i
  let goodE : Finset (ZMod q) :=
    Finset.univ.filter fun e₀ : ZMod q => x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀
  let gTape (e₀ : ZMod q) : ℝ≥0∞ :=
    let sig := encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e₀ (sRaw : ZMod q)).A,
      e₀.val, (sRaw : ZMod q).val⟩
    ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x (Function.update es j₀ e₀))
      (cont sig) ((e₀, encodeMsgVector m) :: bbsStateProj q st)).map
      (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true
  let termR (b₀ : ZMod q) (bs : Fin r → ZMod q) (bg : ZMod q) : ℝ≥0∞ :=
    let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w₀ w₁ bs wi es
    let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val) sRaw st
    bbsRedTrueTermR P d r x env (cont res.1) res.2
  have hLHS : (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
      if x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ then gTape e₀ else 0) =
      ∑ e₀ ∈ goodE, (q : ℝ≥0∞)⁻¹ * gTape e₀ := by
    dsimp only [goodE]; rw [Finset.sum_filter]; simp only [mul_ite, mul_zero]
  have hpt : ∀ e₀ ∈ goodE, (q : ℝ≥0∞)⁻¹ * gTape e₀ ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          ((q : ℝ≥0∞)⁻¹ *
            termR b₀ bs (fVal⁻¹ * W * (x + e₀)⁻¹ -
              ((sRaw : ZMod q) * b₀ + ∑ i : Fin r, m i * bs i)))) +
        (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹ := fun e₀ he => by
    have hmem := (Finset.mem_filter.mp he).2
    have hmul := mul_le_mul_of_nonneg_left
      (bbsRed_true_type2_at_j_pt P d r n qMax x j₀ w₀ w₁ wi es hGood m sRaw hW cont
        hcont st hlen hk e₀ hmem.1 hmem.2) (zero_le : (0 : ℝ≥0∞) ≤ (q : ℝ≥0∞)⁻¹)
    rw [mul_add, Finset.mul_sum] at hmul
    refine hmul.trans_eq (congrArg (· + (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) ?_)
    refine Finset.sum_congr rfl fun b₀ _ => congrArg ((q : ℝ≥0∞)⁻¹ * ·) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun bs _ => mul_left_comm (q : ℝ≥0∞)⁻¹ _ _
  change (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
    if x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ then gTape e₀ else 0) ≤ _
  rw [hLHS]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := goodE)]
  refine add_le_add ?_ ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq
    (by simpa [ZMod.card] using uniform_sum_mul_const (α := ZMod q) (q : ℝ≥0∞)⁻¹))
  refine Finset.sum_le_sum fun b₀ _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  rw [Finset.sum_comm (s := goodE)]
  refine Finset.sum_le_sum fun bs _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (bbsRed_true_inj_sum_le fVal W x hf hW goodE _ (termR b₀ bs)) zero_le

private theorem bbsRed_true_step_at_j_tape_le (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (extQ : Unit × List Bool)
    (m : Fin r → ZMod (P.G₀.order d)) (hm : decodeMsgVector (P.G₀.order d) r extQ.2 = some m)
    (cont : List Bool → FunctionOracleComp Unit (List Bool × List Bool))
    (st : List (ℕ × List ℕ)) (hlen : st.length = j₀.val) (e₀ : ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    let params := bbsRedKeyParams P d w₀ w₁ wi
    (((bbsTapeFunctionOracle P n d r params x (Function.update es j₀ e₀) extQ
        (bbsStateProj q st)).bind fun (a, s₁) =>
      ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x (Function.update es j₀ e₀))
        (cont a) s₁).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true ≤
      ∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw *
        if x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ then
          let sig := encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e₀ (sRaw : ZMod q)).A,
            e₀.val, (sRaw : ZMod q).val⟩
          let stNext := (e₀, encodeMsgVector m) :: bbsStateProj q st
          ((ProbOracleComp.runWith
              (bbsTapeFunctionOracle P n d r params x (Function.update es j₀ e₀))
            (cont sig) stNext).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true
        else 0 := by
  intro q params
  have hw := encodeMsgVector_eq_of_decode_eq_some hm
  have hstlen : (bbsStateProj q st).length < qMax := by simp [bbsStateProj, hlen, j₀.isLt]
  have hidx : (⟨(bbsStateProj q st).length, hstlen⟩ : Fin qMax) = j₀ :=
    Fin.ext (by simp [bbsStateProj, hlen])
  dsimp only [bbsTapeFunctionOracle]; rw [hm]
  simp only [hstlen, ↓reduceDIte, hidx, Function.update_self, PMF.bind_map, Function.comp_def,
    PMF.map_bind, PMF.bind_apply]
  refine tsum_le_tsum fun sRaw => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hgood : x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀
  · rw [ite_eq_left_iff.mpr (fun h => absurd hgood h),
      ite_eq_right_iff.mpr (fun h => absurd h hgood.1), hw]
  · simp only [hgood, ↓reduceIte, nonpos_iff_eq_zero]
    by_cases h0 : x + e₀ = 0
    · simp only [h0, ↓reduceIte, Probability.PMF.map_apply_true, tsum_eq_zero_iff]
      intro ⟨⟨mW, sW⟩, st'⟩
      have hfalse : bbsType2WinE P d x w₀ w₁ wi es j₀ e₀ ((mW, sW), st') = false := by
        dsimp only [bbsType2WinE, bbsIsType1E]
        cases sigPayloadDecoder.decode sW with
        | none => simp
        | some p => by_cases he : (p.eNat : ZMod q) = e₀ <;> simp [he, h0]
      simp [hfalse]
    · have hne : ¬∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ := fun h => hgood ⟨h0, h⟩
      have hf0 : ∀ y, bbsType2WinE P d x w₀ w₁ wi es j₀ e₀ y = false := fun _ => by
        dsimp only [bbsType2WinE]; simp [hne]
      split_ifs <;> simp [hf0]

private theorem bbsRed_true_type2_step_at_j_sRaw_pt (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (m : Fin r → ZMod (P.G₀.order d))
    (cont : List Bool → FunctionOracleComp Unit (List Bool × List Bool)) {k : ℕ}
    (hcont : ∀ a, (cont a).IsQueryBounded k) (st : List (ℕ × List ℕ)) (hlen : st.length = j₀.val)
    (hk : st.length + 1 + k ≤ qMax) (sRaw : ℕ) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let params := bbsRedKeyParams P d w₀ w₁ wi
    (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
      if x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ then
        let sig := encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e₀ (sRaw : ZMod q)).A,
          e₀.val, (sRaw : ZMod q).val⟩
        let stNext := (e₀, encodeMsgVector m) :: bbsStateProj q st
        ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x (Function.update es j₀ e₀))
          (cont sig) stNext).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true
      else 0) ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
            let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w₀ w₁ bs wi es
            let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val)
              sRaw st
            bbsRedTrueTermR P d r x env (cont res.1) res.2) +
        ((q : ℝ≥0∞)⁻¹ +
          if w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i = 0 then (1 : ℝ≥0∞) else 0) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q fVal hf params
  by_cases hW : w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i = 0
  · rw [ite_eq_left hW]
    refine le_trans (Finset.sum_le_sum fun e₀ _ => mul_le_mul_of_nonneg_left (by
      split_ifs
      · exact PMF.coe_le_one _ true
      · exact zero_le) zero_le) ?_
    rw [show (∑ _e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ * 1) = 1 by
      simpa [ZMod.card] using uniform_sum_mul_const (α := ZMod q) 1]
    exact le_add_self.trans le_add_self
  · rw [ite_eq_right hW, add_zero]
    exact bbsRed_true_type2_at_j_sRaw_le P d r n qMax x j₀ w₀ w₁ wi es hGood m sRaw hW
      cont hcont st hlen hk

private theorem bbsRed_true_type2_step_at_j (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (hw₁ : w₁ ≠ 0) (extQ : Unit × List Bool) (m : Fin r → ZMod (P.G₀.order d))
    (hm : decodeMsgVector (P.G₀.order d) r extQ.2 = some m)
    (cont : List Bool → FunctionOracleComp Unit (List Bool × List Bool)) {k : ℕ}
    (hcont : ∀ a, (cont a).IsQueryBounded k) (st : List (ℕ × List ℕ)) (hlen : st.length = j₀.val)
    (hk : st.length + 1 + k ≤ qMax) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let params := bbsRedKeyParams P d w₀ w₁ wi
    (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
      (((bbsTapeFunctionOracle P n d r params x (Function.update es j₀ e₀) extQ
          (bbsStateProj q st)).bind fun (a, s₁) =>
        ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x (Function.update es j₀ e₀))
          (cont a) s₁).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true) ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
            let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w₀ w₁ bs wi es
            (((ProbComp.eval (bbsRedHandler P r env extQ st)).bind fun (a, s₁) =>
              ProbOracleComp.runWith
                (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
                (cont a) s₁).map fun ((mW, sW), _) =>
                  bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true) +
        (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  intro q fVal hf params
  let gTape (sRaw : ℕ) (e₀ : ZMod q) : ℝ≥0∞ :=
    if x + e₀ ≠ 0 ∧ ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀ then
      let sig := encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e₀ (sRaw : ZMod q)).A,
        e₀.val, (sRaw : ZMod q).val⟩
      ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x (Function.update es j₀ e₀))
        (cont sig) ((e₀, encodeMsgVector m) :: bbsStateProj q st)).map
        (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true
    else 0
  let termR (sRaw : ℕ) (b₀ : ZMod q) (bs : Fin r → ZMod q) (bg : ZMod q) : ℝ≥0∞ :=
    let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w₀ w₁ bs wi es
    let res := bbsRedHandlerPost P r env st.length (List.ofFn fun i : Fin r => (m i).val) sRaw st
    bbsRedTrueTermR P d r x env (cont res.1) res.2
  have h1 : (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ * _) ≤
      ∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw * gTape sRaw e₀ :=
    Finset.sum_le_sum fun e₀ _ => mul_le_mul_of_nonneg_left
      (bbsRed_true_step_at_j_tape_le P d r n qMax x j₀ w₀ w₁ wi es extQ m hm cont st hlen e₀)
      zero_le
  have herr : (∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw *
      ((q : ℝ≥0∞)⁻¹ + if w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i = 0 then 1 else 0)) ≤
      2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    have hW := bbsRed_true_W_zero_le P n d w₀ w₁ wi m hw₁
    dsimp only at hW
    rw [Probability.PMF.map_apply_true] at hW
    simp_rw [mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have hW' : (∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw *
        if w₀ + (sRaw : ZMod q) * w₁ + ∑ i : Fin r, m i * wi i = 0 then (1 : ℝ≥0∞) else 0) ≤
        (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
      simpa only [decide_eq_true_eq] using hW
    exact (add_le_add le_rfl hW').trans_eq (by rw [← add_assoc, ← two_mul])
  refine (h1.trans (ennreal_tsum_sum1_le_sum3_add (ProbComp.eval (P.G₀.sampleExp n d))
    (fun _ => (q : ℝ≥0∞)⁻¹) (fun _ => (q : ℝ≥0∞)⁻¹)
    (fun _ => (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹) (fun _ => (q : ℝ≥0∞)⁻¹) gTape termR _ _
    (bbsRed_true_type2_step_at_j_sRaw_pt P d r n qMax x j₀ w₀ w₁ wi es hGood m cont hcont st
      hlen hk)
    herr)).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun b₀ _ => congrArg _ (Finset.sum_congr rfl fun bs _ =>
    congrArg _ (Finset.sum_congr rfl fun bg _ => congrArg _ ?_))
  dsimp only [termR]
  rw [eval_bbsRedHandler_some P r _ extQ st m hm, PMF.bind_map, PMF.map_bind, PMF.bind_apply]; rfl

private theorem bbsRed_true_type2_step_lt (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (extQ : Unit × List Bool) (m : Fin r → ZMod (P.G₀.order d))
    (hm : decodeMsgVector (P.G₀.order d) r extQ.2 = some m)
    (cont : List Bool → FunctionOracleComp Unit (List Bool × List Bool))
    (st : List (ℕ × List ℕ)) (hlt : st.length < j₀.val)
    (ih : ∀ sRaw : ℕ,
      let q := P.G₀.order d
      let hlen : st.length < qMax := hlt.trans j₀.isLt
      let e := es ⟨st.length, hlen⟩
      let sig := encSigPayloadWord ⟨P.G₀.encode d (signVal (bbsRedKeyParams P d w₀ w₁ wi) x m e
        (sRaw : ZMod q)).A, e.val, (sRaw : ZMod q).val⟩
      let st1 := (e.val, List.ofFn fun i : Fin r => (m i).val) :: st
      (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r (bbsRedKeyParams P d w₀ w₁ wi) x
          (Function.update es j₀ e₀)) (cont sig) (bbsStateProj q st1)).map
          (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true) ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
            let hf := prod_ite_one_ne_zero j₀ x es hGood
            let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w₀ w₁ bs wi es
            bbsRedTrueTermR P d r x env (cont sig) st1) +
        (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞))) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let params := bbsRedKeyParams P d w₀ w₁ wi
    (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
      (((bbsTapeFunctionOracle P n d r params x (Function.update es j₀ e₀) extQ
          (bbsStateProj q st)).bind fun (a, s₁) =>
        ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x (Function.update es j₀ e₀))
          (cont a) s₁).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true) ≤
      (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
            let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w₀ w₁ bs wi es
            (((ProbComp.eval (bbsRedHandler P r env extQ st)).bind fun (a, s₁) =>
              ProbOracleComp.runWith
                (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
                (cont a) s₁).map fun ((mW, sW), _) =>
                  bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true) +
        (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  intro q fVal hf params
  have hlen : st.length < qMax := hlt.trans j₀.isLt
  have hneJ : st.length ≠ j₀.val := Nat.ne_of_lt hlt
  let e := es ⟨st.length, hlen⟩
  let st1 := (e.val, List.ofFn fun i : Fin r => (m i).val) :: st
  have hst1Proj : (e, encodeMsgVector m) :: bbsStateProj q st = bbsStateProj q st1 := by
    simp only [st1, bbsStateProj, List.map_cons, ZMod.natCast_zmod_val]; rfl
  have hstlen : (bbsStateProj q st).length < qMax := by simp [bbsStateProj, hlen]
  have hneIdx : (⟨(bbsStateProj q st).length, hstlen⟩ : Fin qMax) ≠ j₀ :=
    fun h => hneJ (by simpa [bbsStateProj] using congrArg Fin.val h)
  have heNZ : x + e ≠ 0 := hGood ⟨st.length, hlen⟩ (fun h => hneJ (congrArg Fin.val h))
  have hw := encodeMsgVector_eq_of_decode_eq_some hm
  have hL : ∀ e₀ : ZMod q,
      (((bbsTapeFunctionOracle P n d r params x (Function.update es j₀ e₀) extQ
          (bbsStateProj q st)).bind fun (a, s₁) =>
        ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x (Function.update es j₀ e₀))
          (cont a) s₁).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true =
      ∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw *
        let sig := encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
          e.val, (sRaw : ZMod q).val⟩
        ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x (Function.update es j₀ e₀))
          (cont sig) (bbsStateProj q st1)).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true :=
    fun e₀ => by
      dsimp only [bbsTapeFunctionOracle]; rw [hm]
      simp only [hstlen, ↓reduceDIte, Function.update_of_ne hneIdx, PMF.bind_map,
        Function.comp_def, PMF.map_bind, PMF.bind_apply]
      rw [show (⟨(bbsStateProj q st).length, hstlen⟩ : Fin qMax) = ⟨st.length, hlen⟩ from
        Fin.ext (by simp [bbsStateProj])]
      refine tsum_congr fun sRaw => congrArg (_ * ·) ?_
      simp [heNZ, e, hw, hst1Proj, q]
  have hR : ∀ b₀ bs bg,
      let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w₀ w₁ bs wi es
      (((ProbComp.eval (bbsRedHandler P r env extQ st)).bind fun (a, s₁) =>
        ProbOracleComp.runWith
          (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
          (cont a) s₁).map fun ((mW, sW), _) =>
            bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true =
      ∑' sRaw : ℕ, (ProbComp.eval (P.G₀.sampleExp n d)) sRaw *
        let sig := encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
          e.val, (sRaw : ZMod q).val⟩
        bbsRedTrueTermR P d r x env (cont sig) st1 :=
    fun b₀ bs bg => by
      dsimp only
      rw [bbsRedEnv_step_nonSpecial_eval P r n d x true j₀.val hf bg b₀ w₀ w₁ bs wi es extQ m hm
        st hlen (by simp [hneJ])
        (by simpa [j₀.isLt] using bbsRedEnv_true_roots x j₀ es hGood st.length hlen hneJ),
        PMF.bind_map, PMF.map_bind, PMF.bind_apply]
      rfl
  simp_rw [hL, hR]
  exact ennreal_tsum_sum1_le_sum3_add (ProbComp.eval (P.G₀.sampleExp n d))
    (fun _ => (q : ℝ≥0∞)⁻¹) (fun _ => (q : ℝ≥0∞)⁻¹)
    (fun _ => (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹) (fun _ => (q : ℝ≥0∞)⁻¹) _ _ _ _ ih
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])

private theorem bbsRed_true_type2_j_le (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r n qMax : ℕ) (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax)
    (w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0)
    (hw₁ : w₁ ≠ 0) :
    let q := P.G₀.order d
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    let params := bbsRedKeyParams P d w₀ w₁ wi
    ∀ {k : ℕ} {prog : FunctionOracleComp Unit (List Bool × List Bool)}, prog.IsQueryBounded k →
      ∀ (st : List (ℕ × List ℕ)), st.length ≤ j₀.val → st.length + k ≤ qMax →
        ((bbsStateProj q st).map Prod.fst).reverse =
          (List.ofFn fun i : Fin qMax => es i).take st.length →
        (∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
          ((ProbOracleComp.runWith
              (bbsTapeFunctionOracle P n d r params x (Function.update es j₀ e₀))
            prog (bbsStateProj q st)).map (bbsType2WinE P d x w₀ w₁ wi es j₀ e₀)) true) ≤
          (∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
            ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
              ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
                let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w₀ w₁ bs wi es
                bbsRedTrueTermR P d r x env prog st) +
            (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞))
  | k, prog, hQ, st, hle, hk, hinv => by
    induction hQ generalizing st with
    | pure a k =>
      have hf (e₀ : ZMod (P.G₀.order d)) :
          bbsType2WinE P d x w₀ w₁ wi es j₀ e₀ (a, bbsStateProj (P.G₀.order d) st) = false := by
        dsimp only [bbsType2WinE, bbsIsType1E]
        cases sigPayloadDecoder.decode a.2 with
        | none => simp
        | some p =>
          by_cases he : (p.eNat : ZMod (P.G₀.order d)) = e₀
          · by_cases hall : ∀ k : Fin qMax, k ≠ j₀ → es k ≠ e₀
            · have hnmem : e₀ ∉ (bbsStateProj (P.G₀.order d) st).map Prod.fst := fun hm => by
                rcases (bbsTapeWord_queriedEs_iff es (bbsStateProj (P.G₀.order d) st)
                  (by simpa [bbsStateProj] using hinv) e₀).mp hm with ⟨k₀, hk₀, hke⟩
                exact hall k₀ (fun h => by
                  rw [h] at hk₀; simp only [bbsStateProj, List.length_map] at hk₀; omega) hke
              simp [he, hnmem]
            · simp [hall]
          · simp [he]
      simp [ProbOracleComp.runWith_pure, hf]
    | liftBind q cont k hq ih =>
      rcases q with u | extQ
      · simp only [bbsRedTrueTermR, ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm,
          PMF.map_bind, PMF.bind_apply]
        simp_rw [← ProbOracleComp.runWith_eq_run_interpret]
        simp only [Sum.elim_inl, add_zero] at hk
        exact ennreal_tsum_sum1_le_sum3_add (ProbComp.unifOracle u) _ _ _ _ _ _ _ _
          (fun v => ih v st hle hk hinv) (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
      · simp only [Sum.elim_inr] at hk
        cases hm : decodeMsgVector (P.G₀.order d) r extQ.2 with
        | none =>
          have hnone (env : BBSRedEnv P.toPairingGroupFamily) (hd : env.base.d = d) :
              bbsRedTrueTermR P d r x env (OracleComp.query (Sum.inr extQ) >>= cont) st =
                bbsRedTrueTermR P d r x env (cont []) st := by
            dsimp only [bbsRedTrueTermR]
            simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
            dsimp only [StateT.run]
            rw [eval_bbsRedHandler_none P r env extQ st (by rw [hd]; exact hm), PMF.pure_bind]
          simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
          dsimp only [StateT.run, bbsTapeFunctionOracle]
          simp_rw [hm, PMF.pure_bind]
          have hstep := ih [] st hle (by omega) hinv
          simp only [ProbOracleComp.runWith_eq_run_interpret] at hstep
          refine hstep.trans_eq ?_
          congr 1
          exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_congr rfl fun _ _ =>
            congrArg _ (Finset.sum_congr rfl fun _ _ => congrArg _ (hnone _ rfl).symm))
        | some msg =>
          have hR_step : ∀ env : BBSRedEnv P.toPairingGroupFamily,
              bbsRedTrueTermR P d r x env (OracleComp.query (Sum.inr extQ) >>= cont) st =
                (((ProbComp.eval (bbsRedHandler P r env extQ st)).bind fun (a, s₁) =>
                  ProbOracleComp.runWith
                    (fun req s => ProbComp.eval (bbsRedHandler P r env req s)) (cont a) s₁).map
                  fun ((mW, sW), _) =>
                    bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW))) true :=
            fun env => by
              dsimp only [bbsRedTrueTermR]
              simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm,
                PMF.map_bind]
              rfl
          simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
          simp_rw [hR_step]
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · have hinv1 : ((bbsStateProj (P.G₀.order d)
                ((es ⟨st.length, hlt.trans j₀.isLt⟩ |>.val,
                  List.ofFn fun i : Fin r => (msg i).val) :: st)).map Prod.fst).reverse =
                (List.ofFn fun i : Fin qMax => es i).take
                  (((es ⟨st.length, hlt.trans j₀.isLt⟩ |>.val,
                    List.ofFn fun i : Fin r => (msg i).val) :: st).length) := by
              dsimp only [bbsStateProj] at hinv ⊢
              rw [List.map_cons, List.map_cons, List.reverse_cons, List.length_cons,
                ZMod.natCast_zmod_val, hinv, List.take_succ_eq_append_getElem (by simp; omega)]
              simp
            simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run, PMF.map_bind] using
              bbsRed_true_type2_step_lt P d r n qMax x j₀ w₀ w₁ wi es hGood extQ msg hm cont st
                hlt fun sRaw => ih _ _ hlt (by simp; omega) hinv1
          · simpa only [ProbOracleComp.runWith_eq_run_interpret, StateT.run, PMF.map_bind] using
              bbsRed_true_type2_step_at_j P d r n qMax x j₀ w₀ w₁ wi es hGood hw₁ extQ msg hm cont
                hq st heq (by omega)

private theorem bbsRed_true_w1Zero_prob_eq {q r : ℕ} [Fact q.Prime] :
    (∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ *
      if w.2.1 = 0 then (1 : ℝ≥0∞) else 0) = (q : ℝ≥0∞)⁻¹ := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  rw [← Finset.mul_sum, Finset.sum_boole]
  let e : (ZMod q × (Fin r → ZMod q)) ≃ {w : BBSKeyTuple q r // w.2.1 = 0} :=
    ⟨fun p => ⟨(p.1, 0, p.2), rfl⟩, fun ⟨⟨w₀, _, wi⟩, _⟩ => (w₀, wi), fun _ => rfl,
      fun ⟨⟨_, _, _⟩, h⟩ => Subtype.ext (by cases h; rfl)⟩
  have hcard : (Finset.univ.filter fun w : BBSKeyTuple q r => w.2.1 = 0).card = q * q ^ r := by
    rw [← Fintype.card_subtype, ← Fintype.card_congr e]; simp
  rw [hcard]
  simp only [BBSKeyTuple, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow]
  rw [ENNReal.mul_inv (Or.inl hq0) (Or.inl (ENNReal.natCast_ne_top q)), mul_assoc,
    ENNReal.inv_mul_cancel (mul_ne_zero hq0 (pow_ne_zero _ hq0))
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))), mul_one]

private theorem bbsRed_true_type2_pt_split (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n
        (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w₀ w₁ x wi))).IsQueryBounded qMax)
    (x w₀ w₁ : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d))
    (es : Fin qMax → ZMod (P.G₀.order d)) (hInj : Function.Injective es) :
    let q := P.G₀.order d
    let params := bbsRedKeyParams P d w₀ w₁ wi
    let pkWord := bbsRedKeyPK P d w₀ w₁ x wi
    ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es)
        (adversary n (encProd P.G₀.encDesc encBits (d, pkWord))) []).map fun ((mW, sW), st) =>
      isMsgVector q r mW && !((st.map Prod.snd).contains mW) &&
        bbsVectorVerify P d r pkWord mW sW &&
        (bbsIsType1E q x sW (st.map Prod.fst) == false)) true ≤
      ∑ j₀ : Fin qMax,
        ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es)
            (adversary n (encProd P.G₀.encDesc encBits (d, pkWord))) []).map
          (bbsType2WinE P d x w₀ w₁ wi es j₀ (es j₀))) true := by
  intro q params pkWord
  refine Probability.PMF.map_true_le_sum _ Finset.univ fun ⟨⟨mW, sW⟩, st⟩ hmem hwin => ?_
  have hinv := runWith_bbsTapeWord_tapeInv P n d r params x es (hQ w₀ w₁ x wi) [] (by simp) rfl hmem
  simp only [Bool.and_eq_true, beq_iff_eq] at hwin
  rcases hwin with ⟨⟨⟨hmv, hfresh⟩, hbv⟩, ht1f⟩
  obtain ⟨mStar, aStar, eStar, sStar, rfl, rfl, _⟩ :=
    bbsVectorVerify_unpack P d r (w₀ • P.G₀.generator d) (w₁ • P.G₀.generator d)
      (fun i => wi i • P.G₀.generator d) (x • P.G₁.generator d) mW sW hbv
  have hdec := sigPayloadDecoder.decode_enc ⟨P.G₀.encode d aStar, eStar.val, sStar.val⟩
  have hmemE : eStar ∈ st.map Prod.fst := by
    dsimp only [bbsIsType1E] at ht1f
    rw [hdec] at ht1f
    simp only [ZMod.natCast_zmod_val, decide_eq_false_iff_not, not_or, not_not] at ht1f
    exact ht1f.2
  obtain ⟨j₀, _, hesj₀⟩ := (bbsTapeWord_queriedEs_iff es st hinv.2 eStar).mp hmemE
  refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
  simp only [bbsType2WinE, hdec, Option.elim_some, ZMod.natCast_zmod_val]
  rw [hmv, hfresh, hbv, ht1f, Bool.not_false, hesj₀, decide_eq_true rfl]
  simp only [Bool.true_and, decide_eq_true_eq]
  exact fun k hne => hesj₀ ▸ hInj.ne hne

private def bbsRedTrue6Equiv (q r : ℕ) :
    (BBSKeyTuple q r × ZMod q × (Fin r → ZMod q) × ZMod q) ≃ BBSMask6 q r :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _).symm).trans (bbsRedSplit6Equiv q r)

private theorem bbsRed_true_branch_fiber_eq (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax) (es : Fin qMax → ZMod (P.G₀.order d))
    (hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) :
    let q := P.G₀.order d
    let jStar : Fin (dyadicSize qMax) := Fin.castLE (lt_dyadicSize qMax).le j₀
    let fVal : ZMod q := ∏ k : Fin qMax, if k = j₀ then 1 else x + es k
    let hf : fVal ≠ 0 := prod_ite_one_ne_zero j₀ x es hGood
    ((PMF.uniformOfFintype (BBSMask6 q r)).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
      bbsRedRunGame P d r adversary x
        (bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es)) true =
    ∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ *
      ∑ b₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
        ∑ bs : Fin r → ZMod q, (↑(Fintype.card (Fin r → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ bg : ZMod q, (q : ℝ≥0∞)⁻¹ *
            let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w.1 w.2.1 bs w.2.2 es
            bbsRedTrueTermR P d r x env
              (adversary n (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2)))
              [] := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q jStar fVal hf
  let eAll := (bbsRedTrue6Equiv q r).trans (bbsRedFalseFiberEquiv q r fVal x hf)
  have hrel :
      ((PMF.uniformOfFintype (BBSMask6 q r)).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
        bbsRedRunGame P d r adversary x
          (bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es)) =
      (PMF.uniformOfFintype (BBSKeyTuple q r)).bind fun w =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b₀ =>
          (PMF.uniformOfFintype (Fin r → ZMod q)).bind fun bs =>
            (PMF.uniformOfFintype (ZMod q)).bind fun bg =>
              let env := bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w.1 w.2.1 bs w.2.2 es
              (ProbOracleComp.runWith
                (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
                (adversary n
                  (encProd P.G₀.encDesc encBits
                    (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map fun ((mW, sW), _) =>
                  bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW)) := by
    relabel_uniform ← eAll with p
    rcases p with ⟨w, b₀, bs, bg⟩
    obtain ⟨_, _, hpk⟩ := bbsRedEnv_true_params P r n d x j₀ bg b₀ w.1 w.2.1 bs w.2.2 es hGood
    dsimp only [bbsRedRunGame, eAll, bbsRedTrue6Equiv, bbsRedSplit6Equiv, bbsRedFalseFiberEquiv,
      Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.prodAssoc_symm_apply,
      Equiv.coe_fn_mk]
    change ((ProbOracleComp.runWith
        (fun req st => ProbComp.eval (bbsRedHandler P r
          (bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w.1 w.2.1 bs w.2.2 es) req st))
        (adversary n (encProd P.G₀.encDesc encBits
          (d, (bbsRedFiberEnv P r n d x true j₀.val hf bg b₀ w.1 w.2.1 bs w.2.2 es).pre.pkWord)))
        []).map Prod.fst).map _ = _
    rw [hpk, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)
  rw [hrel]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, ZMod.card]
  rfl

private theorem bbsRed_true_avg_type2_swap (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax) :
    let q := P.G₀.order d
    (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      ∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ *
        if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
          ((ProbOracleComp.runWith
            (bbsTapeFunctionOracle P n d r (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
            (adversary n
              (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map
            (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ (es j₀))) true
        else 0) =
    ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      ∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ *
        ∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
          if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
            ((ProbOracleComp.runWith
              (bbsTapeFunctionOracle P n d r (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x
                (Function.update es j₀ e₀))
              (adversary n
                (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map
              (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ e₀)) true
          else 0 := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  let term (w : BBSKeyTuple q r) (es : Fin qMax → ZMod q) : ℝ≥0∞ :=
    if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
      ((ProbOracleComp.runWith
          (bbsTapeFunctionOracle P n d r (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
          (adversary n (encProd P.G₀.encDesc encBits
            (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map
        (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ (es j₀))) true
    else 0
  have hwinEq : ∀ (w : BBSKeyTuple q r) (es : Fin qMax → ZMod q) (e₀ : ZMod q),
      bbsType2WinE P d x w.1 w.2.1 w.2.2 (Function.update es j₀ e₀) j₀ e₀ =
        bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ e₀ := fun w es e₀ => by
    ext ⟨⟨mW, sW⟩, st⟩
    simp only [bbsType2WinE]
    congr 1
    exact decide_eq_decide.mpr (forall₂_congr fun k hk => by simp [Function.update_of_ne hk])
  have htermUpd : ∀ (w : BBSKeyTuple q r) (es : Fin qMax → ZMod q) (e₀ : ZMod q),
      term w (Function.update es j₀ e₀) =
        if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
          ((ProbOracleComp.runWith
            (bbsTapeFunctionOracle P n d r (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x
              (Function.update es j₀ e₀))
            (adversary n (encProd P.G₀.encDesc encBits
              (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map
            (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ e₀)) true
        else 0 := fun w es e₀ => by
    have hge : (∀ k : Fin qMax, k ≠ j₀ → x + Function.update es j₀ e₀ k ≠ 0) ↔
        (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) :=
      forall₂_congr fun k hk => by simp [Function.update_of_ne hk]
    simp only [term, hge, Function.update_self, hwinEq]
  change (∑ es, _ * ∑ w, _ * term w es) = _
  rw [show (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      ∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ * term w es) =
      ∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ *
        ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ * term w es by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _]
  trans (∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ *
      ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
        ∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ * term w (Function.update es j₀ e₀))
  · refine Finset.sum_congr rfl fun w _ => congrArg _ ?_
    rw [uniform_pi_update_sum_eq j₀]
    simp only [ZMod.card]
  · simp_rw [htermUpd, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem bbsRed_true_avg_type2_j_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n
        (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w₀ w₁ x wi))).IsQueryBounded qMax)
    (x : ZMod (P.G₀.order d)) (j₀ : Fin qMax) :
    let q := P.G₀.order d
    let jStar : Fin (dyadicSize qMax) := Fin.castLE (lt_dyadicSize qMax).le j₀
    (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      ∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ *
        if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
          ((ProbOracleComp.runWith
            (bbsTapeFunctionOracle P n d r (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
            (adversary n
              (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map
            (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ (es j₀))) true
        else 0) ≤
      (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
        ((PMF.uniformOfFintype (BBSMask6 q r)).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
          bbsRedRunGame P d r adversary x
            (bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es)) true) +
      (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q jStar
  rw [bbsRed_true_avg_type2_swap P d r n qMax adversary x j₀]
  have hinner : ∀ es : Fin qMax → ZMod q,
      (∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ *
        ∑ e₀ : ZMod q, (q : ℝ≥0∞)⁻¹ *
          if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
            ((ProbOracleComp.runWith
              (bbsTapeFunctionOracle P n d r (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x
                (Function.update es j₀ e₀))
              (adversary n
                (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map
              (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ e₀)) true
          else 0) ≤
        ((PMF.uniformOfFintype (BBSMask6 q r)).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
          bbsRedRunGame P d r adversary x
            (bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es)) true +
        (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := fun es => by
    by_cases hGood : ∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0
    · rw [bbsRed_true_branch_fiber_eq P d r n qMax adversary x j₀ es hGood,
        ← uniform_sum_mul_const (α := BBSKeyTuple q r)
          (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)),
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ => by
        rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ zero_le
        by_cases hw₁ : w.2.1 ≠ 0
        · simp_rw [ite_eq_left_iff.mpr fun h => absurd (And.intro hw₁ hGood) h]
          exact bbsRed_true_type2_j_le P d r n qMax x j₀ w.1 w.2.1 w.2.2 es hGood hw₁
            (hQ w.1 w.2.1 x w.2.2) [] (by simp) (by simp) (by simp [bbsStateProj])
        · simp [hw₁]
    · simp [hGood]
  refine (Finset.sum_le_sum fun es _ => mul_le_mul_of_nonneg_left (hinner es) zero_le).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib]
  rw [uniform_sum_mul_const, uniform_sum_mul_const]

private theorem bbsRed_true_avg_type2_inner_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n
        (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w₀ w₁ x wi))).IsQueryBounded qMax)
    (x : ZMod (P.G₀.order d)) :
    let q := P.G₀.order d
    (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      ∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ *
        ∑ j₀ : Fin qMax, if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
          ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r
              (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
              (adversary n
                (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map
            (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ (es j₀))) true else 0) ≤
      (dyadicSize qMax : ℝ≥0∞) *
        (∑ jStar : Fin (dyadicSize qMax),
          (↑(Fintype.card (Fin (dyadicSize qMax))) : ℝ≥0∞)⁻¹ *
            ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
              ((PMF.uniformOfFintype (BBSMask6 q r)).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
                bbsRedRunGame P d r adversary x
                  (bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es)) true) +
        (qMax : ℝ≥0∞) * (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  intro q
  let g (w : BBSKeyTuple q r) (es : Fin qMax → ZMod q) (j₀ : Fin qMax) : ℝ≥0∞ :=
    if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
      ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r
          (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
          (adversary n
            (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map
        (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ (es j₀))) true else 0
  let fB (jStar : Fin (dyadicSize qMax)) : ℝ≥0∞ :=
    ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      ((PMF.uniformOfFintype (BBSMask6 q r)).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
        bbsRedRunGame P d r adversary x
          (bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es)) true
  have hcomm : (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
        ∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ *
          ∑ j₀ : Fin qMax, g w es j₀) =
      ∑ j₀ : Fin qMax, ∑ es : Fin qMax → ZMod q,
        (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
          ∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ * g w es j₀ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  change (∑ es, _ * ∑ w, _ * ∑ j₀, g w es j₀) ≤ _
  rw [hcomm]
  have hsum : (∑ j₀ : Fin qMax, ∑ es, _ * ∑ w, _ * g w es j₀) ≤
      (∑ j₀ : Fin qMax, fB (Fin.castLE (lt_dyadicSize qMax).le j₀)) +
        (qMax : ℝ≥0∞) * (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) :=
    (Finset.sum_le_sum fun j₀ _ =>
      bbsRed_true_avg_type2_j_le P d r n qMax adversary hQ x j₀).trans_eq
      (by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
  refine hsum.trans (add_le_add ?_ le_rfl)
  let ι : Fin qMax ↪ Fin (dyadicSize qMax) :=
    ⟨Fin.castLE (lt_dyadicSize qMax).le, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  calc (∑ j₀ : Fin qMax, fB (ι j₀))
      = ∑ jStar ∈ Finset.univ.image ι, fB jStar :=
        (Finset.sum_image fun _ _ _ _ h => ι.injective h).symm
    _ ≤ ∑ jStar : Fin (dyadicSize qMax), fB jStar :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
    _ = (dyadicSize qMax : ℝ≥0∞) *
          ∑ jStar : Fin (dyadicSize qMax), (↑(Fintype.card (Fin (dyadicSize qMax))) : ℝ≥0∞)⁻¹ *
            fB jStar := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun jStar _ => ?_
        rw [Fintype.card_fin, ← mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (dyadicSize_pos qMax).ne')
            (ENNReal.natCast_ne_top _), one_mul]

private theorem bbsRed_true_branch_sum_eq (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger) :
    let q := P.G₀.order d
    (bbsQsdhIdealVecBranch P r n d qMax adversary true) true =
      ∑ x : ZMod q, (q : ℝ≥0∞)⁻¹ * ∑ jStar : Fin (dyadicSize qMax),
        (↑(Fintype.card (Fin (dyadicSize qMax))) : ℝ≥0∞)⁻¹ *
          ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
            ((PMF.uniformOfFintype (BBSMask6 q r)).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
              bbsRedRunGame P d r adversary x
                (bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es)) true := by
  intro q
  rw [bbsQsdhIdealVecBranch_eq_es_bind]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype, ZMod.card]
  rfl

private theorem bbsRed_true_pt_win_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n
        (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w₀ w₁ x wi))).IsQueryBounded qMax)
    (x : ZMod (P.G₀.order d)) (es : Fin qMax → ZMod (P.G₀.order d))
    (w : BBSKeyTuple (P.G₀.order d) r) :
    let q := P.G₀.order d
    ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r
        (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
        (adversary n
          (encProd P.G₀.encDesc encBits
            (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map fun ((mW, sW), st) =>
      isMsgVector q r mW && !((st.map Prod.snd).contains mW) &&
        bbsVectorVerify P d r (bbsRedKeyPK P d w.1 w.2.1 x w.2.2) mW sW &&
        (bbsIsType1E q x sW (st.map Prod.fst) == false)) true ≤
      (∑ j₀ : Fin qMax, if w.2.1 ≠ 0 ∧ (∀ k : Fin qMax, k ≠ j₀ → x + es k ≠ 0) then
          ((ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r
              (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
              (adversary n
                (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map
            (bbsType2WinE P d x w.1 w.2.1 w.2.2 es j₀ (es j₀))) true else 0) +
        (if w.2.1 = 0 then (1 : ℝ≥0∞) else 0) +
        (if ∀ j : Fin qMax, x + es j ≠ 0 then (0 : ℝ≥0∞) else 1) +
        (if Function.Injective es then (0 : ℝ≥0∞) else 1) := by
  intro q
  by_cases hw1 : w.2.1 = 0
  · rw [ite_eq_left hw1]
    exact (PMF.coe_le_one _ true).trans (le_add_self.trans (le_self_add.trans le_self_add))
  · by_cases hbg : ∀ j : Fin qMax, x + es j ≠ 0
    · by_cases hinj : Function.Injective es
      · refine (bbsRed_true_type2_pt_split P d r n qMax adversary hQ x w.1 w.2.1 w.2.2 es
          hinj).trans ?_
        rw [ite_eq_right hw1, ite_eq_left hbg, ite_eq_left hinj, add_zero, add_zero, add_zero]
        exact Finset.sum_le_sum fun j₀ _ => by rw [ite_eq_left ⟨hw1, fun k _ => hbg k⟩]
      · rw [ite_eq_right hinj]; exact (PMF.coe_le_one _ true).trans le_add_self
    · rw [ite_eq_right hbg]
      exact (PMF.coe_le_one _ true).trans (le_add_self.trans le_self_add)

private theorem bbsRed_true_avg_type2_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (w₀ w₁ x : ZMod (P.G₀.order d)) (wi : Fin r → ZMod (P.G₀.order d)),
      (adversary n
        (encProd P.G₀.encDesc encBits (d, bbsRedKeyPK P d w₀ w₁ x wi))).IsQueryBounded qMax) :
    let q := P.G₀.order d
    (bbsUniformWordGameType P d r adversary n false) true ≤
      (dyadicSize qMax : ℝ≥0∞) * (bbsQsdhIdealVecBranch P r n d qMax adversary true) true +
        (((qMax * qMax + 3 * qMax + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ +
          (qMax : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  rw [bbsRed_evalType_pmf_eq P d r n qMax adversary hQ false]
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  let errConst : ℝ≥0∞ := (qMax : ℝ≥0∞) * (2 * (q : ℝ≥0∞)⁻¹ + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞))
  let badGoodInner (x : ZMod q) : ℝ≥0∞ :=
    ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      if ∀ j : Fin qMax, x + es j ≠ 0 then (0 : ℝ≥0∞) else 1
  let esInjInner : ℝ≥0∞ :=
    ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
      if Function.Injective es then (0 : ℝ≥0∞) else 1
  let branchInner (x : ZMod q) : ℝ≥0∞ :=
    ∑ jStar : Fin (dyadicSize qMax), (↑(Fintype.card (Fin (dyadicSize qMax))) : ℝ≥0∞)⁻¹ *
      ∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
        ((PMF.uniformOfFintype (BBSMask6 q r)).bind fun (bg, gg, b₀, g₀Exp, bs, gs) =>
          bbsRedRunGame P d r adversary x
            (bbsRedEnvOfVecs P r n d qMax x true jStar.val bg gg b₀ g₀Exp bs gs es)) true
  have houter : ∀ x : ZMod q,
      (∑ es : Fin qMax → ZMod q, (↑(Fintype.card (Fin qMax → ZMod q)) : ℝ≥0∞)⁻¹ *
        ∑ w : BBSKeyTuple q r, (↑(Fintype.card (BBSKeyTuple q r)) : ℝ≥0∞)⁻¹ *
          ((ProbOracleComp.runWith
              (bbsTapeFunctionOracle P n d r (bbsRedKeyParams P d w.1 w.2.1 w.2.2) x es)
              (adversary n (encProd P.G₀.encDesc encBits
                (d, bbsRedKeyPK P d w.1 w.2.1 x w.2.2))) []).map fun ((mW, sW), st) =>
            isMsgVector q r mW && !((st.map Prod.snd).contains mW) &&
              bbsVectorVerify P d r (bbsRedKeyPK P d w.1 w.2.1 x w.2.2) mW sW &&
              (bbsIsType1E q x sW (st.map Prod.fst) == false)) true) ≤
      (dyadicSize qMax : ℝ≥0∞) * branchInner x + errConst + (q : ℝ≥0∞)⁻¹ +
        badGoodInner x + esInjInner := fun x => by
    refine (Finset.sum_le_sum fun es _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (bbsRed_true_pt_win_le P d r n qMax adversary hQ x es w) zero_le) zero_le).trans ?_
    simp only [mul_add, Finset.sum_add_distrib]
    refine add_le_add (add_le_add (add_le_add
      (bbsRed_true_avg_type2_inner_le P d r n qMax adversary hQ x) ?_) ?_) ?_
    · rw [uniform_sum_mul_const, bbsRed_true_w1Zero_prob_eq]
    · exact le_of_eq (Finset.sum_congr rfl fun es _ => congrArg _ (uniform_sum_mul_const _))
    · exact le_of_eq (Finset.sum_congr rfl fun es _ => congrArg _ (uniform_sum_mul_const _))
  refine (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (houter x) zero_le).trans ?_
  simp only [mul_add, Finset.sum_add_distrib]
  rw [uniform_sum_mul_const, uniform_sum_mul_const, uniform_sum_mul_const]
  have hbr : (∑ x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ *
        ((dyadicSize qMax : ℝ≥0∞) * branchInner x)) =
      (dyadicSize qMax : ℝ≥0∞) * (bbsQsdhIdealVecBranch P r n d qMax adversary true) true := by
    rw [bbsRed_true_branch_sum_eq P d r n qMax adversary, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [ZMod.card, mul_left_comm]
  have hbg : (∑ x : ZMod q, (↑(Fintype.card (ZMod q)) : ℝ≥0∞)⁻¹ * badGoodInner x) ≤
      (qMax : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ :=
    uniform_sum_mul_le _ _ fun x => bbsRed_badGood_avg_es_le qMax x
  have hinjInner : esInjInner ≤ ((qMax * qMax : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
    have hmeas : esInjInner =
        (PMF.uniformOfFintype (Fin qMax → ZMod q)).toOuterMeasure
          {es : Fin qMax → ZMod q | ¬ Function.Injective es} := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun es _ => ?_
      by_cases h : Function.Injective es <;>
        simp [PMF.uniformOfFintype_apply, h]
    have hle := Probability.PMF.toOuterMeasure_not_injective_uniformOfFintype_le (Fin qMax) (ZMod q)
    simp only [Fintype.card_fin, ZMod.card, div_eq_mul_inv] at hle
    have hch : qMax.choose 2 ≤ qMax * qMax := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left qMax (Nat.sub_le _ _))
    exact hmeas ▸ hle.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hch) zero_le)
  rw [hbr]
  refine (add_le_add (add_le_add le_rfl hbg) hinjInner).trans_eq ?_
  dsimp only [errConst]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

private theorem bbsVectorEufCmaFixed_apply_true_le (P : DecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d) (x : ZMod (P.G₀.order d)),
      (adversary n (encProd P.G₀.encDesc encBits (d, encPKPayloadWord ⟨⟨P.G₀.encode d g₀,
        P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩,
        P.G₁.encode d (x • P.G₁.generator d)⟩))).IsQueryBounded qMax) :
    let q := P.G₀.order d
    (bbsVectorEufCmaFixed P d r adversary n) true ≤
      ((4 * qMax + 6 : ℕ) : ℝ≥0∞) *
        (qsdhExperimentAt P.toPairingGroupFamily d qMax (bbsToQSDHAdversary P r adversary) n) true +
      ((qMax * qMax + 6 * qMax + 2 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ +
      ((((2 * qMax + r + 3 + (4 * qMax + 6) * (qMax + 2 * r + 4) : ℕ) : ℝ≥0) /
        2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q
  have hpow0 : ((2 : ℝ≥0) ^ n) ≠ 0 := pow_ne_zero n two_ne_zero
  have hq0 : (q : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hprime.elim.ne_zero
  have hdiv2 : ∀ k : ℕ, (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      (k : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := fun k => by
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, mul_one_div]
  have hgame1 : (bbsVectorEufCmaFixed P d r adversary n) true ≤
      (bbsUniformWordGame P d r adversary n) true +
        (((r + 3 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) +
          (qMax : ℝ≥0∞) * (((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + (q : ℝ≥0∞)⁻¹)) := by
    have h := (Game.apply_true_le_of_advantage_le (Game.closeTo_iff_advantage_le.mp
      (bbsVectorEufCmaFixed_closeTo_uniform P n d r qMax adversary hQ))).2
    refine h.trans_eq (congrArg _ ?_)
    simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast, hdiv2, one_div,
      ENNReal.coe_inv hq0, q]
  have hgame2 : (bbsQsdhIdealVecGame P r n d qMax adversary) true ≤
      (qsdhExperimentAt P.toPairingGroupFamily d qMax (bbsToQSDHAdversary P r adversary) n) true +
        ((qMax + 2 * r + 4 : ℕ) : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    have h := (Game.apply_true_le_of_advantage_le (Game.closeTo_iff_advantage_le.mp
      (bbsQsdhExp_closeTo_vecGame P r n d qMax adversary))).1
    rwa [hdiv2] at h
  have hsplit := bbsUniformWordGame_apply_true_le_type1_add_type2 P d r adversary n
  have ht1 := bbsRed_false_avg_type1_le P d r n qMax adversary fun w₀ w₁ x wi => hQ _ _ _ x
  have ht2 := bbsRed_true_avg_type2_le P d r n qMax adversary fun w₀ w₁ x wi => hQ _ _ _ x
  have htwo := qsdhIdealVecGame_two_mul_apply_true P r n d qMax adversary
  have hbr1 : (bbsQsdhIdealVecBranch P r n d qMax adversary false) true ≤
      2 * (bbsQsdhIdealVecGame P r n d qMax adversary) true := le_self_add.trans_eq htwo.symm
  have hbr2 : (bbsQsdhIdealVecBranch P r n d qMax adversary true) true ≤
      2 * (bbsQsdhIdealVecGame P r n d qMax adversary) true := le_add_self.trans_eq htwo.symm
  have hdy : (dyadicSize qMax : ℝ≥0∞) ≤ ((2 * (qMax + 1) : ℕ) : ℝ≥0∞) :=
    Nat.cast_le.mpr (dyadicSize_le qMax)
  have hmul : (dyadicSize qMax : ℝ≥0∞) *
      (bbsQsdhIdealVecBranch P r n d qMax adversary true) true ≤
      ((4 * qMax + 4 : ℕ) : ℝ≥0∞) * (bbsQsdhIdealVecGame P r n d qMax adversary) true :=
    (mul_le_mul hdy hbr2 zero_le zero_le).trans_eq (by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring)
  have hcomb : (bbsUniformWordGame P d r adversary n) true ≤
      ((4 * qMax + 6 : ℕ) : ℝ≥0∞) * (bbsQsdhIdealVecGame P r n d qMax adversary) true +
        (((2 * qMax + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ +
          (((qMax * qMax + 3 * qMax + 1 : ℕ) : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ +
            (qMax : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞))) :=
    (hsplit.trans (add_le_add (ht1.trans (add_le_add hbr1 le_rfl))
      (ht2.trans (add_le_add hmul le_rfl)))).trans_eq (by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring)
  have hmul2 := mul_le_mul_of_nonneg_left hgame2
    (zero_le : (0 : ℝ≥0∞) ≤ ((4 * qMax + 6 : ℕ) : ℝ≥0∞))
  refine (hgame1.trans (add_le_add (hcomb.trans (add_le_add hmul2 le_rfl)) le_rfl)).trans_eq ?_
  rw [hdiv2]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- Concrete per-security-parameter probability bound for fixed-arity vector BBS+ EUF-CMA
against any query-bounded forger (`qMax` signing-oracle queries on every supported group and valid
public key): the win probability reduces to `(4 * qMax + 6)` times the `(qMax + 1)`-SDH experiment
with the extracted reduction `bbsToQSDHAdversary`, plus the explicit guess-order and `2⁻ⁿ` slack
terms. -/
theorem bbsVectorEufCma_mass_le (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : ∀ d ∈ (setup n).support, ∀ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
      (x : ZMod (P.G₀.order d)),
      (adversary n (encProd P.G₀.encDesc encBits (d, encPKPayloadWord ⟨⟨P.G₀.encode d g₀,
        P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩,
        P.G₁.encode d (x • P.G₁.generator d)⟩))).IsQueryBounded qMax) :
    let red := bbsToQSDHAdversary P r adversary
    (bbsVectorEufCmaGame P setup r adversary n) true ≤
      ((4 * qMax + 6 : ℕ) : ℝ≥0∞) *
        (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => qMax + 1) setup red n) true +
      ((qMax * qMax + 6 * qMax + 2 : ℕ) : ℝ≥0∞) *
        (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
          (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) true +
      ((((2 * qMax + r + 3 + (4 * qMax + 6) * (qMax + 2 * r + 4) : ℕ) : ℝ≥0) /
        2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  intro red
  have hconst (c : ℝ≥0∞) : c = ∑' d : P.G₀.Desc, setup n d * c := by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [BonehBoyenSig.qsdhGame_qsdhGuessGen_apply_true, bbsVectorEufCmaGame,
    BonehBoyenSig.qsdhGame]
  simp only [PMF.monad_bind_eq_bind]
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    hconst ((((2 * qMax + r + 3 + (4 * qMax + 6) * (qMax + 2 * r + 4) : ℕ) : ℝ≥0) /
      2 ^ n : ℝ≥0) : ℝ≥0∞), ← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun d => ?_
  by_cases hd : d ∈ (setup n).support
  · have henn := bbsVectorEufCmaFixed_apply_true_le P d r n qMax adversary (hQ d hd)
    have hqeq : qsdhExperimentAt P.toPairingGroupFamily d qMax red n =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun x =>
          (ProbComp.eval (red n ⟨d, P.G₀.powerTable d (qMax + 1) x,
            P.G₁.encode d (x • P.G₁.generator d)⟩)).bind
            fun (c, σWord) => PMF.pure (decide (x + (c : ZMod (P.G₀.order d)) ≠ 0 ∧
              σWord = P.G₀.encode d ((x + (c : ZMod (P.G₀.order d)))⁻¹ •
                P.G₀.generator d)))) := by
      simp [qsdhExperimentAt, BonehBoyenSig.qsdhGame, PMF.monad_bind_eq_bind,
        PMF.monad_pure_eq_pure, PMF.pure_bind]
    dsimp only at henn
    rw [hqeq] at henn
    refine (mul_le_mul_of_nonneg_left henn zero_le).trans_eq ?_
    simp only [mul_add, mul_left_comm (setup n d), PMF.monad_pure_eq_pure]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hd]

/-- Fixed-arity word-level adaptive EUF-CMA security of vector BBS+ signatures under the
library-novel predicate `BonehBoyenSig.QSDHHard` (the reduction and polynomial bounds depend on
the fixed message-vector arity `r`, so uniformity over `r` is not claimed here): against any
uniform oracle-PPT word forger `adversary` receiving `(d, pk)` and querying the vector signing
oracle over `(ZMod (P.G₀.order d)) ^ r`, for any setup distribution `setup` with polynomially
bounded group descriptions, the probability of a valid forgery on an unqueried message vector is
negligible. -/
theorem bbsVectorEufCma_of_qsdhHard (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (r : ℕ)
    (hdescBound : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n)
    (hHard : BonehBoyenSig.QSDHHard P.toPairingGroupFamily setup)
    (adversary : Forger) (hadv : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible fun n => Game.succProbability (bbsVectorEufCmaGame P setup r adversary n) := by
  obtain ⟨c₀, d₀, hbound₀⟩ := P.G₀.exists_length_encode_le
  obtain ⟨c₁, d₁, hbound₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨cq, dq, hqb⟩ := hadv.query_bounds
  obtain ⟨upper, hupperPoly, hupper⟩ := hdescBound
  let polyQ : ℕ → ℕ := fun n => cq * (n + bbsPKUpper c₀ c₁ d₀ d₁ r (upper n) + 2) ^ dq
  have _hpkPoly : PolynomiallyBounded fun n => bbsPKUpper c₀ c₁ d₀ d₁ r (upper n) := by
    dsimp only [bbsPKUpper]; fun_prop
  have _hpolyQ : PolynomiallyBounded polyQ := by fun_prop
  let red := bbsToQSDHAdversary P r adversary
  have hredNeg : Negligible fun n =>
      Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily
        (fun n => polyQ n + 1) setup red n) :=
    hHard (fun n => polyQ n + 1) (by fun_prop) red
      (isPPT_bbsToQSDHAdversary P r adversary hadv)
  have hguessNeg : Negligible fun n =>
      Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
        (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) :=
    hHard (fun _ => 0) (by fun_prop) (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily)
      (BonehBoyenSig.isPPT_qsdhGuessGen P.toPairingGroupFamily)
  have hle : ∀ n, (Game.succProbability (bbsVectorEufCmaGame P setup r adversary n) : ℝ) ≤
      ((4 * polyQ n + 6 : ℕ) : ℝ) *
        (Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily
          (fun n => polyQ n + 1) setup red n) : ℝ) +
      ((polyQ n * polyQ n + 6 * polyQ n + 2 : ℕ) : ℝ) *
        (Game.succProbability (BonehBoyenSig.qsdhGame P.toPairingGroupFamily (fun _ => 0) setup
          (BonehBoyenSig.qsdhGuessGen P.toPairingGroupFamily) n) : ℝ) +
      ((2 * polyQ n + r + 3 + (4 * polyQ n + 6) * (polyQ n + 2 * r + 4) : ℕ) : ℝ) / 2 ^ n := by
    intro n
    have hQ : ∀ d ∈ (setup n).support, ∀ (g₀ h₀ : P.G₀.Carrier d) (h : Fin r → P.G₀.Carrier d)
        (x : ZMod (P.G₀.order d)),
        (adversary n (encProd P.G₀.encDesc encBits (d, encPKPayloadWord ⟨⟨P.G₀.encode d g₀,
          P.G₀.encode d h₀, List.ofFn fun i => P.G₀.encode d (h i)⟩,
          P.G₁.encode d (x • P.G₁.generator d)⟩))).IsQueryBounded (polyQ n) := by
      intro d hd g₀ h₀ h x
      have hlen := bbsPKWord_length_le P.toPairingGroupFamily d (hbound₀ d) (hbound₁ d) r
        g₀ h₀ h (x • P.G₁.generator d)
      have hdesc := hupper n d hd
      have hup : bbsPKUpper c₀ c₁ d₀ d₁ r (P.G₀.encDesc d).length ≤
          bbsPKUpper c₀ c₁ d₀ d₁ r (upper n) := by
        dsimp only [bbsPKUpper]
        gcongr
      exact ((hqb n _).1).mono (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq))
    have hcoe := bbsVectorEufCma_mass_le P setup r n (polyQ n) adversary hQ
    simp only [← Game.coe_succProbability_ennreal] at hcoe
    ennreal_to_real at hcoe
    exact_mod_cast hcoe
  negligible using hle

end Cslib.Crypto.BBSPlusSig
