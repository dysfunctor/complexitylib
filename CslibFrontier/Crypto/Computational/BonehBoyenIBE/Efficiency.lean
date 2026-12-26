/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenIBE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Efficiency of the Boneh-Boyen `BB₁` word scheme and selective-identity reduction

This module proves polynomial-time and uniform strict PPT certificates for the word-level `BB₁`
scheme operations (`bb1Valid`, `setup`, `keyGen`, `encrypt`, `decrypt`) over a
`BiDecodablePairingGroupFamily` with a strict descriptor decoder `decDesc`, and for the Decision
BDH distinguisher `bb1SelectiveToDBDH` of the selective-identity security reduction
([BonehBoyen2004]; [BonehShoup2023], Section 15.6).

The simulated oracle answers each key query with one `sampleExp` draw and a fixed number of encoded
group operations, so its replies are polynomially bounded in the simulator data and the query; it
logs every queried word, adding storage linear in the query. These are the local bounds required by
efficient stateful oracle substitution (`Cslib.Probability.IsOraclePPTOn.run_interpret_preprocess`).

## Main results

* `computableInPolyTime_isCanonicalIdWord`: canonical identity words are decidable in polynomial
  time.
* `computableInPolyTime_bb1Valid`: challenge admissibility `bb1Valid` is decidable in polynomial
  time.
* `isPPTOn_bb1WordIBE_setup`, `isPPTOn_bb1WordIBE_keyGen`, `isPPTOn_bb1WordIBE_encrypt`,
  `computableInPolyTime_bb1WordDecrypt`, `computableInPolyTime_bb1WordIBE_decrypt`: uniform
  strict PPT and polynomial-time certificates for the `bb1WordIBE` scheme algorithms.
* `isPPT_bb1SelectiveToDBDH`: the Decision BDH reduction of `BB₁` is uniform strict PPT.

## References

* [D. Boneh, X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004][BonehBoyen2004].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.6.1–15.6.2.
-/

public section

namespace Cslib.Crypto.BonehBoyenIBE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped PairingGroupFamily Encryption

/-- Canonical identity words are decidable in polynomial time. -/
theorem computableInPolyTime_isCanonicalIdWord :
    ComputableInPolyTime (fun p : ℕ × List Bool => isCanonicalIdWord p.1 p.2)
      (encProd encNat encBits) encBool := by
  polytime [isCanonicalIdWord]

@[local fun_prop]
private theorem computableInPolyTime_isCanonicalIdWord_fun {γ : Type} {encIn : γ ↪ List Bool}
    {q : γ → ℕ} {w : γ → List Bool} (hq : ComputableInPolyTime q encIn encNat)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => isCanonicalIdWord (q a) (w a)) encIn encBool :=
  computableInPolyTime_isCanonicalIdWord.comp (hq.prod hw)

/-! ### Scheme algorithm efficiency -/

section SchemeEfficiency

attribute [local fun_prop] PairingGroupFamily.computableInPolyTime_pairEncoded

private theorem bb1MPKWord_eq_smul (P : PairingGroupFamily) (d : P.G₀.Desc) (a b δ : ℕ) :
    bb1MPKWord P d a b δ =
      encBB1MPK P (d,
        P.G₁.smul (d, a, P.G₁.encode d (P.G₁.generator d)),
        P.G₁.smul (d, δ, P.G₁.encode d (P.G₁.generator d)),
        P.GT.smul (d, a * b, P.GT.encode d (P.GT.generator d))) := by
  simp only [bb1MPKWord, bb1MPKOf, P.G₁.smul_encode, P.GT.smul_encode, Nat.cast_mul]

private theorem computableInPolyTime_bb1MPKWord (P : PairingGroupFamily) :
    ComputableInPolyTime (fun p : P.G₀.Desc × ℕ × ℕ × ℕ => bb1MPKWord P p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd P.G₀.encDesc (encProd encNat (encProd encNat encNat))) encBits := by
  refine (by realize_ppt : ComputableInPolyTime
    (fun p : P.G₀.Desc × ℕ × ℕ × ℕ =>
      (p.1, P.G₁.smul (p.1, p.2.1, P.G₁.encode p.1 (P.G₁.generator p.1)),
        P.G₁.smul (p.1, p.2.2.2, P.G₁.encode p.1 (P.G₁.generator p.1)),
        P.GT.smul (p.1, p.2.1 * p.2.2.1, P.GT.encode p.1 (P.GT.generator p.1))))
    (encProd P.G₀.encDesc (encProd encNat (encProd encNat encNat)))
    (encBB1MPK P)).encoding_comp.of_enc_eq fun ⟨d, a, b, δ⟩ => by
      simp only [encBits_apply, bb1MPKWord_eq_smul]

private theorem bb1SKWord_eq_smul (P : PairingGroupFamily) (d : P.G₀.Desc) (a b δ id r : ℕ) :
    bb1SKWord P d a b δ id r =
      encBB1SK P (d,
        P.G₀.smul (d, a * b + r * (id * a + δ), P.G₀.encode d (P.G₀.generator d)),
        P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d))) := by
  simp only [bb1SKWord, bb1SecretKey, P.G₀.smul_encode, Nat.cast_add, Nat.cast_mul]

private theorem computableInPolyTime_bb1SKWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × ℕ × ℕ × ℕ × ℕ =>
        bb1SKWord P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd P.G₀.encDesc
        (encProd encNat (encProd encNat (encProd encNat (encProd encNat encNat)))))
      encBits := by
  refine (by realize_ppt : ComputableInPolyTime
    (fun p : P.G₀.Desc × ℕ × ℕ × ℕ × ℕ × ℕ =>
      (p.1, P.G₀.smul (p.1, p.2.1 * p.2.2.1 + p.2.2.2.2.2 * (p.2.2.2.2.1 * p.2.1 + p.2.2.2.1),
          P.G₀.encode p.1 (P.G₀.generator p.1)),
        P.G₀.smul (p.1, p.2.2.2.2.2, P.G₀.encode p.1 (P.G₀.generator p.1))))
    (encProd P.G₀.encDesc
      (encProd encNat (encProd encNat (encProd encNat (encProd encNat encNat)))))
    (encBB1SK P)).encoding_comp.of_enc_eq fun ⟨d, a, b, δ, id, r⟩ => by
      simp only [encBits_apply, bb1SKWord_eq_smul]

/-- Challenge admissibility `bb1Valid` is computable in polynomial time whenever `isElemT` is
computable in polynomial time. -/
theorem computableInPolyTime_bb1Valid (P : PairingGroupFamily)
    (decDesc : PartialDecoder P.G₀.encDesc) {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) =>
        bb1Valid P decDesc isElemT p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encBits
        (encProd (encProd encBits encBits) (encProd encBits encBits)))) encBool := by
  have _ := (decBB1MPK P decDesc).computable
  realize_ppt [bb1Valid]

/-- Setup of `bb1WordIBE` is uniform strict PPT whenever the group generator `gen` is uniform
strict PPT. -/
theorem isPPTOn_bb1WordIBE_setup (P : BiDecodablePairingGroupFamily)
    (decDesc : PartialDecoder P.G₀.encDesc) (isElemT : P.G₀.Desc × List Bool → Bool)
    {gen : ℕ → ProbComp P.G₀.Desc} (hgen : IsPPTOn encUnary P.G₀.encDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits)
      (fun n => (bb1WordIBE P decDesc isElemT gen n).setup) := by
  have _ : ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × ℕ × ℕ =>
        bb1MPKWord P.toPairingGroupFamily p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd P.G₀.encDesc (encProd encNat (encProd encNat encNat))) encBits :=
    computableInPolyTime_bb1MPKWord P.toPairingGroupFamily
  have _ : ComputableInPolyTime (encBB1MSK P.toPairingGroupFamily)
      (encProd P.G₀.encDesc (encProd encNat (encProd encNat encNat))) encBits :=
    ComputableInPolyTime.id'.encoding_comp
  realize_ppt [bb1WordIBE]

/-- Key generation of `bb1WordIBE` is uniform strict PPT. -/
theorem isPPTOn_bb1WordIBE_keyGen (P : BiDecodablePairingGroupFamily)
    (decDesc : PartialDecoder P.G₀.encDesc) (isElemT : P.G₀.Desc × List Bool → Bool)
    (gen : ℕ → ProbComp P.G₀.Desc) :
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun p : ℕ × List Bool × List Bool =>
        (bb1WordIBE P decDesc isElemT gen p.1).keyGen p.2.1 p.2.2) := by
  have _ := (decBB1MSK P.toPairingGroupFamily decDesc).computable
  have _ := computableInPolyTime_bb1SKWord P.toPairingGroupFamily
  realize_ppt [bb1WordIBE]

/-- Encryption of `bb1WordIBE` is uniform strict PPT whenever `isElemT` is computable in
polynomial time. -/
theorem isPPTOn_bb1WordIBE_encrypt (P : BiDecodablePairingGroupFamily)
    (decDesc : PartialDecoder P.G₀.encDesc) {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (gen : ℕ → ProbComp P.G₀.Desc) :
    IsPPTOn (encProd encUnary (encProd encBits (encProd encBits encBits))) encBits
      (fun p : ℕ × List Bool × List Bool × List Bool =>
        (bb1WordIBE P decDesc isElemT gen p.1).encrypt p.2.1 p.2.2.1 p.2.2.2) := by
  have _ := (decBB1MPK P.toPairingGroupFamily decDesc).computable
  have _ : ComputableInPolyTime encBB1CT (encProd encBits (encProd encBits encBits)) encBits :=
    ComputableInPolyTime.id'.encoding_comp
  realize_ppt [bb1WordIBE, bb1EncryptWord]

/-- Computable word-level decryption `bb1WordDecrypt` runs in polynomial time whenever `isElemT` is
computable in polynomial time. -/
theorem computableInPolyTime_bb1WordDecrypt (P : BiDecodablePairingGroupFamily)
    (decDesc : PartialDecoder P.G₀.encDesc) {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => bb1WordDecrypt P decDesc isElemT p.1 p.2)
      (encProd encBits encBits) (encSilentOption encBits) := by
  have _ := (decBB1SK P.toPairingGroupFamily decDesc).computable
  have _ := decBB1CT.computable
  realize_ppt [bb1WordDecrypt, bb1DecryptWord]

/-- Decryption of `bb1WordIBE` runs in polynomial time uniformly in `(n, sk, ct)` whenever `isElemT`
is computable in polynomial time. -/
theorem computableInPolyTime_bb1WordIBE_decrypt (P : BiDecodablePairingGroupFamily)
    (decDesc : PartialDecoder P.G₀.encDesc) {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (gen : ℕ → ProbComp P.G₀.Desc) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (bb1WordIBE P decDesc isElemT gen p.1).decrypt p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) (encSilentOption encBits) :=
  (computableInPolyTime_bb1WordDecrypt P decDesc hT).comp ComputableInPolyTime.id'.snd'

end SchemeEfficiency

/-! ### Reduction efficiency -/

variable (P : PairingGroupFamily)

private noncomputable def bb1SimReply (c : BB1SimCaller P) (w : List Bool) : ProbComp (List Bool) :=
  if isCanonicalIdWord (P.G₀.order c.groupParameters) w && !(w == c.target) then
    (fun r => bb1SimKeyWord P c w r) <$> P.G₀.sampleExp c.secParam c.groupParameters
  else pure []

private theorem bb1SimHandler_eq (c : BB1SimCaller P) (request : Unit × List Bool)
    (log : List (List Bool)) :
    bb1SimHandler P c request log =
      (fun r => (r, request.2 :: log)) <$> bb1SimReply P c request.2 := by
  unfold bb1SimHandler bb1SimReply
  split_ifs <;> simp

private theorem computableInPolyTime_bb1SimBase :
    ComputableInPolyTime (fun p : BB1SimCaller P × List Bool => bb1SimBase P p.1 p.2)
      (encProd (encBB1SimCaller P) encBits) encBits := by
  have _ : ComputableInPolyTime
      (fun p : BB1SimCaller P × List Bool =>
        bb1DiffNat (P.G₀.order p.1.groupParameters) p.2 p.1.target)
      (encProd (encBB1SimCaller P) encBits) encNat := by
    realize_ppt [bb1DiffNat]
  realize_ppt [bb1SimBase]

private theorem computableInPolyTime_bb1SimKeyWord :
    ComputableInPolyTime (fun p : BB1SimCaller P × List Bool × ℕ => bb1SimKeyWord P p.1 p.2.1 p.2.2)
      (encProd (encBB1SimCaller P) (encProd encBits encNat)) encBits := by
  have _ : ComputableInPolyTime
      (fun p : BB1SimCaller P × List Bool × ℕ => bb1SimBase P p.1 p.2.1)
      (encProd (encBB1SimCaller P) (encProd encBits encNat)) encBits :=
    (computableInPolyTime_bb1SimBase P).comp
      (ComputableInPolyTime.id'.fst'.prod ComputableInPolyTime.id'.snd'.fst')
  have _ : ComputableInPolyTime
      (fun p : BB1SimCaller P × List Bool × ℕ =>
        bb1InvNat (P.G₀.order p.1.groupParameters) p.2.1 p.1.target)
      (encProd (encBB1SimCaller P) (encProd encBits encNat)) encNat := by
    unfold bb1InvNat
    exact PrimeOrderGroupFamily.computableInPolyTime_extractNat
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  dsimp only [bb1SimKeyWord]
  exact (by realize_ppt : ComputableInPolyTime _ _ (encBB1SK P)).encoding_comp

private theorem isPPTOn_bb1SimReply :
    IsPPTOn (encProd (encBB1SimCaller P) encBits) encBits
      (fun p : BB1SimCaller P × List Bool => bb1SimReply P p.1 p.2) := by
  have _ := computableInPolyTime_bb1SimBase P
  have _ := computableInPolyTime_bb1SimKeyWord P
  realize_ppt [bb1SimReply]

@[local fun_prop]
private theorem isPPTOn_run_bb1SimHandler {β γ : Type} {encIn : γ ↪ List Bool}
    {output : β ↪ List Bool} {program : ℕ → List Bool → List Bool → FunctionOracleComp Unit β}
    (hprogram : IsOraclePPTOn (encProd encUnary (encProd encBits encBits)) output
      (fun p => program p.1 p.2.1 p.2.2))
    {caller : γ → BB1SimCaller P} {st word : γ → List Bool} {initLog : γ → List (List Bool)}
    (hcaller : ComputableInPolyTime caller encIn (encBB1SimCaller P))
    (hst : ComputableInPolyTime st encIn encBits)
    (hword : ComputableInPolyTime word encIn encBits)
    (hlog : ComputableInPolyTime initLog encIn (encList encBits)) :
    IsPPTOn encIn (encProd output (encList encBits))
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (bb1SimHandler P (caller a)))
        (program (caller a).secParam (st a) (word a))).run (initLog a)) := by
  obtain ⟨cR, dR, hR⟩ := (isPPTOn_bb1SimReply P).length_le
  let resources (a : γ) (w : List Bool) : ℕ :=
    cR * ((encProd (encBB1SimCaller P) encBits (caller a, w)).length + 1) ^ dR + 2 * w.length + 2
  have _ := isPPTOn_bb1SimReply P
  have hhandler : IsPPTOn (encHandlerCall encIn (encFinEnum Unit) (encList encBits))
      (encProd encBits (encList encBits))
      (fun x => bb1SimHandler P (caller x.1) x.2.1 x.2.2) :=
    ((by realize_ppt [encHandlerCall] :
      IsPPTOn (encHandlerCall encIn (encFinEnum Unit) (encList encBits))
        (encProd encBits (encList encBits))
        fun x => (fun r => (r, x.2.1.2 :: x.2.2)) <$> bb1SimReply P (caller x.1) x.2.1.2).congr
      fun x => by rw [bb1SimHandler_eq])
  have hrun := hprogram.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
    (prepare := fun a => ((caller a).secParam, st a, word a))
    (handler := fun a => bb1SimHandler P (caller a))
    (initial := initLog) (resources := resources)
    (by realize_ppt) hhandler hlog
    (fun _ _ => True) (fun _ => trivial) (by realize_ppt [resources])
  refine hrun fun a req log _ res hres => ?_
  rw [bb1SimHandler_eq] at hres
  supp_cases hres with ⟨r, hr, rfl⟩
  have hrlen := hR (caller a, req.2) r hr
  simp only [encBits_apply] at hrlen
  refine ⟨trivial, by dsimp only [resources]; lia, ?_⟩
  dsimp only [resources]
  enc_len

/-- **The Decision BDH reduction of `BB₁` is efficient** ([BonehBoyen2004]): for a
polynomial-time `G_T` membership test `isElemT` and a uniform strict (oracle) PPT selective
adversary `A`, the distinguisher `bb1SelectiveToDBDH P isElemT A bit` is uniform strict PPT. -/
theorem isPPT_bb1SelectiveToDBDH {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) (bit : Bool) :
    (bb1SelectiveToDBDH P isElemT A bit).IsPPT := by
  have _ : ComputableInPolyTime (encBB1MPK P)
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits encBits))) encBits :=
    ComputableInPolyTime.id'.encoding_comp
  have _ : ComputableInPolyTime encBB1CT (encProd encBits (encProd encBits encBits)) encBits :=
    ComputableInPolyTime.id'.encoding_comp
  have _ := hA.target
  have _ := hA.choose
  have _ := hA.guess
  realize_ppt [PairingGroupFamily.DBDHDistinguisher.IsPPT, bb1SelectiveToDBDH, bb1SimMPKWord,
    bb1SimCTWord]

end Cslib.Crypto.BonehBoyenIBE
