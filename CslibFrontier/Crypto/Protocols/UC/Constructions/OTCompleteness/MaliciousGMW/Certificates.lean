/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.SimStep
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Pi
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Fixed-Instance Strict-PPT Certificates for `fAuthGMW`-Hybrid Malicious GMW, `fsfe`, and Simulator

Provides intermediate fixed-instance strict-PPT certificates (`*_of_fixedFinite`, `#1212` / `#5285`)
and reply-length bounds (`Machine.IsReplyBounded`) for:
* the ideal SFE functionality `fsfe (MPC.circuitFunctionality n wIn wOut C)` over
  `sfePartyPort n wIn wOut` and `sfeBackPort n`, using a computable `O(n * wIn)` binary state
  codec and the multi-tape Boolean circuit evaluator `Cslib.Complexity.evalCircuitOutputs`;
* the hybrid protocol `maliciousGMWAuthHybrid n wIn wOut C` (using the computable `n`-bit binary
  state codec `Decoder.bitString n` with zero additive state growth) and the bounded composed
  protocol `maliciousGMWAuthBoundedProtocol n wIn wOut C`;
* the straight-line simulator `maliciousGMWAuthSim n wIn wOut C` (using the computable
  polynomial-length binary state codec `boundedAuthStateDecoder n M`) and its unrestricted
  `compSim` composition `compSim (maliciousGMWAuthSim n wIn wOut C) A` for every uniform
  strict-PPT real adversary `A`.

For constructive growing-capacity `fAuthGMW` certification superseding fixed-capacity
`fAuthGMWBounded`, see `fAuthGMWWord_isPPT` in
`CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMW/WordState.lean`.

## Model boundary

Every certificate targets this library's static-corruption, fixed-rank (`n ≥ 1`, `[NeZero n]`),
pull-based, uniform strict-PPT word model (`CslibFrontier/Crypto/Protocols/UC/PPT.lean`) for
*fixed* `(n, wIn, wOut, C)` and fixed `M`. Although all state codecs here (`sfeStateDecoder n wIn`,
`Decoder.bitString n`, `boundedAuthStateDecoder n M`) are computable with polynomial bit lengths
(avoiding `Decoder.finite`) and `fsfeCircuitPPTCertificate` evaluates `C.code` via
`Cslib.Complexity.computableInPolyTime_evalCircuitOutputs`, the public `*_of_fixedFinite` theorems
remain intermediate fixed-instance stand-ins (`#1212` / `#5285`): freezing `(n, wIn, wOut, C)`
outside `.IsPPT` cannot distinguish uniform circuit-family polytime evaluation from finite lookup
tables on fixed `(n, wIn)` (whereas over variable-width `List Bool` inputs, exponential-output SFE
has no `.IsPPT` certificate, checked below). Because `fAuthGMW` carries unbounded `ℕ`-indexed
tables (`AuthGMWState`), honest-protocol `Protocol.IsPPT` is certified for the capacity-matched
`maliciousGMWAuthBoundedProtocol` (whose `UC.exec` distribution equals `maliciousGMWAuthProtocol`
identically, proved in `MaliciousGMW.Realize`). Realizing `fAuthGMW` in the OT-hybrid model also
remains open under `#1212`. No equivalence with interactive Turing machine UC ([Canetti2020]) is
claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.gmwAuthComposeNetPort`: unrouted network word port for
  `maliciousGMWAuthProtocol`
  (`WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWIdealNetPort n)`).
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHybridFixedFiniteCert`: intermediate
  fixed-instance strict-PPT certificate for `maliciousGMWAuthHybrid n wIn wOut C` using
  `Decoder.bitString n`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthBoundedProtocol`: `compose (maliciousGMWAuthHybrid
  n wIn wOut C) (fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.fsfe_circuitFunctionality_isPPT_of_fixedFinite`: intermediate
  fixed-instance strict-PPT certificate for `fsfe (MPC.circuitFunctionality n wIn wOut C)` using
  constructive `O(n * wIn)` state encoding and `evalCircuitOutputs`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHybrid_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.length_maliciousGMWAuthHybridFixedFiniteCert_enc_le`,
  `Cslib.Crypto.Protocols.UC.growth_maliciousGMWAuthHybridFixedFiniteCert`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthBoundedProtocol_isPPT_of_fixedFinite`: intermediate
  fixed-instance strict-PPT certificates for the hybrid and composed GMW protocols.
* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSim_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite`: intermediate
  fixed-instance strict-PPT simulator certificate and unrestricted `compSim` closure.
* `Cslib.Crypto.Protocols.UC.fsfe_circuitFunctionality_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthHybrid_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthBoundedProtocol_isReplyBounded`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSim_isReplyBounded`: `Machine.IsReplyBounded`
  (existential `PolyBounded` reply-length bound in `(encPPTParam n p).length`, witnessed by a
  constant at fixed `(n, wOut)`) for the ideal protocol, hybrid, bounded composed protocol, and
  simulator.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC framework context.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043-1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.4 treat malicious security via the GMW zero-knowledge
  compiler (this construction instead evaluates Boolean circuits via committed authenticated
  shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Turing.MultiTapeTM Cslib.Probability

/-- Unrouted network word port of `maliciousGMWAuthProtocol` (hybrid `Unit` channel plus routed
`fAuthGMW` network port). -/
abbrev gmwAuthComposeNetPort (n : ℕ) [NeZero n] :
    WordPort (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWIdealNetPort n)

/-! ### Constructive binary state codec and Boolean circuit-evaluator TM for `fsfe` -/

private dec_structure encSFEState sfeStateDecoder (n : ℕ) (wIn : ℕ) :
    SFEState n (BitString wIn) where
  inputs : (Decoder.finFn n (Decoder.option (Decoder.bitString wIn))),
  delivered : (Decoder.bitString n),
  aborted : Decoder.bool

private theorem length_encSFEState_le (n wIn : ℕ) (s : SFEState n (BitString wIn)) :
    (encSFEState n wIn s).length ≤ n * (4 * wIn + 8) + 3 := by
  have hin : (encFinFn n (encSilentOption (encBitString wIn)) s.inputs).length ≤
      n * (2 * (wIn + 1) + 1) :=
    length_encFinFn_le n _ s.inputs (bound := wIn + 1) fun i => by
      cases s.inputs i with
      | none => simp
      | some v => simp [encBitString_apply]
  have hdel : (encBitString n s.delivered).length = n := by simp [encBitString_apply]
  simp only [encSFEState_apply, encSFEStateFields, length_encProd, hdel, encBool_apply,
    List.length_singleton]
  nlinarith

private theorem computable_bitString_update (n : ℕ) :
    ComputableInPolyTime
      (fun p : BitString n × Fin n × Bool => Function.update p.1 p.2.1 p.2.2)
      (encProd (encBitString n) (encProd (encFinEnum (Fin n)) encBool)) (encBitString n) := by
  let e := encProd (encBitString n) (encProd (encFinEnum (Fin n)) encBool)
  have hbits : ComputableInPolyTime
      (fun p : BitString n × Fin n × Bool =>
        (List.ofFn p.1).take p.2.1.val ++ [p.2.2] ++ (List.ofFn p.1).drop (p.2.1.val + 1))
      e encBits := by
    have _ : ComputableInPolyTime (fun p : BitString n × Fin n × Bool => List.ofFn p.1) e encBits :=
      (ComputableInPolyTime.of_eq (encIn := encBitString n) (encOut := encBits)
        (f := List.ofFn) fun _ => rfl).comp (.fst _ _)
    have _ : ComputableInPolyTime (fun p : BitString n × Fin n × Bool => p.2.1.val) e encUnary :=
      ComputableInPolyTime.finVal (by realize_ppt)
    have _ : ComputableInPolyTime (fun p : BitString n × Fin n × Bool => [p.2.2]) e encBits :=
      (ComputableInPolyTime.of_eq (encIn := encBool) (encOut := encBits) (f := fun b => [b])
        fun _ => rfl).comp (by realize_ppt)
    realize_ppt
  refine hbits.of_enc_eq fun ⟨d, i, b⟩ => ?_
  change List.ofFn (Function.update d i b) =
    (List.ofFn d).take i.val ++ [b] ++ (List.ofFn d).drop (i.val + 1)
  refine List.ext_getElem (by
    simp only [List.length_ofFn, List.length_append, List.length_take, List.length_drop,
      List.length_singleton, Nat.min_eq_left i.isLt.le]; omega) fun k hk₁ hk₂ => ?_
  rw [List.length_ofFn] at hk₁
  simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_take,
    List.length_ofFn, Nat.min_eq_left i.isLt.le, List.length_singleton]
  have hne (h : k ≠ i.val) : (⟨k, hk₁⟩ : Fin n) ≠ i := Fin.ne_of_val_ne (i := ⟨k, hk₁⟩) (j := i) h
  split_ifs with hlt hlt'
  · simp [Function.update_of_ne (hne (by omega)), List.getElem_take]
  · rw [show (⟨k, hk₁⟩ : Fin n) = i from Fin.ext (by dsimp only; omega)]; simp
  · simp only [Function.update_of_ne (hne (by omega)), List.getElem_drop, List.getElem_ofFn]
    exact congrArg d (Fin.ext (by dsimp only; omega))

private theorem computable_bitString_apply (n : ℕ) :
    ComputableInPolyTime (fun p : BitString n × Fin n => p.1 p.2)
      (encProd (encBitString n) (encFinEnum (Fin n))) encBool := by
  have hbits : ComputableInPolyTime (fun p : BitString n × Fin n => List.ofFn p.1)
      (encProd (encBitString n) (encFinEnum (Fin n))) encBits :=
    (ComputableInPolyTime.of_eq (encIn := encBitString n) (encOut := encBits)
      (f := List.ofFn) fun _ => rfl).comp (.fst _ _)
  have hidx : ComputableInPolyTime (fun p : BitString n × Fin n => p.2.val)
      (encProd (encBitString n) (encFinEnum (Fin n))) encUnary :=
    ComputableInPolyTime.finVal (.snd _ _)
  exact (ComputableInPolyTime.bitsGetDWithInput hbits hidx false).of_enc_eq fun ⟨d, i⟩ =>
    congrArg encBool (by simp [List.getD_eq_getElem?_getD, i.isLt])

private theorem computable_sfeState_allSubmitted (n wIn : ℕ) :
    ComputableInPolyTime (fun s : SFEState n (BitString wIn) => s.allSubmitted)
      (encSFEState n wIn) encBool := by
  have hall : ComputableInPolyTime
      (fun s : SFEState n (BitString wIn) => (List.ofFn s.inputs).all Option.isSome)
      (encSFEState n wIn) encBool := by
    have hin : ComputableInPolyTime
        (fun s : SFEState n (BitString wIn) => List.ofFn s.inputs)
        (encSFEState n wIn) (encList (encSilentOption (encBitString wIn))) :=
      ComputableInPolyTime.ofFn_finFn (by realize_ppt)
    have hpred : ComputableInPolyTime
        (fun p : SFEState n (BitString wIn) × Option (BitString wIn) => p.2.isSome)
        (encProd (encSFEState n wIn) (encSilentOption (encBitString wIn))) encBool := by
      realize_ppt
    exact ComputableInPolyTime.allWithInput hin hpred
  refine hall.of_enc_eq fun s => congrArg encBool ?_
  rw [Bool.eq_iff_iff, SFEState.allSubmitted_eq_true, List.all_eq_true]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

private theorem computable_sfeBackdoor (n wIn : ℕ) [NeZero n] :
    ComputableInPolyTime
      (fun p : SFEBackdoor n × SFEState n (BitString wIn) => SFEState.backdoor p.1 p.2)
      (encProd (sfeBackPort n).query (encSFEState n wIn))
      (encProd (sfeBackPort n).reply (encSFEState n wIn)) := by
  have _ := computable_bitString_update n
  have _ := computable_sfeState_allSubmitted n wIn
  let sub : SFEState n (BitString wIn) → BitString n := fun s i => (s.inputs i).isSome
  have hmap : ComputableInPolyTime
      (fun s : SFEState n (BitString wIn) => (List.ofFn s.inputs).map Option.isSome)
      (encSFEState n wIn) encBits :=
    ComputableInPolyTime.mapToBitsWithInput
      (ComputableInPolyTime.ofFn_finFn (by realize_ppt)) (by realize_ppt)
  have _ : ComputableInPolyTime sub (encSFEState n wIn) (encBitString n) :=
    hmap.of_enc_eq fun s => by simp [sub, encBitString_apply, List.map_ofFn, Function.comp_def]
  let step : Option (Option (Fin n)) × SFEState n (BitString wIn) →
      Option (BitString n × BitString n × Bool) × SFEState n (BitString wIn) := fun (q, s) =>
    match q with
    | none => (some (sub s, s.delivered, s.aborted), s)
    | some o => match o with
      | none => (none, { s with aborted := true })
      | some i => if s.allSubmitted && !s.aborted then
          (none, { s with delivered := Function.update s.delivered i true }) else (none, s)
  have hstep : ComputableInPolyTime step
      (encProd (encSilentOption (encSilentOption (encFinEnum (Fin n)))) (encSFEState n wIn))
      (encProd (encSilentOption (encProd (encBitString n) (encProd (encBitString n) encBool)))
        (encSFEState n wIn)) := by
    dsimp only [step]; realize_ppt
  have hcomp := (((computable_sfeBackPort_reply n).comp (.fst _ _)).prod (.snd _ _)).comp
    (hstep.comp (((computable_sfeBackPort_query n).comp (.fst _ _)).prod (.snd _ _)))
  refine hcomp.of_enc_eq fun ⟨q, s⟩ => congrArg _ ?_
  cases q with
  | query | abort => rfl
  | deliver i => dsimp only [Function.comp_apply, step, SFEState.backdoor]; split_ifs <;> rfl

private def sfeCircuitEval {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (i : Fin n) (s : SFEState n (BitString wIn)) : BitString wOut :=
  BitString.ofList wOut
    (BitString.listBlock wOut
      (Cslib.Complexity.evalCircuitOutputs C.code
        ((List.ofFn s.inputs).map (Option.elim · [] List.ofFn)).flatten)
      i.val)

private theorem computable_sfeCircuitEval (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    ComputableInPolyTime
      (fun p : Fin n × SFEState n (BitString wIn) => sfeCircuitEval C p.1 p.2)
      (encProd (encFinEnum (Fin n)) (encSFEState n wIn)) (encBitString wOut) := by
  let e := encProd (encFinEnum (Fin n)) (encSFEState n wIn)
  have hmap : ComputableInPolyTime (fun p : Fin n × SFEState n (BitString wIn) =>
      (List.ofFn p.2.inputs).map (Option.elim · [] List.ofFn)) e (encList encBits) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.ofFn_finFn (by realize_ppt))
      (ComputableInPolyTime.optionElimWithInput (.snd _ _) (.const [])
        ((ComputableInPolyTime.of_eq (f := List.ofFn) (encIn := encBitString wIn)
          (encOut := encBits) fun _ => rfl).comp (.snd _ _)))
  have hraw : ComputableInPolyTime (fun p : Fin n × SFEState n (BitString wIn) =>
      BitString.listBlock wOut (Cslib.Complexity.evalCircuitOutputs C.code
        ((List.ofFn p.2.inputs).map (Option.elim · [] List.ofFn)).flatten) p.1.val) e encBits :=
    .bitsTakeWithInput (.bitsDropWithInput
      (Cslib.Complexity.computableInPolyTime_evalCircuitOutputs (.const C.code) (.bitsFlatten hmap))
      (.unary_mul' (.finVal (by realize_ppt)) (.const wOut))) (.const wOut)
  exact ((Decoder.bitString wOut).computableInPolyTime.comp hraw).of_enc_eq fun _ => rfl

private theorem sfeCircuitEval_eq_of_allSubmitted {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {s : SFEState n (BitString wIn)} (h : ∀ j : Fin n, (s.inputs j).isSome = true) (i : Fin n) :
    sfeCircuitEval C i s =
      MPC.circuitFunctionality n wIn wOut C (fun j => (s.inputs j).get (h j)) i := by
  have hflat : ((List.ofFn s.inputs).map (Option.elim · [] List.ofFn)).flatten =
      List.ofFn (BitString.blocksEquiv.symm fun j => (s.inputs j).get (h j)) := by
    rw [BitString.ofFn_blocksEquiv_symm, List.map_ofFn]
    congr 1
    refine List.ofFn_inj.mpr (funext fun j => ?_)
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h j)
    simp [hv]
  rw [sfeCircuitEval, hflat, Cslib.Complexity.evalCircuitOutputs_code, BitString.listBlock_ofFn,
    BitString.ofList_ofFn]
  rfl

private theorem computable_sfeInput_circuit (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    ComputableInPolyTime
      (fun p : (Fin n × SFEInput (BitString wIn)) × SFEState n (BitString wIn) =>
        SFEState.input (MPC.circuitFunctionality n wIn wOut C) p.1.1 p.1.2 p.2)
      (encProd (sfePartyPort n wIn wOut).query (encSFEState n wIn))
      (encProd (sfePartyPort n wIn wOut).reply (encSFEState n wIn)) := by
  have _ := computable_bitString_apply n
  have _ := computable_sfeState_allSubmitted n wIn
  have _ := computable_sfeCircuitEval n wIn wOut C
  have _ := computable_sfeInputPort_reply wIn wOut
  have _ : ComputableInPolyTime
      (fun p : (Fin n × Option (BitString wIn)) × SFEState n (BitString wIn) => p.2.inputs p.1.1)
      (encProd (encProd (encFinEnum (Fin n)) (encSilentOption (encBitString wIn)))
        (encSFEState n wIn)) (encSilentOption (encBitString wIn)) :=
    ComputableInPolyTime.finFn_apply' (by realize_ppt) (by realize_ppt)
  let step : (Fin n × Option (BitString wIn)) × SFEState n (BitString wIn) →
      Option (Option (BitString wOut)) × SFEState n (BitString wIn) := fun ((i, x), s) =>
    match x with
    | some val =>
      if (s.inputs i).isNone then
        (none, { s with inputs := Function.update s.inputs i (some val) })
      else (none, s)
    | none =>
      (if s.delivered i then if s.allSubmitted then some (some (sfeCircuitEval C i s)) else none
        else if s.aborted then some none else none, s)
  have hstep : ComputableInPolyTime step
      (encProd (encProd (encFinEnum (Fin n)) (encSilentOption (encBitString wIn)))
        (encSFEState n wIn))
      (encProd (encSilentOption (encSilentOption (encBitString wOut))) (encSFEState n wIn)) := by
    dsimp only [step]; realize_ppt
  have hq : ComputableInPolyTime
      (fun p : (Fin n × SFEInput (BitString wIn)) × SFEState n (BitString wIn) =>
        ((p.1.1, match p.1.2 with | .input v => some v | .query => none), p.2))
      (encProd (sfePartyPort n wIn wOut).query (encSFEState n wIn))
      (encProd (encProd (encFinEnum (Fin n)) (encSilentOption (encBitString wIn)))
        (encSFEState n wIn)) :=
    (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
      ((computable_sfeInputPort_query wIn wOut).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))).prod
      (ComputableInPolyTime.snd _ _)
  have hr : ComputableInPolyTime
      (fun r : Option (Option (BitString wOut)) × SFEState n (BitString wIn) =>
        (r.1.map fun o => match o with | some v => SFEOutput.output v | none => .aborted, r.2))
      (encProd (encSilentOption (encSilentOption (encBitString wOut))) (encSFEState n wIn))
      (encProd (sfePartyPort n wIn wOut).reply (encSFEState n wIn)) := by
    realize_ppt
  refine (hr.comp (hstep.comp hq)).of_enc_eq fun ⟨⟨i, x⟩, s⟩ => congrArg _ ?_
  cases x with
  | input val => dsimp only [Function.comp_apply, step, SFEState.input]; split_ifs <;> rfl
  | query =>
    dsimp only [Function.comp_apply, step, SFEState.input, SFEState.partyOutput, SFEState.eval?]
    by_cases hd : s.delivered i = true
    · by_cases ha : ∀ j : Fin n, (s.inputs j).isSome = true
      · have hall : s.allSubmitted = true := (SFEState.allSubmitted_eq_true s).mpr ha
        simp only [hd, hall, ↓reduceIte, Option.map_some]; split_ifs
        exact Prod.ext (congrArg (fun v => some (SFEOutput.output v))
          (sfeCircuitEval_eq_of_allSubmitted C ha i).symm) rfl
      · have hall : s.allSubmitted = false :=
          Bool.eq_false_iff.mpr fun h => ha ((SFEState.allSubmitted_eq_true s).mp h)
        simp only [hd, hall, Bool.false_eq_true, ↓reduceIte, Option.map_none]; split_ifs; rfl
    · cases s.aborted <;> simp [hd]

/-! ### Constructive-codec fixed-instance certificates for `fsfe (MPC.circuitFunctionality ...)` -/

private def fsfeCircuitPPTCertificate (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (fsfe (MPC.circuitFunctionality n wIn wOut C)).PPTCertificate
      (sfePartyPort n wIn wOut) (sfeBackPort n) :=
  let dec := sfeStateDecoder n wIn
  { stateCodec := WordCodec.ofDecoder dec
    init := (ComputableInPolyTime.const (encIn := encProd encUnary (encFinite (Finset (Fin n))))
      (encOut := encBits) (encSFEState n wIn {})).isPPTOn.congr fun _ => by
        simp only [fsfe, ProbComp.eval_map, ProbComp.eval_pure, PMF.map, PMF.pure_bind,
          Function.comp_apply]
        rfl
    onInput := IdealFunctionality.wordStep_isPPTOn dec _ _ (fun _ _ => rfl)
      (computable_sfeInput_circuit n wIn wOut C)
    onBackdoor := IdealFunctionality.wordStep_isPPTOn dec _ _ (fun _ _ => rfl)
      (computable_sfeBackdoor n wIn)
    normalize := dec.computableInPolyTime.encoding_comp
    growth := fun _ => n * (4 * wIn + 8) + 3
    growth_poly := PolyBounded.const _
    preserve_onInput := fun _ _ _ _ =>
      (length_encSFEState_le n wIn _).trans (Nat.le_add_left _ _)
    preserve_onBackdoor := fun _ _ _ _ =>
      (length_encSFEState_le n wIn _).trans (Nat.le_add_left _ _) }

/-- Intermediate fixed-instance step of `#1212` / `#5285` (falls short of uniform
`poly(n, wIn, wOut, |C|)` strict PPT across growing circuit families because `(n, wIn, wOut, C)`
are fixed outside `IdealFunctionality.IsPPT`, so the proposition holds for any function on the
fixed finite domain `Fin n → BitString wIn`): certifies
`fsfe (MPC.circuitFunctionality n wIn wOut C)` over `sfePartyPort n wIn wOut` and `sfeBackPort n`
at fixed `(n, wIn, wOut, C)` (`[NeZero n]`) using the computable `O(n * wIn)` binary state codec
`sfeStateDecoder n wIn` and the multi-tape Boolean circuit evaluator `evalCircuitOutputs` (avoiding
`Decoder.finite` and `ComputableInPolyTime.of_finite`; not ITM UC [Canetti2020]). -/
theorem fsfe_circuitFunctionality_isPPT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (fsfe (MPC.circuitFunctionality n wIn wOut C)).IsPPT
      (sfePartyPort n wIn wOut) (sfeBackPort n) :=
  ⟨fsfeCircuitPPTCertificate n wIn wOut C⟩

/-- `Machine.IsReplyBounded` (existential `PolyBounded` reply-length bound in
`(encPPTParam n p).length`, witnessed by a constant at fixed `(n, wOut)`) for
`(fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol` on
`WordInterface.protocol (sfePartyPort n wIn wOut) (sfeBackPort n)`. -/
theorem fsfe_circuitFunctionality_isReplyBounded (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Machine.IsReplyBounded (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      WordInterface.empty
      (WordInterface.protocol (sfePartyPort n wIn wOut) (sfeBackPort n)) :=
  ⟨fun _ => max (wOut + 2) (4 * n + 8), PolyBounded.const _, fun _ q _ y _ =>
    match q with
    | .inl _ => (length_sfePartyPort_reply_le n wIn wOut y.1).trans (le_max_left _ _)
    | .inr _ => (length_sfeBackPort_reply_le n y.1).trans (le_max_right _ _)⟩

/-! ### Fixed-instance certificate helper for `fAuthGMWBounded` -/

private def fAuthGMWBoundedPPTCertificate (n M : ℕ) [NeZero n] :
    (fAuthGMWBounded n M).PPTCertificate (authGMWPartyPort n) (authGMWBackPort n) :=
  let dec := boundedAuthStateDecoder n M
  { stateCodec := WordCodec.ofDecoder dec
    init := ((ComputableInPolyTime.of_finite
      (encIn := encFinite (Finset (Fin n))) (encOut := encBits)
      fun Cset => encBoundedAuthState n M { canAbort := decide Cset.Nonempty }).comp
        (.snd _ _)).isPPTOn.congr fun p => by
          simp only [fAuthGMWBounded, ProbComp.eval_map, ProbComp.eval_pure, PMF.map, PMF.pure_bind,
            Function.comp_apply]
          congr! 2
    onInput := fAuthGMWBounded_onInput_isPPT_of_fixedFinite n M
    onBackdoor := fAuthGMWBounded_onBackdoor_isPPT_of_fixedFinite n M
    normalize := dec.computableInPolyTime.encoding_comp
    growth := fun _ => boundedAuthStateLenBound n M
    growth_poly := PolyBounded.const _
    preserve_onInput := fun _ _ _ _ =>
      (length_encBoundedAuthState_le n M _).trans (Nat.le_add_left _ _)
    preserve_onBackdoor := fun _ _ _ _ =>
      (length_encBoundedAuthState_le n M _).trans (Nat.le_add_left _ _) }

private theorem fAuthGMWBounded_routed_isReplyBounded (n M : ℕ) [NeZero n] :
    Machine.IsReplyBounded
      (fun κ Cset => corruptRouter Cset ((fAuthGMWBounded n M).toProtocol κ Cset))
      WordInterface.empty
      (WordInterface.protocol (authGMWPartyPort n) (authGMWIdealNetPort n)) :=
  ⟨fun _ => 3 * n + 12, PolyBounded.const _, fun _ q _ y _ =>
    match q with
    | .inl _ => (length_authGMWPartyPort_reply_le n y.1).trans (by
        dsimp only
        omega)
    | .inr _ => length_authGMWIdealNetPort_reply_le n y.1⟩

/-! ### Fixed-instance certificates for hybrid and bounded composed protocols -/

/-- Intermediate fixed-instance step of `#1212` / `#5285` (falls short of uniform
`poly(n, wIn, wOut, |C|)` strict PPT across growing circuit families because `(n, wIn, wOut, C)`
are fixed outside `PPTCertificate` and the handler step uses `IsOraclePPTOn.finite_cases`):
strict-PPT certificate for `maliciousGMWAuthHybrid n wIn wOut C` over
`(sfePartyPort n wIn wOut, WordPort.ofDecoder Decoder.unit Decoder.unit, authGMWPartyPort n)` at
fixed `(n, wIn, wOut, C)` (`[NeZero n]`), using the computable `n`-bit binary state codec
`Decoder.bitString n` with zero additive state growth (avoiding `Decoder.finite (Fin n → Bool)`).
-/
def maliciousGMWAuthHybridFixedFiniteCert (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    PPTCertificate (maliciousGMWAuthHybrid n wIn wOut C)
      (WordInterface.net (authGMWPartyPort n))
      (WordInterface.protocol (sfePartyPort n wIn wOut)
        (WordPort.ofDecoder Decoder.unit Decoder.unit)) where
  codec _ _ := WordCodec.ofDecoder (Decoder.bitString n)
  init := (ComputableInPolyTime.const (encBitString n (fun _ => false))).isPPTOn
  handle := maliciousGMWAuthHybrid_handle_isOraclePPT_of_fixedFinite n wIn wOut C
  normalize := WordCodec.computable_normalize_ofDecoder (Decoder.bitString n)
  growth _ _ := 0
  growth_poly := PolyBounded.const 0
  preserve _ _ s _ h := by
    obtain ⟨w, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    have hlen (f : Fin n → Bool) : (encBitString n f).length = n := by
      change (List.ofFn f).length = n
      exact List.length_ofFn
    exact (hlen w.2).le.trans ((hlen s).symm.le.trans (Nat.le_add_right _ _))

/-- Every encoded state of `maliciousGMWAuthHybridFixedFiniteCert` has length at most `n`
(in fact exact length `n`, avoiding the exponential `2 ^ n` unary bound). -/
theorem length_maliciousGMWAuthHybridFixedFiniteCert_enc_le (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (κ : ℕ) (Cset : Finset (Fin n)) (st : Fin n → Bool) :
    (((maliciousGMWAuthHybridFixedFiniteCert n wIn wOut C).codec κ Cset).enc st).length ≤ n := by
  change (List.ofFn (st : BitString n)).length ≤ n
  simp only [List.length_ofFn, le_rfl]

/-- Intermediate fixed-instance step of `#1212` / `#5285` (falls short of uniform
`poly(n, wIn, wOut, |C|)` strict PPT across growing circuit families because `(n, wIn, wOut, C)`
are fixed outside `HybridProtocol.IsPPT` and the handler uses `IsOraclePPTOn.finite_cases`):
`maliciousGMWAuthHybrid n wIn wOut C` satisfies `HybridProtocol.IsPPT` over
`sfePartyPort n wIn wOut`, `WordPort.ofDecoder Decoder.unit Decoder.unit`, and
`authGMWPartyPort n` at fixed `(n, wIn, wOut, C)` (`[NeZero n]`) with computable `n`-bit binary
state codec `Decoder.bitString n` (not ITM UC [Canetti2020]). -/
theorem maliciousGMWAuthHybrid_isPPT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthHybrid n wIn wOut C).IsPPT
      (sfePartyPort n wIn wOut) (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWPartyPort n) :=
  ⟨maliciousGMWAuthHybridFixedFiniteCert n wIn wOut C⟩

/-- The state growth of `maliciousGMWAuthHybridFixedFiniteCert n wIn wOut C` is `0`; in
particular it does not depend on the reply bound. -/
theorem growth_maliciousGMWAuthHybridFixedFiniteCert (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (p : PPTParam n) (w : List Bool) :
    (maliciousGMWAuthHybridFixedFiniteCert n wIn wOut C).growth p w = 0 := by
  rfl

/-- `Machine.IsReplyBounded` (existential `PolyBounded` reply-length bound in
`(encPPTParam n p).length`, witnessed by a constant at fixed `wOut`) for
`maliciousGMWAuthHybrid n wIn wOut C`. -/
theorem maliciousGMWAuthHybrid_isReplyBounded (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Machine.IsReplyBounded (maliciousGMWAuthHybrid n wIn wOut C)
      (WordInterface.net (authGMWPartyPort n))
      (WordInterface.protocol (sfePartyPort n wIn wOut)
        (WordPort.ofDecoder Decoder.unit Decoder.unit)) :=
  ⟨fun _ => wOut + 2, PolyBounded.const _, fun _ q _ y _ =>
    match q with
    | .inl _ => length_sfePartyPort_reply_le n wIn wOut y.1
    | .inr () => by simp [WordInterface.protocol, WordInterface.sum, WordInterface.net,
        WordPort.ofDecoder]⟩

/-- Bounded-capacity version of `maliciousGMWAuthProtocol n wIn wOut C` composing
`maliciousGMWAuthHybrid n wIn wOut C` with the bounded functionality
`(fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol`, having identical `UC.exec` law and a
fixed-instance finite-state `Protocol.IsPPT` certificate. -/
@[expose] def maliciousGMWAuthBoundedProtocol (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Protocol n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) :=
  compose (maliciousGMWAuthHybrid n wIn wOut C)
    (fAuthGMWBounded n (gmwCapVal n wIn wOut C)).toProtocol

/-- Intermediate fixed-instance step of `#1212` / `#5285` (falls short of uniform
`poly(n, wIn, wOut, |C|)` strict PPT across growing circuit families because `(n, wIn, wOut, C)`
are fixed outside `Protocol.IsPPT` and the component step proofs use `of_finite` / `finite_cases`):
`maliciousGMWAuthBoundedProtocol n wIn wOut C` satisfies `Protocol.IsPPT` over
`sfePartyPort n wIn wOut` and `gmwAuthComposeNetPort n` at fixed `(n, wIn, wOut, C)` (`[NeZero n]`)
using computable polynomial-length binary state codecs (not ITM UC [Canetti2020]). -/
theorem maliciousGMWAuthBoundedProtocol_isPPT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthBoundedProtocol n wIn wOut C).IsPPT
      (sfePartyPort n wIn wOut) (gmwAuthComposeNetPort n) := by
  let M := gmwCapVal n wIn wOut C
  let certSub := (fAuthGMWBoundedPPTCertificate n M).toProtocol.routeCorrupt
    (WordPort.computable_partyIndex (authGMWInputPort n))
  refine ((maliciousGMWAuthHybridFixedFiniteCert n wIn wOut C).hybridWrap
      (nq := authGMWIdealNetPort n)).isPPT_comp_of_replyBounded_boundedState certSub
    (fAuthGMWBounded_routed_isReplyBounded n M)
    (fun _ => boundedAuthStateLenBound n M)
    (PolyBounded.const _) fun p q s y _ => ?_
  dsimp only [certSub, PPTCertificate.routeCorrupt, IdealFunctionality.PPTCertificate.toProtocol,
    fAuthGMWBoundedPPTCertificate]
  exact (length_encBoundedAuthState_le n M _).trans (le_max_left _ _)

/-- `Machine.IsReplyBounded` (existential `PolyBounded` reply-length bound in
`(encPPTParam n p).length`, witnessed by a constant at fixed `(n, wOut)`) for
`maliciousGMWAuthBoundedProtocol n wIn wOut C`. -/
theorem maliciousGMWAuthBoundedProtocol_isReplyBounded (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Machine.IsReplyBounded (maliciousGMWAuthBoundedProtocol n wIn wOut C)
      WordInterface.empty
      (WordInterface.protocol (sfePartyPort n wIn wOut) (gmwAuthComposeNetPort n)) :=
  ⟨fun _ => max (wOut + 2) (3 * n + 13), PolyBounded.const _, fun _ q _ y _ =>
    match q with
    | .inl _ => (length_sfePartyPort_reply_le n wIn wOut y.1).trans (le_max_left _ _)
    | .inr _ => le_trans (match y.1 with
        | .inl () => by simp [WordInterface.protocol, WordInterface.sum, WordInterface.net,
            gmwAuthComposeNetPort, WordPort.sum]
        | .inr rSub => Nat.succ_le_succ (length_authGMWIdealNetPort_reply_le n rSub))
      (le_max_right _ _)⟩

/-! ### Fixed-instance certificates for `maliciousGMWAuthSim` and arbitrary `compSim` -/

private def maliciousGMWAuthSimCert (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    PPTCertificate (maliciousGMWAuthSim n wIn wOut C)
      (WordInterface.net (gmwAuthIdealNetPort n wIn wOut))
      (WordInterface.net (gmwAuthRealNetPort n wIn wOut)) :=
  let M := gmwCapVal n wIn wOut C
  { codec _ _ := WordCodec.ofDecoder (boundedAuthStateDecoder n M)
    init :=
      have hC : ComputableInPolyTime (fun p : PPTParam n => p.corrupted)
          (encPPTParam n) (encFinite (Finset (Fin n))) := by realize_ppt
      ((ComputableInPolyTime.of_finite (encIn := encFinite (Finset (Fin n))) (encOut := encBits)
        fun Cset => encBoundedAuthState n M { canAbort := decide Cset.Nonempty }).comp hC).isPPTOn
    handle := maliciousGMWAuthSim_handle_isOraclePPT_of_fixedFinite n wIn wOut C
    normalize := WordCodec.computable_normalize_ofDecoder (boundedAuthStateDecoder n M)
    growth _ _ := boundedAuthStateLenBound n M
    growth_poly := PolyBounded.const _
    preserve _ _ _ _ h := by
      obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
      exact (length_encBoundedAuthState_le n M _).trans (Nat.le_add_left _ _) }

/-- `Machine.IsReplyBounded` (existential `PolyBounded` reply-length bound in
`(encPPTParam n p).length`, witnessed by a constant at fixed `(n, wOut)`) for
`maliciousGMWAuthSim n wIn wOut C` at fixed `(n, wIn, wOut, C)` (`#1212`; static-corruption,
pull-based word model, not ITM UC [Canetti2020]). -/
theorem maliciousGMWAuthSim_isReplyBounded (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Machine.IsReplyBounded (maliciousGMWAuthSim n wIn wOut C)
      (WordInterface.net (gmwAuthIdealNetPort n wIn wOut))
      (WordInterface.net (gmwAuthRealNetPort n wIn wOut)) :=
  ⟨fun _ => max wOut (3 * n) + 14, PolyBounded.const _, fun _ _ _ y _ =>
    length_gmwAuthRealNetPort_reply_le n wIn wOut y.1⟩

/-- Intermediate fixed-instance step of `#1212` / `#5285` (falls short of uniform
`poly(n, wIn, wOut, |C|)` strict PPT across growing circuit families because `(n, wIn, wOut, C)`
are fixed outside `Adversary.IsPPT` and the simulator handler uses `IsOraclePPTOn.finite_cases`):
`maliciousGMWAuthSim n wIn wOut C` satisfies `Adversary.IsPPT` over
`gmwAuthIdealNetPort n wIn wOut` and `gmwAuthRealNetPort n wIn wOut` at fixed `(n, wIn, wOut, C)`
(`[NeZero n]`) using the computable polynomial-length binary state codec
`boundedAuthStateDecoder n M` (not ITM UC [Canetti2020]). -/
theorem maliciousGMWAuthSim_isPPT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthSim n wIn wOut C).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) (gmwAuthRealNetPort n wIn wOut) :=
  ⟨maliciousGMWAuthSimCert n wIn wOut C⟩

/-- Intermediate fixed-instance step of `#1212` / `#5285` (falls short of uniform
`poly(n, wIn, wOut, |C|)` strict PPT across growing circuit families because `(n, wIn, wOut, C)`
are fixed outside `Adversary.IsPPT` and `maliciousGMWAuthSim` uses `IsOraclePPTOn.finite_cases`):
composing `maliciousGMWAuthSim n wIn wOut C` with any uniform strict-PPT real adversary `A` at fixed
`(n, wIn, wOut, C)` (`[NeZero n]`) yields a uniform strict-PPT ideal adversary
`compSim (maliciousGMWAuthSim n wIn wOut C) A` with no admissibility condition on `A` (using
computable polynomial-length `boundedAuthStateDecoder n M`; not ITM UC [Canetti2020]). -/
theorem isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) Q R}
    (hA : A.IsPPT (gmwAuthRealNetPort n wIn wOut) ctl) :
    (compSim (maliciousGMWAuthSim n wIn wOut C) A).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) ctl := by
  let M := gmwCapVal n wIn wOut C
  obtain ⟨certA⟩ := hA
  refine certA.isPPT_comp_of_replyBounded_boundedState (maliciousGMWAuthSimCert n wIn wOut C)
    (maliciousGMWAuthSim_isReplyBounded n wIn wOut C)
    (fun _ => boundedAuthStateLenBound n M) (PolyBounded.const _) fun p q s y _ => ?_
  dsimp only [maliciousGMWAuthSimCert]
  exact (length_encBoundedAuthState_le n M _).trans (le_max_left _ _)

/-! ### Checked positive and negative witnesses -/

-- Positive witness: constructive binary `encSFEState` satisfies its `O(n * wIn)` bound,
-- `maliciousGMWAuthHybridFixedFiniteCert` encodes states in `≤ n` bits with zero growth, and
-- `fsfe_circuitFunctionality_isPPT_of_fixedFinite` instantiates on a concrete Boolean circuit.
private example :
    let C : Circuit Boolean.signature (2 * 1) (2 * 1) :=
      { size := 1
        program := .gate .empty ⟨.and, fun | 0 => .input 0 | 1 => .input 1⟩
        outputs := fun _ => .gate ⟨0, by decide⟩ }
    (encSFEState 2 1 {}).length ≤ 2 * (4 * 1 + 8) + 3 ∧
      (fsfe (MPC.circuitFunctionality 2 1 1 C)).IsPPT (sfePartyPort 2 1 1) (sfeBackPort 2) ∧
      (maliciousGMWAuthHybridFixedFiniteCert 2 1 1 C).growth ⟨0, 0, ∅⟩ [] = 0 ∧
      (((maliciousGMWAuthHybridFixedFiniteCert 2 1 1 C).codec 0 ∅).enc
        (fun _ => false)).length ≤ 2 := by
  intro C
  exact ⟨length_encSFEState_le 2 1 {}, fsfe_circuitFunctionality_isPPT_of_fixedFinite 2 1 1 C,
    rfl, length_maliciousGMWAuthHybridFixedFiniteCert_enc_le 2 1 1 C 0 ∅ _⟩

-- Negative witness: over variable-width `List Bool` inputs and outputs, an exponential-output SFE
-- functionality `fExp` admits no `IdealFunctionality.IsPPT` certificate (contrasting with fixed
-- `(n, wIn, wOut)` where finite-domain collapse holds for every function, mandating Rule-2 naming).
private example :
    let sfeBitsIn : WordPort (SFEInput (List Bool)) (SFEOutput (List Bool)) :=
      WordPort.ofEquiv
        (port_equiv% (SFEInput (List Bool) ≃ Option (List Bool))
          | .input v <=> some v | .query <=> none)
        (Decoder.option Decoder.bits)
        (port_equiv% (SFEOutput (List Bool) ≃ Option (List Bool))
          | .output v <=> some v | .aborted <=> none)
        (Decoder.option Decoder.bits)
    let fExp : (Fin 1 → List Bool) → (Fin 1 → List Bool) :=
      fun x _ => List.replicate (2 ^ (x 0).length) false
    ¬ (fsfe fExp).IsPPT (WordPort.party sfeBitsIn) (sfeBackPort 1) := by
  intro sfeBitsIn fExp ⟨cert⟩
  obtain ⟨cg, dg, hgrowth⟩ := cert.growth_poly.exists_le
  obtain ⟨co, do_, hout⟩ := cert.onInput.length_le
  let pPort := WordPort.party (n := 1) sfeBitsIn
  let reqDel := (sfeBackPort 1).query (.deliver 0)
  let reqQ := pPort.query (0, .query)
  let B (k : ℕ) := co * (2 * reqQ.length + 1 +
    ((cert.stateCodec.enc ({} : SFEState 1 (List Bool))).length +
      cg * (2 * k + 6) ^ dg + cert.growth reqDel) + 1) ^ do_
  have hupd {α : Type} (f : Fin 1 → α) (v : α) : (fun _ => v) = Function.update f 0 v :=
    funext fun j => by rw [Fin.eq_zero j, Function.update_self]
  have hbound : ∀ k : ℕ, 2 ^ k ≤ B k := by
    intro k
    let x : List Bool := List.replicate k false
    let reqIn := pPort.query (0, .input x)
    let s₁ : SFEState 1 (List Bool) := { inputs := fun _ => some x }
    let s₂ : SFEState 1 (List Bool) := { inputs := fun _ => some x, delivered := fun _ => true }
    have hreqIn : reqIn.length ≤ 2 * k + 5 := by
      have h0 : (encFinEnum (Fin 1) 0).length = 0 := by decide
      have hqIn : (sfeBitsIn.query (.input x)).length = k + 1 := by simp [sfeBitsIn, x]
      enc_len [reqIn, pPort, WordPort.party, h0, hqIn]
    have hs₁ : (cert.stateCodec.enc s₁).length ≤
        (cert.stateCodec.enc ({} : SFEState 1 (List Bool))).length + cg * (2 * k + 6) ^ dg :=
      (cert.preserve_onInput reqIn {} (none, s₁) (by
        rw [show pPort.queryDecoder.decode reqIn = (0, .input x) from
          sfeBitsIn.party.queryDecoder.decode_enc _]
        simp only [fsfe, SFEState.input, s₁, StateT.run, ProbComp.eval_pure, PMF.support_pure,
          Option.isNone_none, ↓reduceIte, hupd (fun _ => none) (some x)]
        exact Set.mem_singleton _)).trans
        (Nat.add_le_add_left ((hgrowth reqIn).trans
          (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) dg))) _)
    have hs₂ : (cert.stateCodec.enc s₂).length ≤
        (cert.stateCodec.enc s₁).length + cert.growth reqDel :=
      cert.preserve_onBackdoor reqDel s₁ (.ack, s₂) (by
        rw [show (sfeBackPort 1).queryDecoder.decode reqDel = .deliver 0 from
          (sfeBackPort 1).queryDecoder.decode_enc _]
        simp only [fsfe, SFEState.backdoor, SFEState.allSubmitted, s₁, s₂, StateT.run,
          ProbComp.eval_pure, PMF.support_pure, Fin.forall_fin_one, Option.isSome_some,
          decide_true, Bool.not_false, Bool.and_self, ↓reduceIte, hupd (fun _ => false) true]
        exact Set.mem_singleton _)
    have hstep := hout (reqQ, cert.stateCodec.enc s₂)
      (pPort.reply (some (.output (List.replicate (2 ^ k) false))), cert.stateCodec.enc s₂) (by
        have hdec := cert.stateCodec.decode_enc (s₂ : (fsfe fExp).State)
        dsimp only [IdealFunctionality.wordStep, reqQ, pPort]
        rw [sfeBitsIn.party.queryDecoder.decode_enc, hdec]
        simp [fsfe, SFEState.input, SFEState.partyOutput, SFEState.eval?, s₂, fExp, x, StateT.run])
    have hrep : (pPort.reply (some (.output (List.replicate (2 ^ k) false)))).length =
        2 ^ k + 2 := by simp [pPort, WordPort.party, sfeBitsIn]
    have hlhs : 2 ^ k ≤ (encProd encBits encBits
        (pPort.reply (some (.output (List.replicate (2 ^ k) false))),
          cert.stateCodec.enc s₂)).length := by enc_len [hrep]
    have hinLen : (encProd encBits encBits (reqQ, cert.stateCodec.enc s₂)).length ≤
        2 * reqQ.length + 1 + ((cert.stateCodec.enc ({} : SFEState 1 (List Bool))).length +
          cg * (2 * k + 6) ^ dg + cert.growth reqDel) := by enc_len
    exact hlhs.trans (hstep.trans (Nat.mul_le_mul_left co (Nat.pow_le_pow_left (by omega) do_)))
  have hpoly : Cslib.PolynomiallyBounded B := by dsimp only [B]; fun_prop
  exact Nat.not_lt_of_ge (hbound _) hpoly.eventually_lt_two_pow.exists.choose_spec

end Cslib.Crypto.Protocols.UC

end
