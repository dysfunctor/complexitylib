/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.ProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState.Core
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.WordState.PolyTime
import CslibFrontier.Tactic.RealizePPT

/-!
# State Codecs and Uniform Strict Oracle-PPT Handlers for `comAndHybridWord`

Defines total binary `Decoder` codecs for `ProverProofState` and `ComAndHybridWordState` (reusing
`ComAndWordInternal.encVerifierProofState` and `ComAndWordInternal.verifierProofDecoder` from
`ComAnd.WordState.Core` and the shared `VerifyStatus` codec, `VerifierProofState`, and `sampleBits`
certificates from `ComAnd.WordState.PolyTime`), and proves that the lowered party and outer-network
handlers of `comAndHybridWord cap` (`partyHandleWord` and `netHandleWord`) are uniform strict oracle
PPT over `hcomPartyPort`, `hcomAndPartyPort`, and `comAndNetPort`.

The three `κ`-repetition subroutine loops (`senderPairLoopWord`, `checkAuxComLoopWord`,
`verifyAuxLoopWord`) are certified uniformly via `IsOraclePPTOn.iterateWith_of_bounded_growth` on
a unary counter paired with a bounded-length accumulator (`Unit`, `Bool`, or `VerifyStatus`).
State-growth, request-cost, reply-length, and composed-protocol certificates are assembled in
`ComAnd.ProtocolWord`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ComAndProtocolWord.encProverProofState`,
  `proverProofDecoder`, `proverProofEquiv`: tagged binary encoding, total decoder, and sum
  equivalence for `ProverProofState`.
* `Cslib.Crypto.Protocols.UC.ComAndProtocolWord.encComAndHybridWordState`,
  `comAndHybridWordStateDecoder`: framed binary encoding and total decoder for
  `ComAndHybridWordState`.

## Main results

* `Cslib.Crypto.Protocols.UC.ComAndProtocolWord.computable_extCap`: `extCap cap` is computable in
  polynomial time (`encUnary → encNat`) whenever `cap` is.
* `Cslib.Crypto.Protocols.UC.ComAndProtocolWord.oppt_partyHandleWord`: lowered `partyHandleWord`
  activations are uniform strict oracle PPT over `hcomPartyPort` and `hcomAndPartyPort`.
* `Cslib.Crypto.Protocols.UC.ComAndProtocolWord.oppt_netHandleWord`: lowered `netHandleWord`
  activations are uniform strict oracle PPT over `hcomPartyPort` and `comAndNetPort`.

## Scope and guarantees

All declarations operate inside this library's two-party, static-corruption, pull-based word-port
UC model (`WordInterface.lean`, `PPT.lean`); no equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.ComAndProtocolWord

open Turing.MultiTapeTM Cslib.Probability ComAndWordInternal

/-! ### Binary codecs for `ProverProofState` and `ComAndHybridWordState` -/

/-- Tagged binary encoding, total decoder, and sum equivalence for `ProverProofState`. -/
dec_inductive encProverProofState proverProofDecoder proverProofEquiv : ProverProofState where
  | idle
  | committed : Decoder.nat, Decoder.nat, Decoder.bits
  | responded : Decoder.nat, Decoder.nat

/-- Framed binary encoding and total decoder for `ComAndHybridWordState`, reusing
`ComAndWordInternal.verifierProofDecoder` for the verifier association lists. -/
dec_structure encComAndHybridWordState comAndHybridWordStateDecoder : ComAndHybridWordState where
  bits0 : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  bits1 : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  prover0 : (Decoder.list (Decoder.nat.pair proverProofDecoder)),
  prover1 : (Decoder.list (Decoder.nat.pair proverProofDecoder)),
  verifier0 : (Decoder.list (Decoder.nat.pair verifierProofDecoder)),
  verifier1 : (Decoder.list (Decoder.nat.pair verifierProofDecoder))

/-- `extCap cap` is computable in polynomial time from unary `κ` to binary `encNat` whenever `cap`
is. -/
theorem computable_extCap {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    ComputableInPolyTime (extCap cap) encUnary encNat := by
  have hκ : ComputableInPolyTime (fun κ : ℕ => κ) encUnary encNat := .unary_to_binary
  realize_ppt [extCap]

/-! ### Unified handler context and local encodings -/

private abbrev subIf := WordInterface.net hcomPartyPort
private abbrev low {α : Type} (b : ℕ) (p : ProbOracleComp HCom2PartySpec α) :=
  ProbOracleComp.lowerWith subIf b p
private abbrev OPPT {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (f : α → FunctionOracleComp subIf.Channel β) := IsOraclePPTOn ea eb f
private abbrev encPartyOut := encProd hcomAndPartyPort.reply encComAndHybridWordState
private abbrev encNetOut := encProd comAndNetPort.reply encComAndHybridWordState

private structure HybArgs where
  party : Fin 2
  idA : ℕ
  idB : ℕ
  idD : ℕ
  bit : Bool
  ids : List ℕ
  es : List Bool

private structure HybCtx where
  param : PPTParam 2
  capVal : ℕ
  extCapVal : ℕ
  state : ComAndHybridWordState
  args : HybArgs

noncomputable section

private abbrev encP : PPTParam 2 ↪ List Bool := encPPTParam 2
private abbrev encF2 : Fin 2 ↪ List Bool := encFinEnum (Fin 2)

private enc_structure encHybArgs : HybArgs where
  party : encF2, idA : encNat, idB : encNat, idD : encNat,
  bit : encBool, ids : (encList encNat), es : encBits

private enc_structure encHybCtx : HybCtx where
  param : encP, capVal : encNat, extCapVal : encNat,
  state : encComAndHybridWordState, args : encHybArgs

end

attribute [local fun_prop]
  encHybArgs_party_polyTime encHybArgs_idA_polyTime encHybArgs_idB_polyTime encHybArgs_idD_polyTime
  encHybArgs_bit_polyTime encHybArgs_ids_polyTime encHybArgs_es_polyTime encHybArgs_mk_polyTime
  encHybCtx_param_polyTime encHybCtx_capVal_polyTime encHybCtx_extCapVal_polyTime
  encHybCtx_state_polyTime encHybCtx_args_polyTime encHybCtx_mk_polyTime
  ComAndWordInternal.computable_verifier_challenged
  ComAndWordInternal.computable_verifier_verified
  ComAndWordInternal.computable_fin2_eq0 ComAndWordInternal.computable_decide_mem
  WordPort.lowerWith_pure

/-! ### Polynomial-time state accessors, layout helpers, and reply extractors -/

@[local fun_prop] private theorem computable_fin2_opp :
    ComputableInPolyTime (fun i : Fin 2 => 1 - i) encF2 encF2 := .of_finite _

@[local fun_prop] private theorem computable_prover_ann? :
    ComputableInPolyTime ProverProofState.ann? encProverProofState
      (encSilentOption (encProd encNat encNat)) := by
  have h := encProverProofState_elim_polyTime
    (encP := encUnit) (encE := encSilentOption (encProd encNat encNat))
    (g0 := fun _ : Unit × Unit => (none : Option (ℕ × ℕ)))
    (g1 := fun p : Unit × (ℕ × ℕ × List Bool) => some (p.2.1, p.2.2.1))
    (g2 := fun p : Unit × (ℕ × ℕ) => some p.2)
    (.const none) (by realize_ppt) (by realize_ppt)
  exact (h.comp ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun st => by
    cases st <;> (simp; rfl)

@[local fun_prop] private theorem computable_prover_isIdle :
    ComputableInPolyTime (fun st : ProverProofState => decide (st = .idle))
      encProverProofState encBool := by
  have h := encProverProofState_elim_polyTime (encP := encUnit) (encE := encBool)
    (g0 := fun _ : Unit × Unit => true)
    (g1 := fun _ : Unit × (ℕ × ℕ × List Bool) => false)
    (g2 := fun _ : Unit × (ℕ × ℕ) => false)
    (.const true) (.const false) (.const false)
  exact (h.comp ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun st => by
    cases st <;> (simp; rfl)

@[local fun_prop] private theorem computable_proverInBounds :
    ComputableInPolyTime (fun p : ℕ × ProverProofState => proverInBounds p.1 p.2)
      (encProd encNat encProverProofState) encBool :=
  (encProverProofState_elim_polyTime
    (g0 := fun _ : ℕ × Unit => true)
    (g1 := fun p : ℕ × (ℕ × ℕ × List Bool) =>
      let (idA, idB, _) := p.2; decide (idA < p.1) && decide (idB < p.1))
    (g2 := fun p : ℕ × (ℕ × ℕ) => decide (p.2.1 < p.1) && decide (p.2.2 < p.1))
    (.const true) (by realize_ppt) (by realize_ppt)).of_enc_eq fun ⟨_, st⟩ => by
      cases st <;> rfl

@[local fun_prop] private theorem computable_verifierInBounds :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × VerifierProofState =>
        verifierInBounds p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encUnary) encVerifierProofState) encBool :=
  (verifierProof_elim_polyTime (γ := ℕ × ℕ) (eg := encProd encNat encUnary) (ed := encBool)
    (f0 := fun _ => true) (fA := fun _ => true)
    (fV := fun ck ab => decide (ab.1 < ck.1) && decide (ab.2 < ck.1))
    (fC := fun ck abe =>
      decide (abe.1.1 < ck.1) && decide (abe.1.2 < ck.1) && decide (abe.2.length = ck.2))
    (.const true) (.const true) (by realize_ppt) (by realize_ppt)).of_enc_eq fun ⟨_, st⟩ => by
      cases st <;> rfl

@[local fun_prop] private theorem computable_bitAt {γ : Type} {eg : γ ↪ List Bool}
    {c id : γ → ℕ} {s : γ → ComAndHybridWordState} {i : γ → Fin 2}
    (hc : ComputableInPolyTime c eg encNat)
    (hs : ComputableInPolyTime s eg encComAndHybridWordState)
    (hi : ComputableInPolyTime i eg encF2) (hid : ComputableInPolyTime id eg encNat) :
    ComputableInPolyTime (fun x => (s x).bitAt (c x) (i x) (id x))
      eg (encSilentOption encBool) := by
  realize_ppt [ComAndHybridWordState.bitAt, ComAndHybridWordState.bitsList]

@[local fun_prop] private theorem computable_setBit {γ : Type} {eg : γ ↪ List Bool}
    {s : γ → ComAndHybridWordState} {i : γ → Fin 2} {id : γ → ℕ} {b : γ → Bool}
    (hs : ComputableInPolyTime s eg encComAndHybridWordState)
    (hi : ComputableInPolyTime i eg encF2) (hid : ComputableInPolyTime id eg encNat)
    (hb : ComputableInPolyTime b eg encBool) :
    ComputableInPolyTime (fun x => (s x).setBit (i x) (id x) (b x))
      eg encComAndHybridWordState := by
  realize_ppt [ComAndHybridWordState.setBit]

@[local fun_prop] private theorem computable_proverAt {γ : Type} {eg : γ ↪ List Bool}
    {c idD : γ → ℕ} {s : γ → ComAndHybridWordState} {i : γ → Fin 2}
    (hc : ComputableInPolyTime c eg encNat)
    (hs : ComputableInPolyTime s eg encComAndHybridWordState)
    (hi : ComputableInPolyTime i eg encF2) (hd : ComputableInPolyTime idD eg encNat) :
    ComputableInPolyTime (fun x => (s x).proverAt (c x) (i x) (idD x))
      eg encProverProofState := by
  realize_ppt [ComAndHybridWordState.proverAt, ComAndHybridWordState.proverList]

@[local fun_prop] private theorem computable_setProver {γ : Type} {eg : γ ↪ List Bool}
    {s : γ → ComAndHybridWordState} {i : γ → Fin 2} {idD : γ → ℕ} {st : γ → ProverProofState}
    (hs : ComputableInPolyTime s eg encComAndHybridWordState)
    (hi : ComputableInPolyTime i eg encF2) (hd : ComputableInPolyTime idD eg encNat)
    (hst : ComputableInPolyTime st eg encProverProofState) :
    ComputableInPolyTime (fun x => (s x).setProver (i x) (idD x) (st x))
      eg encComAndHybridWordState := by
  realize_ppt [ComAndHybridWordState.setProver]

@[local fun_prop] private theorem computable_verifierAt {γ : Type} {eg : γ ↪ List Bool}
    {c κ idD : γ → ℕ} {s : γ → ComAndHybridWordState} {i : γ → Fin 2}
    (hc : ComputableInPolyTime c eg encNat) (hκ : ComputableInPolyTime κ eg encUnary)
    (hs : ComputableInPolyTime s eg encComAndHybridWordState)
    (hi : ComputableInPolyTime i eg encF2) (hd : ComputableInPolyTime idD eg encNat) :
    ComputableInPolyTime (fun x => (s x).verifierAt (c x) (κ x) (i x) (idD x))
      eg encVerifierProofState := by
  realize_ppt [ComAndHybridWordState.verifierAt, ComAndHybridWordState.verifierList]

@[local fun_prop] private theorem computable_setVerifier {γ : Type} {eg : γ ↪ List Bool}
    {s : γ → ComAndHybridWordState} {i : γ → Fin 2} {idD : γ → ℕ} {st : γ → VerifierProofState}
    (hs : ComputableInPolyTime s eg encComAndHybridWordState)
    (hi : ComputableInPolyTime i eg encF2) (hd : ComputableInPolyTime idD eg encNat)
    (hst : ComputableInPolyTime st eg encVerifierProofState) :
    ComputableInPolyTime (fun x => (s x).setVerifier (i x) (idD x) (st x))
      eg encComAndHybridWordState := by
  realize_ppt [ComAndHybridWordState.setVerifier]

@[local fun_prop] private theorem computable_andRSlot' {γ : Type} {eg : γ ↪ List Bool}
    {c κ idD r : γ → ℕ} (hc : ComputableInPolyTime c eg encNat)
    (hκ : ComputableInPolyTime κ eg encUnary) (hd : ComputableInPolyTime idD eg encNat)
    (hr : ComputableInPolyTime r eg encUnary) :
    ComputableInPolyTime (fun x => andRSlot (c x) (κ x) (idD x) (r x)) eg encNat := by
  have _ := ComputableInPolyTime.unary_to_binary.comp hκ
  have _ := ComputableInPolyTime.unary_to_binary.comp hr
  realize_ppt [andRSlot]

@[local fun_prop] private theorem computable_andUSlot' {γ : Type} {eg : γ ↪ List Bool}
    {c κ idD r : γ → ℕ} (hc : ComputableInPolyTime c eg encNat)
    (hκ : ComputableInPolyTime κ eg encUnary) (hd : ComputableInPolyTime idD eg encNat)
    (hr : ComputableInPolyTime r eg encUnary) :
    ComputableInPolyTime (fun x => andUSlot (c x) (κ x) (idD x) (r x)) eg encNat := by
  have _ := ComputableInPolyTime.unary_to_binary.comp hκ
  have _ := ComputableInPolyTime.unary_to_binary.comp hr
  realize_ppt [andUSlot]

@[local fun_prop] private theorem computable_andLin1' {γ : Type} {eg : γ ↪ List Bool}
    {c κ idD idA r : γ → ℕ} {e : γ → Bool} (hc : ComputableInPolyTime c eg encNat)
    (hκ : ComputableInPolyTime κ eg encUnary) (hd : ComputableInPolyTime idD eg encNat)
    (ha : ComputableInPolyTime idA eg encNat) (hr : ComputableInPolyTime r eg encUnary)
    (he : ComputableInPolyTime e eg encBool) :
    ComputableInPolyTime (fun x => andLin1 (c x) (κ x) (idD x) (idA x) (r x) (e x))
      eg (encList encNat) := by
  realize_ppt [andLin1]

@[local fun_prop] private theorem computable_andLin2' {γ : Type} {eg : γ ↪ List Bool}
    {c κ idD idB r : γ → ℕ} {e t : γ → Bool} (hc : ComputableInPolyTime c eg encNat)
    (hκ : ComputableInPolyTime κ eg encUnary) (hd : ComputableInPolyTime idD eg encNat)
    (hb : ComputableInPolyTime idB eg encNat) (hr : ComputableInPolyTime r eg encUnary)
    (he : ComputableInPolyTime e eg encBool) (ht : ComputableInPolyTime t eg encBool) :
    ComputableInPolyTime (fun x => andLin2 (c x) (κ x) (idD x) (idB x) (r x) (e x) (t x))
      eg (encList encNat) := by
  realize_ppt [andLin2]

@[local fun_prop] private theorem computable_openedBit? :
    ComputableInPolyTime openedBit? hcomPartyPort.reply (encSilentOption encBool) := by
  have hIn : ComputableInPolyTime (fun o : HComOutput =>
      match o with | .openedLin _ v => some v | _ => none)
      encHComOutput (encSilentOption encBool) :=
    ((encHComOutput_elim_polyTime (encP := encUnit) (encE := encSilentOption encBool)
      (g0 := fun _ : Unit × ℕ => (none : Option Bool))
      (g1 := fun p : Unit × (List ℕ × Bool) => some p.2.2)
      (g2 := fun _ : Unit × Unit => (none : Option Bool))
      (.const none) (by realize_ppt) (.const none)).comp
      ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun o => by cases o <;> rfl
  let g : Option HComOutput → HComOutput → Option Bool := fun _ o =>
    match o with | .openedLin _ v => some v | _ => none
  have hbody : ComputableInPolyTime (fun p : Option HComOutput × HComOutput => g p.1 p.2)
      (encProd hcomPartyPort.reply hcomIn.reply) (encSilentOption encBool) :=
    hIn.comp (ComputableInPolyTime.snd hcomPartyPort.reply encHComOutput)
  have helim := ComputableInPolyTime.optionElimWithInput
    (ComputableInPolyTime.id' (encIn := hcomPartyPort.reply))
    (.const (encIn := hcomPartyPort.reply) (encOut := encSilentOption encBool) none) hbody
  exact helim.of_enc_eq fun o => by rcases o with _ | (_ | _ | _) <;> rfl

@[local fun_prop] private theorem computable_optHCom_beq :
    ComputableInPolyTime (fun p : Option HComOutput × Option HComOutput => p.1 == p.2)
      (encProd hcomPartyPort.reply hcomPartyPort.reply) encBool := by
  change ComputableInPolyTime _
    (encProd (encSilentOption encHComOutput) (encSilentOption encHComOutput)) encBool
  realize_ppt

@[local fun_prop] private theorem computable_bitsAndTriple :
    ComputableInPolyTime (fun p : (Option Bool × Option Bool) × Option Bool =>
        match p.1.1, p.1.2, p.2 with
        | some a, some b, some d => decide (d = (a && b))
        | _, _, _ => false)
      (encProd (encProd (encSilentOption encBool) (encSilentOption encBool))
        (encSilentOption encBool)) encBool := .of_finite _

/-! ### Generic oracle-PPT combinators and subroutine loops -/

private theorem lowerWith_iterate {α : Type} (lim : ℕ)
    (step : α → ProbOracleComp HCom2PartySpec α) (init : α) (m : ℕ) :
    low lim (OracleComp.iterate m step init) =
      OracleComp.iterate m (fun st => low lim (step st)) init := by
  induction m with
  | zero => exact ProbOracleComp.lowerWith_pure _ _ _
  | succ m ih =>
    rw [congrArg (low lim) (OracleComp.iterate_succ m step init)]
    exact (ProbOracleComp.lowerWith_bind subIf lim (OracleComp.iterate m step init) step).trans
      (by dsimp only [low] at ih; rw [ih]; exact (OracleComp.iterate_succ m _ init).symm)

private theorem oppt_indexedLoop {γ α : Type} {eg : γ ↪ List Bool} {ea : α ↪ List Bool}
    {lim count : γ → ℕ} {body : γ → ℕ → α → ProbOracleComp HCom2PartySpec α}
    (init : α) (B : ℕ) (hB : ∀ a, (ea a).length ≤ B)
    (hcount : ComputableInPolyTime count eg encUnary)
    (hbody : OPPT (encProd eg (encProd encUnary ea)) ea
      fun z => low (lim z.1) (body z.1 z.2.1 z.2.2)) :
    OPPT eg ea fun g => low (lim g) (indexedLoop (body g) init (count g)) := by
  let eSt := encProd encUnary ea
  have hk : ComputableInPolyTime (fun z : γ × (ℕ × α) => z.2.1 + 1)
      (encProd eg eSt) encUnary := by realize_ppt
  have hstep : OPPT (encProd eg eSt) eSt
      fun z => low (lim z.1) (indexedStep (body z.1) z.2) :=
    (hbody.pair' hk).of_eq fun z => by
      dsimp only [low, subIf, indexedStep, ProbOracleComp.lowerWith]
      rw [ProbOracleComp.simulate_map]
  have hiter := IsOraclePPTOn.iterateWith_of_bounded_growth
    (stateEncoding := eSt) (initial := fun _ => (0, init)) (count := count)
    (step := fun g st => low (lim g) (indexedStep (body g) st))
    hcount (.const (0, init)) hstep (growth := fun _ => B + 2) (.const (B + 2))
    fun _ st _ hnext => by
      dsimp only [low, indexedStep, ProbOracleComp.lowerWith] at hnext
      rw [ProbOracleComp.simulate_map] at hnext
      obtain ⟨a', -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      have ha' := hB a'
      change (encProd encUnary ea (st.1 + 1, a')).length ≤
        (encProd encUnary ea (st.1, st.2)).length + (B + 2)
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      omega
  refine (hiter.map (ComputableInPolyTime.snd encUnary ea)).of_eq fun g => ?_
  dsimp only [indexedLoop, low, ProbOracleComp.lowerWith]
  rw [ProbOracleComp.simulate_map]
  exact congrArg (Prod.snd <$> ·)
    (lowerWith_iterate (lim g) (indexedStep (body g)) (0, init) (count g)).symm

private theorem oppt_query {γ : Type} {eg : γ ↪ List Bool}
    {lim : γ → ℕ} {q : γ → Fin 2 × HComInput}
    (hq : ComputableInPolyTime q eg hcomPartyPort.query)
    (hlim : ComputableInPolyTime lim eg encUnary) :
    OPPT eg hcomPartyPort.reply fun g =>
      low (lim g) (ProbOracleComp.query (spec := HCom2PartySpec) (q g)) :=
  hcomPartyPort.isOraclePPTOn_netCall hq hlim

private theorem oppt_pollHComWord {γ : Type} {eg : γ ↪ List Bool}
    {lim : γ → ℕ} {i : γ → Fin 2} {q : γ → HComInput} {s : γ → ComAndHybridWordState}
    (hlim : ComputableInPolyTime lim eg encUnary) (hi : ComputableInPolyTime i eg encF2)
    (hq : ComputableInPolyTime q eg encHComInput)
    (hs : ComputableInPolyTime s eg encComAndHybridWordState) :
    OPPT eg encPartyOut fun g => low (lim g) (pollHComWord (i g) (q g) (s g)) :=
  hcomPartyPort.lowerWith_bind (oppt_query (hi.prod hq) hlim)
    (hcomPartyPort.lowerWith_pure (by realize_ppt))

private theorem oppt_commitCheckStep {γ δ : Type} {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {lim : γ → ℕ} {v : γ → Fin 2} {slot : γ → ℕ} {ok : γ → Bool}
    {k : γ × Bool → ProbOracleComp HCom2PartySpec δ}
    (hlim : ComputableInPolyTime lim eg encUnary) (hv : ComputableInPolyTime v eg encF2)
    (hslot : ComputableInPolyTime slot eg encNat) (hok : ComputableInPolyTime ok eg encBool)
    (hk : OPPT (encProd eg encBool) ed fun z => low (lim z.1) (k z)) :
    OPPT eg ed fun g => low (lim g) (do
      let o ← ProbOracleComp.query (spec := HCom2PartySpec) (v g, .queryCommit (slot g))
      k (g, ok g && o == some (.committed (slot g)))) := by
  have hq : ComputableInPolyTime (fun g => (v g, HComInput.queryCommit (slot g)))
      eg hcomPartyPort.query := by realize_ppt
  have hprep : ComputableInPolyTime
      (fun p : γ × Option HComOutput =>
        (p.1, ok p.1 && p.2 == some (HComOutput.committed (slot p.1))))
      (encProd eg hcomPartyPort.reply) (encProd eg encBool) := by realize_ppt
  exact hcomPartyPort.lowerWith_bind (oppt_query hq hlim) (hk.preprocess hprep)

private theorem oppt_transport_snd_elim {α β γ δ : Type} {ea : α ↪ List Bool}
    {eb : β ↪ List Bool} {es : δ ↪ List Bool} {ec : γ ↪ List Bool}
    (eqv : β ≃ δ) (heqv : ComputableInPolyTime eqv eb es)
    {F : α × δ → FunctionOracleComp subIf.Channel γ}
    (h : OPPT (encProd ea es) ec F) :
    OPPT (encProd ea eb) ec fun p => F (p.1, eqv p.2) :=
  IsOraclePPTOn.transport_snd eqv heqv (h.of_eq fun ⟨_, s⟩ => by simp only [Equiv.apply_symm_apply])

private theorem oppt_abortGuard {γ δ : Type} {eg : γ ↪ List Bool} {ed : δ ↪ List Bool}
    {lim : γ → ℕ} {v : γ → Fin 2} {sentinel : γ → ℕ}
    {fail : γ → δ} {k : γ → ProbOracleComp HCom2PartySpec δ}
    (hlim : ComputableInPolyTime lim eg encUnary) (hv : ComputableInPolyTime v eg encF2)
    (hsent : ComputableInPolyTime sentinel eg encNat) (hfail : ComputableInPolyTime fail eg ed)
    (hk : OPPT eg ed fun g => low (lim g) (k g)) :
    OPPT eg ed fun g => low (lim g) (do
      let ab ← ProbOracleComp.query (spec := HCom2PartySpec) (v g, .queryCommit (sentinel g))
      if ab == some .aborted then pure (fail g) else k g) := by
  have hq : ComputableInPolyTime (fun g => (v g, HComInput.queryCommit (sentinel g)))
      eg hcomPartyPort.query := by realize_ppt
  have hc : ComputableInPolyTime (fun p : γ × Option HComOutput => p.2 == some HComOutput.aborted)
      (encProd eg hcomPartyPort.reply) encBool := by realize_ppt
  exact hcomPartyPort.lowerWith_bind (oppt_query hq hlim)
    (hcomPartyPort.lowerWith_cond hc
      (hcomPartyPort.lowerWith_pure (hfail.comp (.fst _ _))) (hk.preprocess (.fst _ _)))

private theorem oppt_senderPairLoop {γ : Type} {eg : γ ↪ List Bool}
    {lim count : γ → ℕ} {p : γ → Fin 2} {q₁ q₂ : γ → ℕ → HComInput}
    (hlim : ComputableInPolyTime lim eg encUnary)
    (hcount : ComputableInPolyTime count eg encUnary)
    (hp : ComputableInPolyTime p eg encF2)
    (hq₁ : ComputableInPolyTime (fun z : γ × ℕ => q₁ z.1 z.2) (encProd eg encUnary) encHComInput)
    (hq₂ : ComputableInPolyTime (fun z : γ × ℕ => q₂ z.1 z.2) (encProd eg encUnary) encHComInput) :
    OPPT eg encUnit fun g => low (lim g) (senderPairLoopWord (p g) (q₁ g) (q₂ g) (count g)) := by
  have hbody0 : OPPT (encProd eg encUnary) encUnit fun z =>
      low (lim z.1) (senderPairBody (p z.1) (q₁ z.1) (q₂ z.1) z.2 ()) :=
    hcomPartyPort.lowerWith_bind
      (oppt_query ((hp.comp (.fst _ _)).prod hq₁) (hlim.comp (.fst _ _)))
      (hcomPartyPort.lowerWith_queryPure ((hlim.comp (.fst _ _)).comp (.fst _ _))
        (((hp.comp (.fst _ _)).prod hq₂).comp (.fst _ _)) (.const ()))
  exact oppt_indexedLoop () 0 (fun _ => Nat.le_refl 0) hcount
    (hbody0.preprocess ((ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.fst _ _).comp (.snd _ _))))

private theorem oppt_checkAuxComLoop :
    OPPT encHybCtx encBool fun x =>
      low x.param.replyBound (checkAuxComLoopWord (1 - x.args.party) x.capVal
        x.param.secParam x.args.idD x.param.secParam) := by
  refine oppt_indexedLoop true 1 (fun b => by cases b <;> decide) (by realize_ppt) ?_
  refine hcomPartyPort.lowerWith_cond (by realize_ppt)
    (hcomPartyPort.lowerWith_pure (.const false)) ?_
  have h2 := oppt_commitCheckStep
    (eg := encProd (encProd encHybCtx (encProd encUnary encBool)) encBool) (ed := encBool)
    (lim := fun w => w.1.1.param.replyBound)
    (v := fun w => 1 - w.1.1.args.party)
    (slot := fun w => andUSlot w.1.1.capVal w.1.1.param.secParam w.1.1.args.idD w.1.2.1)
    (ok := fun w => w.2) (k := fun z => pure z.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (.snd _ _)
    (hcomPartyPort.lowerWith_pure (.snd _ _))
  exact (oppt_commitCheckStep
    (eg := encProd encHybCtx (encProd encUnary encBool)) (ed := encBool)
    (lim := fun z => z.1.param.replyBound)
    (v := fun z => 1 - z.1.args.party)
    (slot := fun z => andRSlot z.1.capVal z.1.param.secParam z.1.args.idD z.2.1)
    (ok := fun _ => true) (by realize_ppt) (by realize_ppt) (by realize_ppt) (.const true) h2).of_eq
    fun z => by simp only [Bool.true_and]

private theorem oppt_verifyAuxLoop :
    OPPT encHybCtx encVerifyStatus fun x =>
      low x.param.replyBound (verifyAuxLoopWord (1 - x.args.party) x.capVal
        x.param.secParam x.args.idD x.args.idA x.args.idB x.args.es x.param.secParam) := by
  let eIn := encProd encHybCtx (encProd encUnary encVerifyStatus)
  have hRej : ComputableInPolyTime (fun st : VerifyStatus => st == .rejected)
      encVerifyStatus encBool := .of_finite _
  have hMerge : ComputableInPolyTime (fun p : VerifyStatus × Option Bool =>
      match p.2 with | some false => p.1 | some true => .rejected | none => .waiting)
      (encProd encVerifyStatus (encSilentOption encBool)) encVerifyStatus := .of_finite _
  have hSt : ComputableInPolyTime
      (fun z : (((HybCtx × (ℕ × VerifyStatus)) × Option HComOutput) × Bool) × Option HComOutput =>
        z.1.1.1.2.2)
      (encProd (encProd (encProd eIn hcomPartyPort.reply) encBool) hcomPartyPort.reply)
      encVerifyStatus := by realize_ppt
  have hSecond : OPPT (encProd (encProd eIn hcomPartyPort.reply) encBool) encVerifyStatus fun p =>
      low p.1.1.1.param.replyBound (do
        let o2 ← ProbOracleComp.query (spec := HCom2PartySpec)
          (1 - p.1.1.1.args.party, .queryOpen (andLin2 p.1.1.1.capVal p.1.1.1.param.secParam
            p.1.1.1.args.idD p.1.1.1.args.idB p.1.1.2.1
            (p.1.1.1.args.es.getD p.1.1.2.1 false) p.2))
        pure (match openedBit? o2 with
          | some false => p.1.1.2.2 | some true => .rejected | none => .waiting)) :=
    hcomPartyPort.lowerWith_bind (oppt_query (by realize_ppt) (by realize_ppt))
      (hcomPartyPort.lowerWith_pure
        (hMerge.comp (hSt.prod (computable_openedBit?.comp (.snd _ _)))))
  refine oppt_indexedLoop (ea := encVerifyStatus) VerifyStatus.accepted 2
    (fun st => by cases st <;> decide) (by realize_ppt) ?_
  refine hcomPartyPort.lowerWith_cond (by realize_ppt)
    (hcomPartyPort.lowerWith_pure (.const VerifyStatus.rejected))
    (hcomPartyPort.lowerWith_bind (oppt_query (by realize_ppt) (by realize_ppt)) ?_)
  have hOpt : OPPT (encProd eIn hcomPartyPort.reply) encVerifyStatus fun w =>
      low w.1.1.param.replyBound ((openedBit? w.2).elim (pure VerifyStatus.waiting) fun t => do
        let o2 ← ProbOracleComp.query (spec := HCom2PartySpec)
          (1 - w.1.1.args.party, .queryOpen (andLin2 w.1.1.capVal w.1.1.param.secParam
            w.1.1.args.idD w.1.1.args.idB w.1.2.1 (w.1.1.args.es.getD w.1.2.1 false) t))
        pure (match openedBit? o2 with
          | some false => w.1.2.2 | some true => .rejected | none => .waiting)) :=
    subIf.isOraclePPTOn_lowerWith_optionCases encBool
      (computable_openedBit?.comp (.snd eIn hcomPartyPort.reply))
      hSecond (hcomPartyPort.lowerWith_pure (.const VerifyStatus.waiting))
  exact hOpt.of_eq fun w => by cases openedBit? w.2 <;> rfl

/-! ### Party-port and outer-network handler certificates -/

private theorem oppt_proveAnd :
    OPPT encHybCtx encPartyOut fun x =>
      low x.param.replyBound
        (if decide (x.state.proverAt x.capVal x.args.party x.args.idD = .idle) &&
            bitsAndHolds (x.state.bitAt x.capVal x.args.party)
              x.args.idA x.args.idB x.args.idD then do
          let b := (x.state.bitAt x.capVal x.args.party x.args.idB).getD false
          let rBits ← ProbOracleComp.sample (sampleBits x.param.secParam)
          senderPairLoopWord x.args.party
            (fun k => .commit (andRSlot x.capVal x.param.secParam x.args.idD k)
              (rBits.getD k false))
            (fun k => .commit (andUSlot x.capVal x.param.secParam x.args.idD k)
              (rBits.getD k false && b)) x.param.secParam
          pure (none, x.state.setProver x.args.party x.args.idD
            (.committed x.args.idA x.args.idB rBits))
        else pure (none, x.state)) := by
  refine hcomPartyPort.lowerWith_cond (by realize_ppt [bitsAndHolds]) ?_
    (hcomPartyPort.lowerWith_pure (by realize_ppt))
  refine hcomPartyPort.lowerWith_sampleBind (isPPTOn_sampleBits (by realize_ppt)) ?_
  exact hcomPartyPort.lowerWith_bind
    (oppt_senderPairLoop (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt))
    (hcomPartyPort.lowerWith_pure (by realize_ppt))

private theorem oppt_queryAnd :
    OPPT encHybCtx encPartyOut fun x =>
      let sender := 1 - x.args.party
      low x.param.replyBound (match x.state.verifierAt x.capVal x.param.secParam
          sender x.args.idD with
        | .verified idA' idB' =>
          if idA' = x.args.idA && idB' = x.args.idB then
            pure (some (.andVerified sender x.args.idA x.args.idB x.args.idD), x.state)
          else pollHComWord x.args.party (.queryCommit x.extCapVal) x.state
        | .aborted => pure (some .aborted, x.state)
        | .idle | .challenged _ _ _ =>
          pollHComWord x.args.party (.queryCommit x.extCapVal) x.state) := by
  let loc (x : HybCtx) : Option HComAndOutput :=
    match x.state.verifierAt x.capVal x.param.secParam (1 - x.args.party) x.args.idD with
    | .verified idA' idB' =>
      if idA' = x.args.idA && idB' = x.args.idB then
        some (.andVerified (1 - x.args.party) x.args.idA x.args.idB x.args.idD)
      else none
    | .aborted => some .aborted
    | .idle | .challenged _ _ _ => none
  have hvf : ComputableInPolyTime
      (fun x : HybCtx => x.state.verifierAt x.capVal x.param.secParam (1 - x.args.party) x.args.idD)
      encHybCtx encVerifierProofState := by realize_ppt
  have hloc : ComputableInPolyTime loc encHybCtx (encSilentOption encHComAndOutput) :=
    ((verifierProof_elim_polyTime (eg := encHybCtx) (ed := encSilentOption encHComAndOutput)
      (f0 := fun _ => none) (fA := fun _ => some .aborted)
      (fV := fun x ab => if ab.1 = x.args.idA && ab.2 = x.args.idB then
        some (.andVerified (1 - x.args.party) x.args.idA x.args.idB x.args.idD) else none)
      (fC := fun _ _ => none) (.const none) (.const (some HComAndOutput.aborted))
      (by realize_ppt) (.const none)).comp
      (ComputableInPolyTime.id'.prod hvf)).of_enc_eq fun x => by
        dsimp only [loc, Function.comp_apply]
        cases x.state.verifierAt x.capVal x.param.secParam (1 - x.args.party) x.args.idD <;> rfl
  have hPoll := oppt_pollHComWord
    (lim := fun x : HybCtx => x.param.replyBound) (i := fun x => x.args.party)
    (q := fun x => .queryCommit x.extCapVal) (s := fun x => x.state)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hSome : OPPT (encProd encHybCtx encHComAndOutput) encPartyOut fun p =>
      low p.1.param.replyBound (pure (some p.2, p.1.state)) :=
    hcomPartyPort.lowerWith_pure (by realize_ppt)
  have hOpt : OPPT encHybCtx encPartyOut fun x => low x.param.replyBound
      ((loc x).elim (pollHComWord x.args.party (.queryCommit x.extCapVal) x.state)
        (fun o => pure (some o, x.state))) :=
    subIf.isOraclePPTOn_lowerWith_optionCases encHComAndOutput hloc hSome hPoll
  exact hOpt.of_eq fun x => by
    dsimp only [loc]
    cases x.state.verifierAt x.capVal x.param.secParam (1 - x.args.party) x.args.idD with
    | idle | aborted | challenged _ _ _ => rfl
    | verified idA' idB' =>
      by_cases h : (decide (idA' = x.args.idA) && decide (idB' = x.args.idB)) = true <;> simp [h]

/-- Lowered `partyHandleWord` activations of `comAndHybridWord cap` are uniform strict oracle PPT
over `hcomPartyPort` and `hcomAndPartyPort` whenever `cap` is computable in polynomial time
(`encUnary → encNat`). -/
theorem oppt_partyHandleWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encComAndHybridWordState) hcomAndPartyPort.query)
      (encProd hcomAndPartyPort.reply encComAndHybridWordState) fun z =>
      ProbOracleComp.lowerWith (WordInterface.net hcomPartyPort) z.1.1.replyBound
        (partyHandleWord cap z.1.1.secParam C z.2.1 z.2.2 z.1.2) := by
  have hext := computable_extCap hcap
  have hCom : OPPT (encProd encHybCtx (encProd encNat encBool)) encPartyOut fun z =>
      low z.1.param.replyBound
        (if z.2.1 < z.1.capVal && (z.1.state.bitAt z.1.capVal z.1.args.party z.2.1).isNone then
          ProbOracleComp.query (spec := HCom2PartySpec) (z.1.args.party, .commit z.2.1 z.2.2) >>=
            fun _ => pure (none, z.1.state.setBit z.1.args.party z.2.1 z.2.2)
        else pure (none, z.1.state)) :=
    hcomPartyPort.lowerWith_cond (by realize_ppt)
      (hcomPartyPort.lowerWith_queryPure (by realize_ppt) (by realize_ppt) (by realize_ppt))
      (hcomPartyPort.lowerWith_pure (by realize_ppt))
  have hOpen : OPPT (encProd encHybCtx (encList encNat)) encPartyOut fun z =>
      low z.1.param.replyBound
        (if z.2.all (· < z.1.capVal) then
          ProbOracleComp.query (spec := HCom2PartySpec) (z.1.args.party, .openLin z.2) >>=
            fun _ => pure (none, z.1.state)
        else pure (none, z.1.state)) :=
    hcomPartyPort.lowerWith_cond (by realize_ppt)
      (hcomPartyPort.lowerWith_queryPure (by realize_ppt) (by realize_ppt) (by realize_ppt))
      (hcomPartyPort.lowerWith_pure (by realize_ppt))
  have hQC : OPPT (encProd encHybCtx encNat) encPartyOut fun z =>
      low z.1.param.replyBound (pollHComWord z.1.args.party
        (.queryCommit (if z.2 < z.1.capVal then z.2 else z.1.extCapVal)) z.1.state) :=
    oppt_pollHComWord (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hQO : OPPT (encProd encHybCtx (encList encNat)) encPartyOut fun z =>
      low z.1.param.replyBound (pollHComWord z.1.args.party
        (if z.2.all (· < z.1.capVal) then .queryOpen z.2 else .queryCommit z.1.extCapVal)
        z.1.state) :=
    oppt_pollHComWord (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hmkT : ComputableInPolyTime (fun z : HybCtx × (ℕ × ℕ × ℕ) => HybCtx.mk z.1.param z.1.capVal
        z.1.extCapVal z.1.state ⟨z.1.args.party, z.2.1, z.2.2.1, z.2.2.2, false, [], []⟩)
      (encProd encHybCtx (encProd encNat (encProd encNat encNat))) encHybCtx := by realize_ppt
  have hAll := IsOraclePPTOn.sumElimSnd hCom (IsOraclePPTOn.sumElimSnd hOpen
    (IsOraclePPTOn.sumElimSnd hQC (IsOraclePPTOn.sumElimSnd hQO
      (IsOraclePPTOn.sumElimSnd (oppt_proveAnd.preprocess hmkT)
        (oppt_queryAnd.preprocess hmkT)))))
  have hEq : ComputableInPolyTime hcomAndInputEquiv encHComAndInput
      (encSum (encProd encNat encBool) (encSum (encList encNat) (encSum encNat
        (encSum (encList encNat) (encSum (encProd encNat (encProd encNat encNat))
          (encProd encNat (encProd encNat encNat))))))) :=
    ComputableInPolyTime.of_eq fun x => by cases x <;> rfl
  have hprep : ComputableInPolyTime (fun z : (PPTParam 2 × ComAndHybridWordState) ×
        (Fin 2 × HComAndInput) => (HybCtx.mk z.1.1 (cap z.1.1.secParam)
          (extCap cap z.1.1.secParam) z.1.2 ⟨z.2.1, 0, 0, 0, false, [], []⟩, z.2.2))
      (encProd (encProd (encPPTParam 2) encComAndHybridWordState) hcomAndPartyPort.query)
      (encProd encHybCtx encHComAndInput) := by realize_ppt
  have hc : ComputableInPolyTime (fun z :
        (PPTParam 2 × ComAndHybridWordState) × (Fin 2 × HComAndInput) => decide (z.2.1 ∈ C))
      (encProd (encProd (encPPTParam 2) encComAndHybridWordState) hcomAndPartyPort.query)
      encBool := by realize_ppt
  have hpure : OPPT
      (encProd (encProd (encPPTParam 2) encComAndHybridWordState) hcomAndPartyPort.query)
      encPartyOut fun z => low z.1.1.replyBound (pure (none, z.1.2)) :=
    hcomPartyPort.lowerWith_pure (by realize_ppt)
  exact (IsOraclePPTOn.ite hc hpure
      ((oppt_transport_snd_elim hcomAndInputEquiv hEq hAll).preprocess hprep)).of_eq
    fun ⟨⟨_, _⟩, ⟨_, x⟩⟩ => by
    dsimp only [partyHandleWord]
    split_ifs <;> cases x <;> rfl

private theorem oppt_sendChallenge (C : Finset (Fin 2)) :
    OPPT encHybCtx encNetOut fun x =>
      low x.param.replyBound (let v := 1 - x.args.party
        if v ∈ C then pure (.challenge none, x.state)
        else match x.state.verifierAt x.capVal x.param.secParam x.args.party x.args.idD with
          | .challenged idA' idB' es =>
            if idA' = x.args.idA && idB' = x.args.idB then pure (.challenge (some es), x.state)
            else pure (.challenge none, x.state)
          | .idle =>
            let authOk := if x.args.party ∈ C then true
              else (x.state.proverAt x.capVal x.args.party x.args.idD).ann? ==
                some (x.args.idA, x.args.idB)
            if x.args.idA < x.capVal && x.args.idB < x.capVal &&
                x.args.idD < x.capVal && authOk then do
              let ab ← ProbOracleComp.query (spec := HCom2PartySpec) (v, .queryCommit x.extCapVal)
              if ab == some .aborted then pure (.challenge none, x.state)
              else do
                let oA ← ProbOracleComp.query (spec := HCom2PartySpec) (v, .queryCommit x.args.idA)
                let oB ← ProbOracleComp.query (spec := HCom2PartySpec) (v, .queryCommit x.args.idB)
                let oD ← ProbOracleComp.query (spec := HCom2PartySpec) (v, .queryCommit x.args.idD)
                let auxOk ← checkAuxComLoopWord v x.capVal x.param.secParam
                  x.args.idD x.param.secParam
                if oA == some (.committed x.args.idA) && oB == some (.committed x.args.idB) &&
                    oD == some (.committed x.args.idD) && auxOk then do
                  let es ← ProbOracleComp.sample (sampleBits x.param.secParam)
                  pure (.challenge (some es),
                    x.state.setVerifier x.args.party x.args.idD
                      (.challenged x.args.idA x.args.idB es))
                else pure (.challenge none, x.state)
            else pure (.challenge none, x.state)
          | .verified _ _ | .aborted => pure (.challenge none, x.state)) := by
  have hNone : OPPT encHybCtx encNetOut fun x =>
      low x.param.replyBound (pure (.challenge none, x.state)) :=
    hcomPartyPort.lowerWith_pure (by realize_ppt)
  let tail (u : HybCtx × Bool) := do
    let auxOk ← checkAuxComLoopWord (1 - u.1.args.party) u.1.capVal
      u.1.param.secParam u.1.args.idD u.1.param.secParam
    if u.2 && auxOk then do
      let es ← ProbOracleComp.sample (sampleBits u.1.param.secParam)
      pure (ComAndNetR.challenge (some es), u.1.state.setVerifier u.1.args.party u.1.args.idD
        (.challenged u.1.args.idA u.1.args.idB es))
    else pure (ComAndNetR.challenge none, u.1.state)
  have hFin : OPPT (encProd encHybCtx encBool) encNetOut
      fun u => low u.1.param.replyBound (tail u) :=
    hcomPartyPort.lowerWith_bind (oppt_checkAuxComLoop.preprocess (.fst _ _))
      (hcomPartyPort.lowerWith_cond (by realize_ppt)
        (hcomPartyPort.lowerWith_sampleBind (isPPTOn_sampleBits (by realize_ppt))
          (hcomPartyPort.lowerWith_pure (by realize_ppt)))
        (hcomPartyPort.lowerWith_pure (by realize_ppt)))
  have hStep (slot : HybCtx → ℕ) (hslot : ComputableInPolyTime slot encHybCtx encNat)
      {k : HybCtx × Bool → ProbOracleComp HCom2PartySpec (ComAndNetR × ComAndHybridWordState)}
      (hk : OPPT (encProd encHybCtx encBool) encNetOut fun u => low u.1.param.replyBound (k u)) :
      OPPT (encProd encHybCtx encBool) encNetOut fun u => low u.1.param.replyBound (do
        let o ← ProbOracleComp.query (1 - u.1.args.party, .queryCommit (slot u.1))
        k (u.1, u.2 && o == some (.committed (slot u.1)))) :=
    oppt_commitCheckStep (eg := encProd encHybCtx encBool) (ed := encNetOut)
      (lim := fun u => u.1.param.replyBound) (v := fun u => 1 - u.1.args.party)
      (slot := fun u => slot u.1) (ok := fun u => u.2) (k := fun p => k (p.1.1, p.2))
      (by realize_ppt) (by realize_ppt) (hslot.comp (.fst _ _)) (.snd _ _)
      (hk.preprocess (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _)))
  have hA : OPPT encHybCtx encNetOut fun x => low x.param.replyBound (do
      let oA ← ProbOracleComp.query (1 - x.args.party, .queryCommit x.args.idA)
      let oB ← ProbOracleComp.query (1 - x.args.party, .queryCommit x.args.idB)
      let oD ← ProbOracleComp.query (1 - x.args.party, .queryCommit x.args.idD)
      tail (x, oA == some (.committed x.args.idA) && oB == some (.committed x.args.idB) &&
        oD == some (.committed x.args.idD))) :=
    ((hStep (fun x => x.args.idA) (by realize_ppt)
      (hStep (fun x => x.args.idB) (by realize_ppt)
        (hStep (fun x => x.args.idD) (by realize_ppt) hFin))).preprocess
      (ComputableInPolyTime.id'.prod (.const true))).of_eq fun _ => by simp only [Bool.true_and]
  have hIdleCond : ComputableInPolyTime (fun x : HybCtx => x.args.idA < x.capVal &&
      x.args.idB < x.capVal && x.args.idD < x.capVal && (if x.args.party ∈ C then true
        else (x.state.proverAt x.capVal x.args.party x.args.idD).ann? ==
          some (x.args.idA, x.args.idB))) encHybCtx encBool := by realize_ppt
  have hChal : OPPT (encProd encHybCtx (encProd (encProd encNat encNat) encBits))
      encNetOut fun w => low w.1.param.replyBound (if w.2.1.1 = w.1.args.idA &&
        w.2.1.2 = w.1.args.idB then pure (.challenge (some w.2.2), w.1.state)
        else pure (.challenge none, w.1.state)) :=
    hcomPartyPort.lowerWith_cond (by realize_ppt)
      (hcomPartyPort.lowerWith_pure (by realize_ppt)) (hNone.preprocess (.fst _ _))
  exact hcomPartyPort.lowerWith_ite (by realize_ppt) hNone
    ((oppt_verifierProof_elim
      (fun x => x.state.verifierAt x.capVal x.param.secParam x.args.party x.args.idD)
      (by realize_ppt)
      (hcomPartyPort.lowerWith_cond hIdleCond
        (oppt_abortGuard (eg := encHybCtx) (ed := encNetOut) (lim := fun x => x.param.replyBound)
          (v := fun x => 1 - x.args.party) (sentinel := fun x => x.extCapVal)
          (fail := fun x => (.challenge none, x.state))
          (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) hA) hNone)
      hNone hNone hChal).of_eq fun x => by
        cases x.state.verifierAt x.capVal x.param.secParam x.args.party x.args.idD <;> rfl)

private theorem oppt_deliverChallenge (C : Finset (Fin 2)) :
    OPPT encHybCtx encNetOut fun x =>
      low x.param.replyBound
        (if x.args.party ∈ C then pure (.ack, x.state)
        else match x.state.proverAt x.capVal x.args.party x.args.idD with
          | .committed idA idB rBits =>
            if x.args.es.length = x.param.secParam then do
              let a := (x.state.bitAt x.capVal x.args.party idA).getD false
              senderPairLoopWord x.args.party
                (fun k => .openLin (andLin1 x.capVal x.param.secParam x.args.idD idA k
                  (x.args.es.getD k false)))
                (fun k => .openLin (andLin2 x.capVal x.param.secParam x.args.idD idB k
                  (x.args.es.getD k false) (rBits.getD k false ^^ (x.args.es.getD k false && a))))
                x.param.secParam
              pure (.ack, x.state.setProver x.args.party x.args.idD (.responded idA idB))
            else pure (.ack, x.state)
          | .idle | .responded _ _ => pure (.ack, x.state)) := by
  have hAck : OPPT encHybCtx encNetOut fun x => low x.param.replyBound (pure (.ack, x.state)) :=
    hcomPartyPort.lowerWith_pure (by realize_ppt)
  have hCom : OPPT (encProd encHybCtx (encProd encNat (encProd encNat encBits)))
      encNetOut fun u => low u.1.param.replyBound
        (if u.1.args.es.length = u.1.param.secParam then do
          let a := (u.1.state.bitAt u.1.capVal u.1.args.party u.2.1).getD false
          senderPairLoopWord u.1.args.party
            (fun k => .openLin (andLin1 u.1.capVal u.1.param.secParam u.1.args.idD u.2.1 k
              (u.1.args.es.getD k false)))
            (fun k => .openLin (andLin2 u.1.capVal u.1.param.secParam u.1.args.idD u.2.2.1 k
              (u.1.args.es.getD k false)
              (u.2.2.2.getD k false ^^ (u.1.args.es.getD k false && a))))
            u.1.param.secParam
          pure (.ack, u.1.state.setProver u.1.args.party u.1.args.idD (.responded u.2.1 u.2.2.1))
        else pure (.ack, u.1.state)) :=
    hcomPartyPort.lowerWith_ite (by realize_ppt)
      (hcomPartyPort.lowerWith_bind
        (oppt_senderPairLoop (by realize_ppt) (by realize_ppt) (by realize_ppt)
          (by realize_ppt) (by realize_ppt))
        (hcomPartyPort.lowerWith_pure (by realize_ppt)))
      (hcomPartyPort.lowerWith_pure (by realize_ppt))
  have hElim := IsOraclePPTOn.sumElimSnd (hAck.preprocess (.fst encHybCtx encUnit))
    (IsOraclePPTOn.sumElimSnd hCom (hAck.preprocess (.fst encHybCtx (encProd encNat encNat))))
  have hpa : ComputableInPolyTime
      (fun x : HybCtx => x.state.proverAt x.capVal x.args.party x.args.idD)
      encHybCtx encProverProofState := by realize_ppt
  have hprep : ComputableInPolyTime (fun x : HybCtx =>
      (x, proverProofEquiv (x.state.proverAt x.capVal x.args.party x.args.idD)))
      encHybCtx (encProd encHybCtx (encSum encUnit
        (encSum (encProd encNat (encProd encNat encBits)) (encProd encNat encNat)))) :=
    ComputableInPolyTime.id'.prod
      ((ComputableInPolyTime.of_eq (f := proverProofEquiv) fun st => by cases st <;> rfl).comp hpa)
  exact hcomPartyPort.lowerWith_ite (by realize_ppt) hAck
    ((hElim.preprocess hprep).of_eq fun x => by
      cases x.state.proverAt x.capVal x.args.party x.args.idD <;> rfl)

private theorem oppt_finishVerify (C : Finset (Fin 2)) :
    OPPT encHybCtx encNetOut fun x =>
      low x.param.replyBound (let v := 1 - x.args.party
        if v ∈ C then pure (.ack, x.state)
        else match x.state.verifierAt x.capVal x.param.secParam x.args.party x.args.idD with
          | .challenged idA idB es => do
            let ab ← ProbOracleComp.query (spec := HCom2PartySpec) (v, .queryCommit x.extCapVal)
            if ab == some .aborted then pure (.ack, x.state)
            else do
              let st ← verifyAuxLoopWord v x.capVal x.param.secParam
                x.args.idD idA idB es x.param.secParam
              pure (.ack, match st with
                | .accepted => x.state.setVerifier x.args.party x.args.idD (.verified idA idB)
                | .rejected => x.state.setVerifier x.args.party x.args.idD .aborted
                | .waiting => x.state)
          | .idle | .verified _ _ | .aborted => pure (.ack, x.state)) := by
  have hAck : OPPT encHybCtx encNetOut fun x => low x.param.replyBound (pure (.ack, x.state)) :=
    hcomPartyPort.lowerWith_pure (by realize_ppt)
  have hPost : ComputableInPolyTime (fun z :
      (HybCtx × ((ℕ × ℕ) × List Bool)) × VerifyStatus =>
      (ComAndNetR.ack, match z.2 with
        | .accepted => z.1.1.state.setVerifier z.1.1.args.party z.1.1.args.idD
            (.verified z.1.2.1.1 z.1.2.1.2)
        | .rejected => z.1.1.state.setVerifier z.1.1.args.party z.1.1.args.idD .aborted
        | .waiting => z.1.1.state))
      (encProd (encProd encHybCtx (encProd (encProd encNat encNat) encBits)) encVerifyStatus)
      encNetOut :=
    (ComputableInPolyTime.snd (encProd encHybCtx (encProd (encProd encNat encNat) encBits))
      encVerifyStatus).finite_cases
      (branch := fun st z => (ComAndNetR.ack, match st with
        | .accepted => z.1.1.state.setVerifier z.1.1.args.party z.1.1.args.idD
            (.verified z.1.2.1.1 z.1.2.1.2)
        | .rejected => z.1.1.state.setVerifier z.1.1.args.party z.1.1.args.idD .aborted
        | .waiting => z.1.1.state))
      fun st => by cases st <;> realize_ppt
  have hmkC : ComputableInPolyTime
      (fun w : HybCtx × ((ℕ × ℕ) × List Bool) =>
        HybCtx.mk w.1.param w.1.capVal w.1.extCapVal w.1.state
          ⟨w.1.args.party, w.2.1.1, w.2.1.2, w.1.args.idD, false, [], w.2.2⟩)
      (encProd encHybCtx (encProd (encProd encNat encNat) encBits)) encHybCtx := by realize_ppt
  have hChalV : OPPT (encProd encHybCtx (encProd (encProd encNat encNat) encBits))
      encNetOut fun w => low w.1.param.replyBound (do
        let ab ← ProbOracleComp.query (spec := HCom2PartySpec)
          (1 - w.1.args.party, .queryCommit w.1.extCapVal)
        if ab == some .aborted then pure (.ack, w.1.state)
        else do
          let st ← verifyAuxLoopWord (1 - w.1.args.party) w.1.capVal w.1.param.secParam
            w.1.args.idD w.2.1.1 w.2.1.2 w.2.2 w.1.param.secParam
          pure (.ack, match st with
            | .accepted => w.1.state.setVerifier w.1.args.party w.1.args.idD
                (.verified w.2.1.1 w.2.1.2)
            | .rejected => w.1.state.setVerifier w.1.args.party w.1.args.idD .aborted
            | .waiting => w.1.state)) :=
    oppt_abortGuard (eg := encProd encHybCtx (encProd (encProd encNat encNat) encBits))
      (ed := encNetOut) (lim := fun w => w.1.param.replyBound)
      (v := fun w => 1 - w.1.args.party) (sentinel := fun w => w.1.extCapVal)
      (fail := fun w => (.ack, w.1.state))
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (hcomPartyPort.lowerWith_bind (oppt_verifyAuxLoop.preprocess hmkC)
        (hcomPartyPort.lowerWith_pure hPost))
  exact hcomPartyPort.lowerWith_ite (by realize_ppt) hAck
    ((oppt_verifierProof_elim
      (fun x => x.state.verifierAt x.capVal x.param.secParam x.args.party x.args.idD)
      (by realize_ppt) hAck hAck hAck hChalV).of_eq fun x => by
      cases x.state.verifierAt x.capVal x.param.secParam x.args.party x.args.idD <;> rfl)

private def netArgs : ComAndNetQ → HybArgs ⊕ (HybArgs ⊕ (HybArgs ⊕ HybArgs))
  | .readProof p idD => .inl ⟨p, 0, 0, idD, false, [], []⟩
  | .sendChallenge p idA idB idD => .inr (.inl ⟨p, idA, idB, idD, false, [], []⟩)
  | .deliverChallenge p idD es => .inr (.inr (.inl ⟨p, 0, 0, idD, false, [], es⟩))
  | .finishVerify p idD => .inr (.inr (.inr ⟨p, 0, 0, idD, false, [], []⟩))

private theorem computable_netArgs :
    ComputableInPolyTime netArgs encComAndNetQ
      (encSum encHybArgs (encSum encHybArgs (encSum encHybArgs encHybArgs))) :=
  ((encComAndNetQ_elim_polyTime (encP := encUnit)
    (encE := encSum encHybArgs (encSum encHybArgs (encSum encHybArgs encHybArgs)))
    (g0 := fun p : Unit × (Fin 2 × ℕ) => netArgs (.readProof p.2.1 p.2.2))
    (g1 := fun p : Unit × (Fin 2 × ℕ × ℕ × ℕ) =>
      netArgs (.sendChallenge p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    (g2 := fun p : Unit × (Fin 2 × ℕ × List Bool) =>
      netArgs (.deliverChallenge p.2.1 p.2.2.1 p.2.2.2))
    (g3 := fun p : Unit × (Fin 2 × ℕ) => netArgs (.finishVerify p.2.1 p.2.2))
    (by realize_ppt [netArgs]) (by realize_ppt [netArgs]) (by realize_ppt [netArgs])
    (by realize_ppt [netArgs])).comp
    ((ComputableInPolyTime.const ()).prod .id')).of_enc_eq fun q => by cases q <;> rfl

/-- Lowered `netHandleWord` activations of `comAndHybridWord cap` are uniform strict oracle PPT
over `hcomPartyPort` and `comAndNetPort` whenever `cap` is computable in polynomial time
(`encUnary → encNat`). -/
theorem oppt_netHandleWord {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (C : Finset (Fin 2)) :
    IsOraclePPTOn
      (encProd (encProd (encPPTParam 2) encComAndHybridWordState) comAndNetPort.query)
      (encProd comAndNetPort.reply encComAndHybridWordState) fun z =>
      ProbOracleComp.lowerWith (WordInterface.net hcomPartyPort) z.1.1.replyBound
        (netHandleWord cap z.1.1.secParam C z.2 z.1.2) := by
  have hext := computable_extCap hcap
  have hmk : ComputableInPolyTime
      (fun z : (PPTParam 2 × ComAndHybridWordState) × HybArgs =>
        HybCtx.mk z.1.1 (cap z.1.1.secParam) (extCap cap z.1.1.secParam) z.1.2 z.2)
      (encProd (encProd (encPPTParam 2) encComAndHybridWordState) encHybArgs) encHybCtx := by
    realize_ppt
  have hRead : OPPT encHybCtx encNetOut fun x => low x.param.replyBound
      (if x.args.party ∈ C then pure (.proofAnn none, x.state)
      else pure (.proofAnn (x.state.proverAt x.capVal x.args.party x.args.idD).ann?, x.state)) :=
    hcomPartyPort.lowerWith_ite (by realize_ppt) (hcomPartyPort.lowerWith_pure (by realize_ppt))
      (hcomPartyPort.lowerWith_pure (by realize_ppt))
  have hAll := IsOraclePPTOn.sumElimSnd (hRead.preprocess hmk)
    (IsOraclePPTOn.sumElimSnd ((oppt_sendChallenge C).preprocess hmk)
      (IsOraclePPTOn.sumElimSnd ((oppt_deliverChallenge C).preprocess hmk)
        ((oppt_finishVerify C).preprocess hmk)))
  exact (hAll.preprocess ((ComputableInPolyTime.fst _ _).prod
    (computable_netArgs.comp (.snd _ _)))).of_eq fun ⟨⟨_, _⟩, q⟩ => by cases q <;> rfl

end Cslib.Crypto.Protocols.UC.ComAndProtocolWord

end
