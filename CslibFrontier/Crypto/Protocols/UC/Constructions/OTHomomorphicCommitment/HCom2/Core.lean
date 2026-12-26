/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.Compose
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.WordState2
public import CslibFrontier.Crypto.Protocols.UC.PPT.StepBounds
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
/-!
# Core Uniform Strict-PPT Certification and Realization of `fHCom2Word`

Certifies and realizes the bidirectional linear homomorphic commitment functionality
`fHCom2Word cap` (and its abstract-state counterpart `fHCom2 cap`) from two directional commitment
sessions `fHComWord 0 cap` and `fHComWord 1 cap` composed via the stateless `2`-session hybrid
`hCom2Hybrid` (`Compose.lean`), together with `embedPair` swap symmetry for `fHComWord`
(#1212, #5293, #8377, #11047).

## Model boundary

Every result holds in this library's two-party, static-corruption, pull-based, uniform strict-PPT
word-port UC model (`CslibFrontier/Crypto/Protocols/UC/Computational.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`, and
`CslibFrontier/Crypto/Protocols/UC/RuntimeConcrete.lean`), with zero computational hardness
assumptions (no equivalence with interactive Turing machine UC [Canetti2020] is claimed):

* `hCom2Source Q R` is `Computational.Profile.all hCom2RealNetPort`, admitting every uniform
  strict-PPT adversary over `hCom2RealNetPort` and imposing no extra restriction (`tester := True`)
  on uniform strict-PPT environments `Z`.
* `hCom2Target Q R` is uncapped `Computational.Profile.all hCom2IdealNetPort` without an `ExecCap`
  bound (unresolved scope tracked under #10521).
* Against `dummyAdversary` at `hCom2RealNetPort`, `hCom2Source_eligible_dummy` and
  `hCom2DummyWitness` cover every strict-PPT environment `Z` and uniform strict-PPT
  auxiliary-input sampler across all four static corruption sets `C ⊆ Fin 2` directly via
  `hCom2Sim` (`Compose.lean`), while `hCom2_concreteWitness`, `hCom2_concreteEmulates`,
  `hCom2_witness`, `hCom2_emulatesOn_fHCom2Word`, and `hCom2_emulatesOn` handle every strict-PPT
  adversary `A` via `compSim hCom2Sim A`.
* All advantage bounds are identically `0`: `hCom2_concreteWitness`, `hCom2_concreteEmulates`,
  `hCom2DummyWitness`, `hCom2_witness`, `hCom2_emulatesOn_fHCom2Word`, and `hCom2_emulatesOn` hold
  for arbitrary `cap : ℕ → ℕ`, whereas only the protocol PPT certificates
  (`fHComWord_stepPolyBounded`, `hCom2WordProtocol_isPPT`, `fHCom2Word_isPPT`) require
  `ComputableInPolyTime cap encUnary encNat` (no `PolynomiallyBounded cap` needed).
* Separate unresolved scope tracked under #1212 / #5293 / #10521 covers upstream directional
  `fOT -> StringOT -> fHComWord` realization steps, strict-PPT `embedPair 1 0` party-swap
  transport for general directional protocols, and lifting general pairs of directional realizations
  via `hCom2Hybrid`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hCom2CompNetPortOf`, `Cslib.Crypto.Protocols.UC.hCom2CompNetPort`:
  total polynomial-time network ports for arbitrary `composeFamily hCom2Hybrid π` instances
  (consumed by `hCom2Hybrid_composeFamily_isPPT`) and for `hCom2WordProtocol cap`.
* `Cslib.Crypto.Protocols.UC.hCom2RealNetPortOf`, `Cslib.Crypto.Protocols.UC.hCom2RealNetPort`,
  `Cslib.Crypto.Protocols.UC.hCom2IdealNetPort`: routed real and ideal word ports consumed by
  `hCom2Source`, `hCom2Target`, `hCom2Sim_isPPT`, and `hCom2_emulatesOn_fHCom2Word`.
* `Cslib.Crypto.Protocols.UC.hCom2WordProtocol`: two-session composed word-state commitment
  protocol `composeFamily hCom2Hybrid fun s => (fHComWord s cap).toProtocol`.
* `Cslib.Crypto.Protocols.UC.hCom2Source`, `Cslib.Crypto.Protocols.UC.hCom2Target`,
  `Cslib.Crypto.Protocols.UC.hCom2RuntimeSource`, `Cslib.Crypto.Protocols.UC.hCom2RuntimeTarget`:
  real- and ideal-world `Computational.Profile`s and `Computational.RuntimeBudget`-indexed concrete
  profiles consumed by downstream `hCom2_*` realization theorems.

## Main results

* `Cslib.Crypto.Protocols.UC.fHComWord_embedPair_swap`,
  `Cslib.Crypto.Protocols.UC.fHComWord_toProtocol_embedPair_swap`: exact party-swap symmetry
  between `fHComWord 0 cap` and `fHComWord 1 cap` for directional protocol swap consumers.
* `Cslib.Crypto.Protocols.UC.fHComWord_stepPolyBounded`,
  `Cslib.Crypto.Protocols.UC.hCom2Hybrid_composeFamily_isPPT`,
  `Cslib.Crypto.Protocols.UC.hCom2WordProtocol_isPPT`: uniform strict-PPT certificates for
  `fHComWord`, arbitrary `composeFamily hCom2Hybrid π` compositions, and `hCom2WordProtocol cap`.
* `Cslib.Crypto.Protocols.UC.hCom2Sim_isPPT`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_hCom2Sim`: uniform strict-PPT certificates for the
  stateless simulator `hCom2Sim` and `compSim hCom2Sim A`.
* `Cslib.Crypto.Protocols.UC.eval_exec_hCom2Word_dummy_eq`,
  `Cslib.Crypto.Protocols.UC.eval_exec_hCom2Word_compSim_eq`,
  `Cslib.Crypto.Protocols.UC.advantage_hCom2Word_compSim_eq_zero`: exact `0`-error execution
  equivalences bridging `hCom2WordProtocol cap` and `(fHCom2Word cap).toProtocol`.
* `Cslib.Crypto.Protocols.UC.hCom2Source_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.hCom2_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.hCom2_concreteEmulates`,
  `Cslib.Crypto.Protocols.UC.hCom2DummyWitness`,
  `Cslib.Crypto.Protocols.UC.hCom2_witness`,
  `Cslib.Crypto.Protocols.UC.hCom2_emulatesOn_fHCom2Word`,
  `Cslib.Crypto.Protocols.UC.hCom2_emulatesOn`: concrete and asymptotic uniform strict-PPT UC
  realization theorems for `fHCom2Word cap` and `fHCom2 cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model; adapted here to this library's static-corruption pull-based word-port framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Certified binary word ports for `hCom2Hybrid` and `fHCom2Word` -/

/-- Total polynomial-time word port for the multi-session network interface of
`composeFamily hCom2Hybrid π` over an arbitrary subroutine network port `subNet`, exploiting
`Empty`-elimination on the outer summand (`MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)` is
equivalent to `Fin 2 × RoutedNetQ 2 HComInput NQ`, avoiding `Decoder Empty`). -/
@[expose] def hCom2CompNetPortOf {NQ NR : Type} (subNet : WordPort NQ NR) :
    WordPort (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ))
      (Empty ⊕ RoutedNetR HComOutput NR) :=
  let subRouted := WordPort.sum hcomPartyPort subNet
  WordPort.ofEquiv
    { toFun := fun
        | .outer e => Empty.elim e
        | .sub s q => (s, q)
      invFun := fun p => .sub p.1 p.2
      left_inv := fun
        | .outer e => Empty.elim e
        | .sub _ _ => rfl
      right_inv := fun _ => rfl }
    (Decoder.pair (WordPort.finDecoder 2) subRouted.queryDecoder)
    { toFun := fun
        | .inl e => Empty.elim e
        | .inr r => r
      invFun := .inr
      left_inv := fun
        | .inl e => Empty.elim e
        | .inr _ => rfl
      right_inv := fun _ => rfl }
    subRouted.replyDecoder

/-- Canonical `hCom2Hybrid` composition network port specialized to `fHComWord`'s backdoor port
`hcomBackPort`. -/
abbrev hCom2CompNetPort :
    WordPort (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) :=
  hCom2CompNetPortOf hcomBackPort

/-- Canonical routed real network port for `composeFamily hCom2Hybrid π` over `subNet`,
consumed by `composeFamily hCom2Hybrid` callers via `hCom2CompNetPortOf subNet`. -/
abbrev hCom2RealNetPortOf {NQ NR : Type} (subNet : WordPort NQ NR) :
    WordPort (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput NQ)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput NR)) :=
  WordPort.sum hcomPartyPort (hCom2CompNetPortOf subNet)

/-- Canonical routed real network port for `hCom2WordProtocol cap`. -/
abbrev hCom2RealNetPort :
    WordPort (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))) :=
  hCom2RealNetPortOf hcomBackPort

/-- Canonical routed ideal network port for `(fHCom2Word cap).toProtocol` and
`(fHCom2 cap).toProtocol`. -/
abbrev hCom2IdealNetPort :
    WordPort (RoutedNetQ 2 HComInput HCom2Backdoor) (RoutedNetR HComOutput (Option HComOutput)) :=
  WordPort.sum hcomPartyPort hcom2BackPort

/-- Session index and routed request of a composed network query, eliminating `Empty` outer
queries. -/
private def hCom2CompUnpack {X : Type} : MultiNetQ 2 Empty X → Fin 2 × X
  | .outer e => e.elim
  | .sub s x => (s, x)

private theorem computable_hCom2CompUnpack {NQ NR : Type} (subNet : WordPort NQ NR) :
    ComputableInPolyTime hCom2CompUnpack (hCom2CompNetPortOf subNet).query
      (encProd (encFinEnum (Fin 2)) (WordPort.sum hcomPartyPort subNet).query) :=
  ComputableInPolyTime.of_eq fun q => by rcases q with ⟨⟨⟩⟩ | _; rfl

/-! ### 2. Party-swap symmetry for `fHComWord` (`embedPair`) -/

/-- Exact party-swap symmetry for the word-state commitment functionality: embedding `fHComWord 0`
at party pair `(1, 0)` yields `fHComWord 1`. -/
theorem fHComWord_embedPair_swap (cap : ℕ → ℕ) :
    (fHComWord 0 cap).embedPair (1 : Fin 2) (0 : Fin 2) (by decide) = fHComWord 1 cap := by
  dsimp only [fHComWord, IdealFunctionality.embedPair]
  congr 1
  funext i x
  fin_cases i <;> rfl

/-- Exact protocol-level party-swap symmetry bridging `(fHComWord 0 cap).toProtocol` and
`(fHComWord 1 cap).toProtocol`. -/
theorem fHComWord_toProtocol_embedPair_swap (cap : ℕ → ℕ) :
    (fHComWord 0 cap).toProtocol.embedPair (1 : Fin 2) (0 : Fin 2) (by decide) =
      (fHComWord 1 cap).toProtocol := by
  rw [← IdealFunctionality.toProtocol_embedPair, fHComWord_embedPair_swap]

/-! ### 3. Strict-PPT certificates for `fHComWord`, `hCom2Hybrid`, and `hCom2Sim` -/

/-- `StepPolyBounded` certificate for `(fHComWord sender cap).toProtocol`, reading both reply bounds
off the paired state `⟨s, s⟩ : HCom2WordState`. -/
theorem fHComWord_stepPolyBounded (sender : Fin 2) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    ∃ (c d : ℕ) (cert : PPTCertificate (fHComWord sender cap).toProtocol WordInterface.empty
      (WordInterface.protocol hcomPartyPort hcomBackPort)), StepPolyBounded cert c d := by
  refine StepPolyBounded.exists_ideal (cR := 10) (fHComWord_isPPT sender hcap) ?_ ?_
  · intro i x (s : HComWordState) y hy
    dsimp only [fHComWord] at hy
    supp_cases hy
    have h := length_encHCom2WordState_reply_stepInput_le i x ⟨s, s⟩
    have hx : (encHComInput x).length ≤ (hcomPartyPort.query (i, x)).length := by
      change _ ≤ (encProd (encFinEnum (Fin 2)) encHComInput (i, x)).length
      enc_len []
    change (encSilentOption encHComOutput (s.stepInput sender i x).1).length ≤ _
    by_cases hi : i = sender <;> cases x <;>
      simp only [HCom2WordState.stepInput, HCom2WordState.bank, ite_self, HComWordState.stepInput,
        HComWordState.stepSender, HComWordState.stepReceiver, hi, ↓reduceIte] at h ⊢ <;>
      first | omega | (split_ifs <;> simp) | simp
  · intro bq (s : HComWordState) y hy
    dsimp only [fHComWord] at hy
    supp_cases hy
    have h := length_encHCom2WordState_reply_stepBackdoor_le ⟨0, bq⟩ ⟨s, s⟩
    have h0 : (encFinEnum (Fin 2) 0).length = 0 := rfl
    have hq : (encHCom2Backdoor ⟨0, bq⟩).length ≤ (hcomBackPort.query bq).length + 1 := by
      change _ ≤ (encHComBackdoor bq).length + 1
      enc_len [encHCom2Backdoor_apply, encHCom2BackdoorFields]
    change (encSilentOption encHComOutput (s.stepBackdoor bq).1).length ≤ _
    exact h.trans (by omega)

private theorem computable_hComInputIsSender :
    ComputableInPolyTime hComInputIsSender encHComInput encBool := by
  have he : ComputableInPolyTime hcomInputEquiv encHComInput
      (encSum (encProd encNat encBool) (encSum (encList encNat)
        (encSum encNat (encList encNat)))) :=
    ComputableInPolyTime.of_eq fun x => by cases x <;> rfl
  have hb : ComputableInPolyTime
      (Sum.elim (fun _ : ℕ × Bool => true) (Sum.elim (fun _ : List ℕ => true)
        (Sum.elim (fun _ : ℕ => false) (fun _ : List ℕ => false))))
      (encSum (encProd encNat encBool) (encSum (encList encNat)
        (encSum encNat (encList encNat)))) encBool := by
    realize_ppt
  exact (hb.comp he).of_enc_eq fun x => congrArg encBool (by cases x <;> rfl)

private theorem computable_hCom2Session :
    ComputableInPolyTime
      (fun w : List Bool =>
        let p := hcomPartyPort.queryDecoder.decode w
        if hComInputIsSender p.2 then p.1 else 1 - p.1)
      encBits (encFinite (Fin 2)) := by
  have hp : ComputableInPolyTime hcomPartyPort.queryDecoder.decode encBits hcomPartyPort.query :=
    hcomPartyPort.queryDecoder.computableInPolyTime
  have hIdx : ComputableInPolyTime
      (fun w : List Bool => (hcomPartyPort.queryDecoder.decode w).1)
      encBits (encFinite (Fin 2)) :=
    WordPort.computable_partyIndex hcomIn
  have hIn : ComputableInPolyTime (Prod.snd : Fin 2 × HComInput → HComInput)
      hcomPartyPort.query encHComInput := by
    realize_ppt [hcomPartyPort, WordPort.party]
  have hb := computable_hComInputIsSender.comp (hIn.comp hp)
  have hITE : ComputableInPolyTime
      (fun x : Bool × Fin 2 => if x.1 = true then x.2 else 1 - x.2)
      (encProd encBool (encFinite (Fin 2))) (encFinite (Fin 2)) := .of_finite _
  exact (hITE.comp (hb.prod hIdx)).of_enc_eq fun _ => rfl

/-- `PPTCertificate` with zero state growth for a stateless machine family. -/
private noncomputable def statelessCert {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    {iI : WordInterface I} {iE : WordInterface E}
    {act : ℕ → Finset (Fin 2) → (q : ιE) → StateT PUnit (ProbOracleComp I) (E q)}
    (h : IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits) fun x => wordHandle (fun κ C => ⟨PUnit, pure .unit, act κ C⟩)
        iI iE (fun _ _ => punitWordCodec) x.1 x.2.1 x.2.2) :
    PPTCertificate (fun κ C => ⟨PUnit, pure .unit, act κ C⟩) iI iE where
  codec _ _ := punitWordCodec
  init := (isPPTOn_iff_encoded.mp (by realize_ppt : ComputableInPolyTime
    (fun _ : PPTParam 2 => ([] : List Bool)) (encPPTParam 2) encBits).isPPTOn).congr
      fun _ => rfl
  handle := h
  normalize := by realize_ppt [punitWordCodec]
  growth _ _ := 0
  growth_poly := PolyBounded.const 0
  preserve _ _ _ _ hresult := by
    dsimp only [wordHandle] at hresult
    supp_cases hresult
    exact le_rfl

/-- Both exported channels of the wrapped `hCom2Hybrid` forward one request word to one subroutine
channel and return its reply word unchanged. -/
private theorem hCom2HybridWrap_handle_ppt {NQ NR : Type} (subNet : WordPort NQ NR) :
    let iI := SSP.depSessionInterface fun _ : Fin 2 =>
      WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)
    let iE := WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)
    IsOraclePPTOn (Operation := iI.Channel)
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (fun κ C =>
          multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
            (hCom2Hybrid κ C)) iI iE (fun _ _ => punitWordCodec) x.1 x.2.1 x.2.2) := by
  intro iI iE
  have hpay := WordCodec.call_pay_pt (n := 2) (ch := iE.Channel)
  have hlim : ComputableInPolyTime (fun c : WordCodec.Call 2 iE.Channel => c.param.replyBound)
      (WordCodec.callEnc 2) encUnary := by
    have := WordCodec.call_param_pt (n := 2) (ch := iE.Channel)
    realize_ppt
  have hout := iI.isOraclePPTOn_lowerWith_pure
    (lim := fun z : WordCodec.Call 2 iE.Channel × List Bool => z.1.param.replyBound)
    ((ComputableInPolyTime.snd (WordCodec.callEnc 2) encBits).prod
      (ComputableInPolyTime.const (encOut := encBits) []))
  refine ((IsOraclePPTOn.finite_cases (Tag := iE.Channel) WordCodec.call_ch_pt
    (branch := fun ch c => wordHandle (fun κ C =>
      multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
        (hCom2Hybrid κ C)) iI iE (fun _ _ => punitWordCodec) c.param (ch, c.request.payload)
          c.stateWord) ?_).preprocess (WordCodec.callEnc_of_handler 2)).of_eq fun _ => rfl
  rintro (⟨⟩ | ⟨⟩)
  · refine (iI.isOraclePPTOn_lowerWith_queryBind
      (q := fun c : WordCodec.Call 2 iE.Channel =>
        let p := hcomPartyPort.queryDecoder.decode c.request.payload
        ⟨if hComInputIsSender p.2 then p.1 else 1 - p.1, .inl p⟩)
      (k := fun _ w => pure (w, ([] : List Bool)))
      (((ComputableInPolyTime.of_finite fun s : Fin 2 => (⟨s, .inl ()⟩ : iI.Channel)).comp
        computable_hCom2Session).comp hpay)
      ((hcomPartyPort.queryDecoder.computableInPolyTime.comp hpay).encoding_comp)
      hlim hout).of_eq fun c => ?_
    change _ = _ <$> ProbOracleComp.lowerWith iI _ (((multiHybridWrap (hCom2Hybrid _ _)).handle
      (.inl (hcomPartyPort.queryDecoder.decode c.request.payload))).run ())
    rcases hcomPartyPort.queryDecoder.decode c.request.payload with ⟨_, _ | _ | _ | _⟩ <;> rfl
  · have hsub := (computable_hCom2CompUnpack subNet).comp
      ((hCom2CompNetPortOf subNet).queryDecoder.computableInPolyTime.comp hpay)
    refine (iI.isOraclePPTOn_lowerWith_queryBind
      (q := fun c : WordCodec.Call 2 iE.Channel =>
        let p := hCom2CompUnpack ((hCom2CompNetPortOf subNet).queryDecoder.decode c.request.payload)
        ⟨p.1, .inr p.2⟩)
      (k := fun _ w => pure (w, ([] : List Bool)))
      ((ComputableInPolyTime.of_finite (encOut := encFinite iI.Channel)
        fun s : Fin 2 => ⟨s, .inr ()⟩).comp ((ComputableInPolyTime.fst _ _).comp hsub))
      ((ComputableInPolyTime.snd _ _).comp hsub).encoding_comp hlim hout).of_eq fun c => ?_
    change _ = _ <$> ProbOracleComp.lowerWith iI _ (((multiHybridWrap (hCom2Hybrid _ _)).handle
      (.inr ((hCom2CompNetPortOf subNet).queryDecoder.decode c.request.payload))).run ())
    rcases (hCom2CompNetPortOf subNet).queryDecoder.decode c.request.payload with ⟨⟨⟩⟩ | _
    rfl

private theorem hCom2HybridWrap_sends {NQ NR : Type} (subNet : WordPort NQ NR) :
    ∃ budget : PPTParam 2 → List Bool → ℕ,
      ComputableInPolyTime (fun x : PPTParam 2 × List Bool => budget x.1 x.2)
        (encProd (encPPTParam 2) encBits) encUnary ∧
      ∀ (p : PPTParam 2)
        (req : (WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)).Channel ×
          List Bool) (s : PUnit),
        OracleComp.IsCostBounded
          (SSP.depSessionInterface fun _ : Fin 2 =>
            WordInterface.protocol hcomPartyPort (WordPort.sum hcomPartyPort subNet)).requestCost
          (((multiHybridWrap (NQ := RoutedNetQ 2 HComInput NQ) (NR := RoutedNetR HComOutput NR)
              (hCom2Hybrid p.secParam p.corrupted)).handle
            ((WordInterface.protocol hcomPartyPort (hCom2CompNetPortOf subNet)).decodeQuery
              req.1 req.2)).run s)
          (budget p req.2) := by
  let budget : PPTParam 2 → List Bool → ℕ := fun _ w =>
    (hcomPartyPort.query (hcomPartyPort.queryDecoder.decode w)).length +
    ((WordPort.sum hcomPartyPort subNet).query
      (hCom2CompUnpack ((hCom2CompNetPortOf subNet).queryDecoder.decode w)).2).length + 1
  refine ⟨budget, ?_, fun p req s => isCostBounded_multiHybridWrap_handle hcomPartyPort
    hcomPartyPort (WordPort.sum hcomPartyPort subNet) (hCom2CompNetPortOf subNet)
    (hCom2Hybrid p.secParam p.corrupted) _ req s (fun _ => ?_)
    (fun e => e.elim) fun _ _ _ hq => ?_⟩
  · have := computable_hCom2CompUnpack subNet
    unfold budget
    realize_ppt
  · dsimp only [budget]
    rcases hcomPartyPort.queryDecoder.decode req.2 with ⟨_, _ | _ | _ | _⟩ <;>
      exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono
        (Nat.add_le_add_right (Nat.le_add_right _ _) 1)
  · simp only [budget, hq, hCom2CompUnpack]
    omega

/-- Uniform strict-PPT composition theorem for `composeFamily hCom2Hybrid π` whenever each
subroutine protocol `π s` carries a `StepPolyBounded` certificate. -/
theorem hCom2Hybrid_composeFamily_isPPT {NQ NR : Type} {subNet : WordPort NQ NR}
    {π : Fin 2 → Protocol 2 HComInput HComOutput NQ NR} {c₀ c₁ d₀ d₁ : ℕ}
    {cert₀ : PPTCertificate (π 0) WordInterface.empty (WordInterface.protocol hcomPartyPort subNet)}
    {cert₁ : PPTCertificate (π 1) WordInterface.empty (WordInterface.protocol hcomPartyPort subNet)}
    (h₀ : StepPolyBounded cert₀ c₀ d₀) (h₁ : StepPolyBounded cert₁ c₁ d₁) :
    (composeFamily hCom2Hybrid π).IsPPT hcomPartyPort (hCom2CompNetPortOf subNet) := by
  let certs : (s : Fin 2) → PPTCertificate (π s) WordInterface.empty
      (WordInterface.protocol hcomPartyPort subNet) := fun s =>
    match s with | ⟨0, _⟩ => cert₀ | ⟨1, _⟩ => cert₁
  have hc : ∀ s, StepPolyBounded (certs s) (max c₀ c₁) (max d₀ d₁) := fun s => by
    fin_cases s
    exacts [h₀.mono (le_max_left _ _) (le_max_left _ _),
      h₁.mono (le_max_right _ _) (le_max_right _ _)]
  obtain ⟨budget, hbudget, hsends⟩ := hCom2HybridWrap_sends subNet
  exact (StepPolyBounded.parFinDep fun s => (hc s).routeCorrupt).isPPT_comp
    (statelessCert (hCom2HybridWrap_handle_ppt subNet)) (fun _ _ _ => le_rfl) budget hbudget hsends

/-- Bidirectional word-state commitment protocol formed by composing `hCom2Hybrid` with the two
directional word-state commitment functionalities `fHComWord 0 cap` and `fHComWord 1 cap`. -/
abbrev hCom2WordProtocol (cap : ℕ → ℕ) :
    Protocol 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) :=
  composeFamily hCom2Hybrid fun s => (fHComWord s cap).toProtocol

/-- In the word-port UC model over `(hcomPartyPort, hCom2CompNetPort)`, `hCom2WordProtocol cap`
is uniform strict PPT whenever `cap` is computable in polynomial time from unary `κ` to binary
`encNat`. -/
theorem hCom2WordProtocol_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (hCom2WordProtocol cap).IsPPT hcomPartyPort hCom2CompNetPort := by
  obtain ⟨c₀, d₀, cert₀, h₀⟩ := fHComWord_stepPolyBounded 0 hcap
  obtain ⟨c₁, d₁, cert₁, h₁⟩ := fHComWord_stepPolyBounded 1 hcap
  exact hCom2Hybrid_composeFamily_isPPT h₀ h₁

/-- Session reply forwarded by `hCom2Sim` for an ideal party-port query. -/
private abbrev hCom2SimPartyReply (r : RoutedNetR HComOutput (Option HComOutput)) :
    RoutedNetR HComOutput (Option HComOutput) :=
  .inl (r.elim id fun _ => none)

/-- Session reply forwarded by `hCom2Sim` for an ideal backdoor query. -/
private abbrev hCom2SimBackReply (r : RoutedNetR HComOutput (Option HComOutput)) :
    RoutedNetR HComOutput (Option HComOutput) :=
  .inr (r.elim (fun _ => none) id)

/-- `hCom2Sim` on a session party port: at most one ideal party query, then a reply map. -/
private theorem hCom2Sim_run_party (κ : ℕ) (C : Finset (Fin 2)) (s : Fin 2)
    (x : Fin 2 × HComInput) :
    ((hCom2Sim κ C).handle (.inr (.sub s (.inl x)))).run () =
      if x.1 ∈ C ∧ ((s = x.1 ∧ hComInputIsSender x.2 = true) ∨
          (s ≠ x.1 ∧ hComInputIsSender x.2 = false)) then
        queryNet (.inl x) >>= fun r => pure (.inr (.inr (hCom2SimPartyReply r)), ())
      else pure (.inr (.inr (.inl none)), ()) := by
  refine if_congr Iff.rfl (congrArg (queryNet _ >>= ·) (funext fun r => ?_)) rfl
  cases r <;> rfl

/-- `hCom2Sim` on a session backdoor port: one ideal backdoor query, then a reply map. -/
private theorem hCom2Sim_run_back (κ : ℕ) (C : Finset (Fin 2)) (s : Fin 2) (bq : HComBackdoor) :
    ((hCom2Sim κ C).handle (.inr (.sub s (.inr bq)))).run () =
      queryNet (.inr ⟨s, bq⟩) >>= fun r => pure (.inr (.inr (hCom2SimBackReply r)), ()) :=
  congrArg (queryNet _ >>= ·) (funext fun r => by cases r <;> rfl)

private theorem isOraclePPTOn_hCom2Sim_queryMap {α : Type} {ea : α ↪ List Bool} {lim : α → ℕ}
    {q : α → RoutedNetQ 2 HComInput HCom2Backdoor}
    {f : RoutedNetR HComOutput (Option HComOutput) → RoutedNetR HComOutput (Option HComOutput)}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime q ea hCom2IdealNetPort.query)
    (hf : ComputableInPolyTime f hCom2IdealNetPort.reply
      (WordPort.sum hcomPartyPort hcomBackPort).reply) :
    IsOraclePPTOn ea (encProd hCom2RealNetPort.reply encUnit) fun a =>
      ProbOracleComp.lowerWith (WordInterface.net hCom2IdealNetPort) (lim a)
        (queryNet (q a) >>= fun r => pure (.inr (.inr (f r)), ())) := by
  have htag : ComputableInPolyTime Sum.inr (WordPort.sum hcomPartyPort hcomBackPort).reply
      (encSum hcomPartyPort.reply (WordPort.sum hcomPartyPort hcomBackPort).reply) := by
    realize_ppt
  have hreal : ComputableInPolyTime (fun r => Sum.inr (Sum.inr (f r)))
      hCom2IdealNetPort.reply hCom2RealNetPort.reply := (htag.comp hf).of_enc_eq fun _ => rfl
  exact hCom2IdealNetPort.lowerWith_bind (hCom2IdealNetPort.isOraclePPTOn_netCall hq hlim)
    (hCom2IdealNetPort.lowerWith_pure ((hreal.comp (.snd _ _)).prod (.const _)))

private theorem hCom2Sim_party_ppt :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) (encFinEnum (Fin 2))) hcomPartyPort.query)
      (encProd hCom2RealNetPort.reply encUnit)
      fun z : (PPTParam 2 × Fin 2) × Fin 2 × HComInput =>
        ProbOracleComp.lowerWith (WordInterface.net hCom2IdealNetPort) z.1.1.replyBound
          (((hCom2Sim z.1.1.secParam z.1.1.corrupted).handle
            (.inr (.sub z.1.2 (.inl z.2)))).run ()) := by
  let ea := encProd (encProd (encPPTParam 2) (encFinEnum (Fin 2))) hcomPartyPort.query
  have hin : ComputableInPolyTime (fun z : (PPTParam 2 × Fin 2) × Fin 2 × HComInput =>
      hComInputIsSender z.2.2) ea encBool := by
    have := computable_hComInputIsSender
    realize_ppt [ea, hcomPartyPort, WordPort.party]
  have hc : ComputableInPolyTime (fun z : (PPTParam 2 × Fin 2) × Fin 2 × HComInput =>
      decide (z.2.1 ∈ z.1.1.corrupted ∧ ((z.1.2 = z.2.1 ∧ hComInputIsSender z.2.2 = true) ∨
        (z.1.2 ≠ z.2.1 ∧ hComInputIsSender z.2.2 = false)))) ea encBool :=
    (ComputableInPolyTime.of_finite fun t : (Finset (Fin 2) × Fin 2) × Fin 2 × Bool =>
      decide (t.2.1 ∈ t.1.1 ∧ ((t.1.2 = t.2.1 ∧ t.2.2 = true) ∨
        (t.1.2 ≠ t.2.1 ∧ t.2.2 = false)))).comp
      (((by realize_ppt [ea] : ComputableInPolyTime _ ea (encFinite (Finset (Fin 2)))).prod
        (by realize_ppt [ea] : ComputableInPolyTime _ ea (encFinEnum (Fin 2)))).prod
        ((by realize_ppt [ea, hcomPartyPort, WordPort.party] :
          ComputableInPolyTime _ ea (encFinEnum (Fin 2))).prod hin))
  exact (hCom2IdealNetPort.lowerWith_ite
    (lim := fun z : (PPTParam 2 × Fin 2) × Fin 2 × HComInput => z.1.1.replyBound) hc
    (isOraclePPTOn_hCom2Sim_queryMap (q := fun z => .inl z.2) (by realize_ppt [ea])
      (by realize_ppt [ea]) (f := hCom2SimPartyReply)
      (by realize_ppt [hCom2IdealNetPort, hcom2BackPort]))
    (hCom2IdealNetPort.lowerWith_pure (.const (.inr (.inr (.inl none)), ())))).of_eq
      fun z => by rw [hCom2Sim_run_party]

private theorem hCom2Sim_back_ppt :
    IsOraclePPTOn (encProd (encProd (encPPTParam 2) (encFinEnum (Fin 2))) hcomBackPort.query)
      (encProd hCom2RealNetPort.reply encUnit)
      fun z : (PPTParam 2 × Fin 2) × HComBackdoor =>
        ProbOracleComp.lowerWith (WordInterface.net hCom2IdealNetPort) z.1.1.replyBound
          (((hCom2Sim z.1.1.secParam z.1.1.corrupted).handle
            (.inr (.sub z.1.2 (.inr z.2)))).run ()) :=
  (isOraclePPTOn_hCom2Sim_queryMap (lim := fun z => z.1.1.replyBound)
    (q := fun z => .inr ⟨z.1.2, z.2⟩) (by realize_ppt)
    (by realize_ppt [hCom2IdealNetPort, hcom2BackPort])
    (f := hCom2SimBackReply)
    (by realize_ppt [hCom2IdealNetPort, hcom2BackPort, hcomBackPort])).of_eq
      fun z => by rw [hCom2Sim_run_back]

private theorem hCom2Sim_handle_ppt :
    let iI := WordInterface.net hCom2IdealNetPort
    let iE := WordInterface.net hCom2RealNetPort
    IsOraclePPTOn (Operation := iI.Channel)
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle hCom2Sim iI iE (fun _ _ => punitWordCodec) x.1 x.2.1 x.2.2) := by
  intro iI iE
  let eSub := encProd (encFinEnum (Fin 2)) (WordPort.sum hcomPartyPort hcomBackPort).query
  let toSum : RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)) →
      (Fin 2 × HComInput) ⊕ (Fin 2 × ((Fin 2 × HComInput) ⊕ HComBackdoor)) :=
    Sum.map id hCom2CompUnpack
  have hsum : ComputableInPolyTime toSum hCom2RealNetPort.query (encSum hcomPartyPort.query eSub) :=
    .of_eq fun q => by rcases q with _ | ⟨⟨⟩⟩ | _ <;> rfl
  have hin : IsOraclePPTOn (encProd (encPPTParam 2) hcomPartyPort.query)
      (encProd hCom2RealNetPort.reply encUnit) fun z : PPTParam 2 × Fin 2 × HComInput =>
        ProbOracleComp.lowerWith iI z.1.replyBound
          (((hCom2Sim z.1.secParam z.1.corrupted).handle (.inl z.2)).run ()) :=
    hCom2IdealNetPort.lowerWith_pure (.const (Sum.inl none, ()))
  have hstep := (IsOraclePPTOn.sumElimSnd hin
    ((IsOraclePPTOn.sumElimSnd hCom2Sim_party_ppt hCom2Sim_back_ppt).preprocess
      (by realize_ppt : ComputableInPolyTime (fun z : PPTParam 2 × Fin 2 ×
          ((Fin 2 × HComInput) ⊕ HComBackdoor) => ((z.1, z.2.1), z.2.2))
        (encProd (encPPTParam 2) eSub) _))).preprocess
    (prepare := fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool =>
      (x.1, toSum (hCom2RealNetPort.queryDecoder.decode x.2.1.2)))
    (input := encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
    (by
      have := hsum.comp hCom2RealNetPort.queryDecoder.computableInPolyTime
      unfold encHandlerCall
      realize_ppt)
  refine (hstep.map (f := fun y => (hCom2RealNetPort.reply y.1, ([] : List Bool)))
    ((ComputableInPolyTime.fst _ _).encoding_comp.prod (.const _))).of_eq fun x => ?_
  change _ = _ <$> ProbOracleComp.lowerWith iI _ (((hCom2Sim _ _).handle
    (hCom2RealNetPort.queryDecoder.decode x.2.1.2)).run ())
  rcases hCom2RealNetPort.queryDecoder.decode x.2.1.2 with _ | ⟨⟨⟩⟩ | ⟨_, _ | _⟩ <;> rfl

/-- Uniform strict-PPT certificate `Adversary.IsPPT` for `hCom2Sim` over `hCom2IdealNetPort` and
`hCom2RealNetPort`. -/
theorem hCom2Sim_isPPT : hCom2Sim.IsPPT hCom2IdealNetPort hCom2RealNetPort :=
  ⟨statelessCert hCom2Sim_handle_ppt⟩

/-- Every supported reply of one lowered ideal query followed by a session reply map `f` obeys the
decoded ideal reply bound `B` shifted by the additive cost `c` of `f`. -/
private theorem length_hCom2Sim_queryMap_le {lim B c : ℕ}
    (hB : ∀ w : List Bool, w.length ≤ lim →
      (hCom2IdealNetPort.reply (hCom2IdealNetPort.replyDecoder.decode w)).length ≤ B)
    {q : RoutedNetQ 2 HComInput HCom2Backdoor}
    {f : RoutedNetR HComOutput (Option HComOutput) → RoutedNetR HComOutput (Option HComOutput)}
    (hf : ∀ r, (hCom2RealNetPort.reply (.inr (.inr (f r)))).length ≤
      (hCom2IdealNetPort.reply r).length + c)
    {y : RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) × Unit}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hCom2IdealNetPort)
      lim (queryNet q >>= fun r => pure (.inr (.inr (f r)), ())))) :
    (hCom2RealNetPort.reply y.1).length ≤ B + c := by
  obtain ⟨r, hr, hy⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy
  obtain ⟨w, hw, rfl⟩ := WordInterface.exists_word_of_mem_support_lowerWith_query _ lim q hr
  rw [WordInterface.eq_of_mem_lowerWith_pure hy]
  exact (hf _).trans (Nat.add_le_add_right (hB w hw) c)

private theorem hCom2Sim_isReplyBounded :
    Machine.IsReplyBounded hCom2Sim (WordInterface.net hCom2IdealNetPort)
      (WordInterface.net hCom2RealNetPort) := by
  obtain ⟨cR, dR, hR⟩ := hCom2IdealNetPort.exists_decodeReply_length_bound
  let c := (hcomPartyPort.reply none).length + (hcomBackPort.reply none).length + 2
  have hB : ComputableInPolyTime (fun p : PPTParam 2 => cR * (p.replyBound + 1) ^ dR + c)
      (encPPTParam 2) encUnary := by
    realize_ppt
  obtain ⟨poly, hpoly, hle⟩ := hB.polyBounded_length
  have hin (o) : (hCom2RealNetPort.reply (.inl o)).length =
      (hcomPartyPort.reply o).length + 1 := rfl
  have hparty (o) : (hCom2RealNetPort.reply (.inr (.inr (.inl o)))).length =
      (hcomPartyPort.reply o).length + 2 := rfl
  have hback (o) : (hCom2RealNetPort.reply (.inr (.inr (.inr o)))).length =
      (hcomBackPort.reply o).length + 2 := rfl
  have hback' (o) : (hCom2IdealNetPort.reply (.inr o)).length =
      (hcomBackPort.reply o).length + 1 := rfl
  have hparty' (o) : (hCom2IdealNetPort.reply (.inl o)).length =
      (hcomPartyPort.reply o).length + 1 := rfl
  refine ⟨_, ⟨poly, hpoly, fun p => (List.length_replicate (a := true)).symm.le.trans (hle p)⟩,
    fun p q ⟨⟩ y hy => ?_⟩
  change (hCom2RealNetPort.reply y.1).length ≤ _
  rcases q with _ | ⟨⟨⟩⟩ | ⟨s, x | bq⟩
  · rw [WordInterface.eq_of_mem_lowerWith_pure hy, hin]
    omega
  · rw [hCom2Sim_run_party] at hy
    split_ifs at hy
    · refine length_hCom2Sim_queryMap_le (hR p.replyBound) (fun r => ?_) hy
      rw [hparty]
      rcases r with o | o <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq, hparty', c] <;> omega
    · rw [WordInterface.eq_of_mem_lowerWith_pure hy, hparty]
      omega
  · rw [hCom2Sim_run_back] at hy
    refine length_hCom2Sim_queryMap_le (hR p.replyBound) (fun r => ?_) hy
    rw [hback]
    rcases r with o | o <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq, hback', c] <;> omega

/-- Composing `hCom2Sim` with any uniform strict-PPT real-world adversary `A` yields a uniform
strict-PPT ideal-world adversary `compSim hCom2Sim A` over `hCom2IdealNetPort` and `control`,
via `Machine.IsPPTFamily.comp_of_replyBounded_subsingleton` (no `SteadyAdversaryAdmissible`
required). -/
theorem isPPT_compSim_hCom2Sim {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R}
    (hA : A.IsPPT hCom2RealNetPort control) :
    (compSim hCom2Sim A).IsPPT hCom2IdealNetPort control :=
  Machine.IsPPTFamily.comp_of_replyBounded_subsingleton hA hCom2Sim_isPPT hCom2Sim_isReplyBounded
    fun _ _ => ⟨fun _ _ => rfl⟩

/-! ### 4. Exact zero-error UC execution equivalences -/

private theorem eval_exec_composeFamily_fHComWord_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))))
    (κ : ℕ) (z : List Bool) :
    (exec (hCom2WordProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol)
        (dummyAdversary 2 _ _) C Z κ z).eval := by
  rw [← Game.advantage_eq_zero_iff, ← nonpos_iff_eq_zero]
  change UC.advantage (composeFamily hCom2Hybrid fun s => (fHComWord s cap).toProtocol)
      (composeFamily hCom2Hybrid fun s => (fHCom s cap).toProtocol)
      (dummyAdversary 2 _ _) (dummyAdversary 2 _ _) C Z κ z ≤ 0
  rw [UC.advantage, exec_composeFamily_dummy, exec_composeFamily_dummy]
  refine (SSP.advantage_parFinDep_le_sum
    (fun s => corruptRouter C ((fHComWord s cap).toProtocol κ C))
    (fun s => corruptRouter C ((fHCom s cap).toProtocol κ C))
    (absorbMultiHybrid C hCom2Hybrid Z κ z)).trans_eq (Finset.sum_eq_zero fun s _ => ?_)
  rw [SSP.advantage, Game.advantage_eq_zero_iff]
  let D := SSP.hybridDistinguisherDep
    (fun j => corruptRouter C ((fHComWord j cap).toProtocol κ C))
    (fun j => corruptRouter C ((fHCom j cap).toProtocol κ C))
    (absorbMultiHybrid C hCom2Hybrid Z κ z) s
  have h1 := exec_dummyAdversary (fHComWord s cap).toProtocol C (fun _ _ => D) κ []
  have h2 := exec_dummyAdversary (fHCom s cap).toProtocol C (fun _ _ => D) κ []
  change ((corruptRouter C ((fHComWord s cap).toProtocol κ C)).run D).eval =
    ((corruptRouter C ((fHCom s cap).toProtocol κ C)).run D).eval
  rw [← congrArg ProbComp.eval h1, ← congrArg ProbComp.eval h2]
  exact eval_exec_fHComWord_eq s cap (dummyAdversary 2 _ _) C (fun _ _ => D) κ []

/-- Exact `0`-error dummy-adversary execution equivalence between `hCom2WordProtocol cap` and
`(fHCom2Word cap).toProtocol` with `hCom2Sim`, chaining `eval_exec_composeFamily_fHComWord_eq`,
`eval_exec_hCom2_dummy_eq` (`Compose.lean`), and `eval_exec_fHCom2Word_eq`. -/
theorem eval_exec_hCom2Word_dummy_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))))
    (κ : ℕ) (z : List Bool) :
    (exec (hCom2WordProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHCom2Word cap).toProtocol hCom2Sim C Z κ z).eval :=
  (eval_exec_composeFamily_fHComWord_eq cap C Z κ z).trans
    ((eval_exec_hCom2_dummy_eq cap C Z κ z).trans
      (eval_exec_fHCom2Word_eq cap hCom2Sim C Z κ z).symm)

/-- Exact `0`-error composed-simulator execution equivalence between `hCom2WordProtocol cap` under
any adversary `A` and `(fHCom2Word cap).toProtocol` under `compSim hCom2Sim A`. -/
theorem eval_exec_hCom2Word_compSim_eq (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R) (κ : ℕ) (z : List Bool) :
    (exec (hCom2WordProtocol cap) A C Z κ z).eval =
      (exec (fHCom2Word cap).toProtocol (compSim hCom2Sim A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy (hCom2WordProtocol cap) A, exec_compSim]
  exact eval_exec_hCom2Word_dummy_eq cap C (absorbAdversary C A Z) κ z

/-- Exact `0`-error pointwise distinguishing advantage between `hCom2WordProtocol cap` under any
adversary `A` and `(fHCom2Word cap).toProtocol` under `compSim hCom2Sim A`. -/
theorem advantage_hCom2Word_compSim_eq_zero (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R) (κ : ℕ) (z : List Bool) :
    advantage (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol A
      (compSim hCom2Sim A) C Z κ z = 0 := by
  dsimp only [advantage]
  rw [eval_exec_hCom2Word_compSim_eq]
  exact Game.advantage_self _

/-! ### 5. Source/target profiles, `ConcreteEmulates`, and `EmulatesOn` -/

/-- Library construction (no cited definition): unrestricted uniform strict-PPT real-world
computational UC profile for `hCom2WordProtocol cap` at `hCom2RealNetPort` (#1212, #8377). -/
@[expose] def hCom2Source (Q R : Type) :
    Computational.Profile 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R :=
  Computational.Profile.all hCom2RealNetPort

/-- Library construction (no cited definition): ideal-world computational UC profile for
`(fHCom2Word cap).toProtocol` and `(fHCom2 cap).toProtocol` at `hCom2IdealNetPort`, imposing no
extra predicates beyond strict PPT (#1212, #8377). -/
@[expose] def hCom2Target (Q R : Type) :
    Computational.Profile 2 HComInput HComOutput HCom2Backdoor (Option HComOutput) Q R :=
  Computational.Profile.all hCom2IdealNetPort

/-- Concrete `RuntimeBudget`-indexed real-world profile for `hCom2WordProtocol cap` over control
port `control` (#11047, #1212). -/
@[expose] def hCom2RuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomPartyPort control (hCom2Source Q R) (fun _ => 0)

/-- Concrete `RuntimeBudget`-indexed ideal-world profile for `(fHCom2Word cap).toProtocol` over
control port `control` (#11047, #1212). -/
@[expose] def hCom2RuntimeTarget {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComInput HComOutput
      HCom2Backdoor (Option HComOutput) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomPartyPort control (hCom2Target Q R) (fun _ => 0)

/-- `dummyAdversary` satisfies `hCom2Source` eligibility over `hCom2RealNetPort`. -/
theorem hCom2Source_eligible_dummy :
    (hCom2Source
        (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)))).Eligible
      hCom2RealNetPort (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 hCom2RealNetPort, trivial⟩

/-- Intermediate step toward `#1212` (leaves `hCom2Target` uncapped without `ExecCap`, `#10521`;
pull-based word-port model, not ITM UC [Canetti2020]): `RuntimeBudget`-indexed `0`-error
`Computational.ConcreteWitness` pairing any strict-PPT adversary `A` with `compSim hCom2Sim A`
across all four static corruption sets `C ⊆ Fin 2`. -/
theorem hCom2_concreteWitness (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R}
    (hA : (hCom2Source Q R).Eligible control A) :
    Computational.ConcreteWitness (hCom2RuntimeSource control) (hCom2RuntimeTarget control)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol A (compSim hCom2Sim A)
      (fun _ b => b) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq ⟨isPPT_compSim_hCom2Sim hA.1, trivial⟩
    (fun _ _ _ _ _ h => h) (eval_exec_hCom2Word_compSim_eq cap A)

/-- Intermediate step toward `#1212` (leaves `hCom2Target` uncapped without `ExecCap`, `#10521`;
pull-based word-port model, not ITM UC [Canetti2020]): `RuntimeBudget`-indexed `0`-error
`Computational.ConcreteEmulates` of `(fHCom2Word cap).toProtocol` by `hCom2WordProtocol cap` over
any control port `control`, with identity budget map and zero statistical error. -/
theorem hCom2_concreteEmulates (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (hCom2RuntimeSource control) (hCom2RuntimeTarget control)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨compSim hCom2Sim _, hCom2_concreteWitness cap control hA⟩

/-- Intermediate step toward `#1212` (pull-based word-port model with uncapped target `#10521`, not
ITM UC [Canetti2020]): designated uniform strict-PPT `Computational.Witness` pairing
`dummyAdversary` directly with `hCom2Sim` over `hCom2RealNetPort`, for every strict-PPT
environment `Z` and uniform strict-PPT sampler `draw` across all four static corruption sets. -/
theorem hCom2DummyWitness (cap : ℕ → ℕ) :
    Computational.Witness hcomPartyPort hCom2RealNetPort
      (hCom2Source
        (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))))
      (hCom2Target
        (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))))
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol
      (dummyAdversary 2 _ _) hCom2Sim where
  eligible := ⟨hCom2Sim_isPPT, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ draw _ := negligible_of_le negligible_zero fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ => by
      rw [Game.advantage, eval_exec_hCom2Word_dummy_eq]
      exact (Game.advantage_self _).le

/-- Intermediate step toward `#1212` (leaves `hCom2Target` uncapped without `ExecCap`, `#10521`;
pull-based word-port model, not ITM UC [Canetti2020]): designated uniform strict-PPT
`Computational.Witness` pairing any strict-PPT adversary `A` with `compSim hCom2Sim A`. -/
theorem hCom2_witness (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R}
    (hA : (hCom2Source Q R).Eligible control A) :
    Computational.Witness hcomPartyPort control (hCom2Source Q R) (hCom2Target Q R)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol A (compSim hCom2Sim A) :=
  (hCom2_concreteWitness cap control hA).toWitness_runtime (.const 0) fun _ _ => negligible_zero

/-- Intermediate step toward `#1212` (leaves `hCom2Target` uncapped without `ExecCap`, `#10521`;
pull-based word-port model, not ITM UC [Canetti2020]): uniform strict-PPT
`Computational.EmulatesOn` realizing `(fHCom2Word cap).toProtocol` from `hCom2WordProtocol cap`
(`hCom2WordProtocol_isPPT` certifies the real protocol endpoint and `fHCom2Word_isPPT` certifies
the ideal endpoint). -/
theorem hCom2_emulatesOn_fHCom2Word (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomPartyPort control (hCom2Source Q R) (hCom2Target Q R)
      (hCom2WordProtocol cap) (fHCom2Word cap).toProtocol :=
  (hCom2_concreteEmulates cap control).toEmulatesOn_runtime (.const 0) fun _ _ => negligible_zero

/-- Intermediate step toward `#1212` (same model boundary and uncapped-target restriction as
`hCom2_emulatesOn_fHCom2Word`, `#10521`): transfers `hCom2_emulatesOn_fHCom2Word` to the
abstract-state ideal functionality `(fHCom2 cap).toProtocol` via exact execution equivalence
`eval_exec_fHCom2Word_eq`. -/
theorem hCom2_emulatesOn (cap : ℕ → ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomPartyPort control (hCom2Source Q R) (hCom2Target Q R)
      (hCom2WordProtocol cap) (fHCom2 cap).toProtocol :=
  fun A hA =>
    let w := hCom2_witness cap control hA
    ⟨compSim hCom2Sim A, w.eligible, w.carry, fun C Z hZ =>
      Game.Indistinguishable.trans (w.close C Z hZ)
        (Computational.Close.of_eval_eq fun κ z => eval_exec_fHCom2Word_eq cap _ C Z κ z)⟩

/-! ### 6. Checked boundary and non-vacuity witnesses (`private example`) -/

-- Scaling non-vacuity at `cap κ = κ`: both protocol endpoints are uniform strict PPT, and an
-- auxiliary-input-reading strict-PPT environment `Z` with the strict-PPT sampler `draw κ = 1^κ`
-- passes `hCom2Source.Tests` and `hCom2RuntimeSource.tester` at every `κ` and static corruption set
-- `C` under one polynomial `RuntimeBudget` schedule, where the certified advantage is `0`.
private example (C : Finset (Fin 2)) :
    let cap : ℕ → ℕ := fun κ => κ
    let D := dummyAdversary 2
      (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
      (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)))
    let Z : Environment 2 HComInput HComOutput
        (RoutedNetQ 2 HComInput (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor)))
        (RoutedNetR HComOutput (Empty ⊕ RoutedNetR HComOutput (Option HComOutput))) :=
      fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (hCom2WordProtocol cap).IsPPT hcomPartyPort hCom2CompNetPort ∧
      (fHCom2Word cap).IsPPT hcomPartyPort hcom2BackPort ∧
      (hCom2Source _ _).Tests hcomPartyPort hCom2RealNetPort D C Z ∧
      IsPPTOn encUnary encBits draw ∧
      ∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (hCom2RuntimeSource hCom2RealNetPort).tester κ (budget κ) D C Z draw ∧
          Game.advantage (Computational.sampled (exec (hCom2WordProtocol cap) D C Z) draw κ)
            (Computational.sampled (exec (fHCom2Word cap).toProtocol (compSim hCom2Sim D) C Z)
              draw κ) ≤ 0 := by
  intro cap D Z draw
  have hcap : ComputableInPolyTime cap encUnary encNat := by realize_ppt
  have hZ : Z.IsPPT hcomPartyPort hCom2RealNetPort :=
    (by realize_ppt : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
      encEnvParam encBool).isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  exact ⟨hCom2WordProtocol_isPPT hcap, fHCom2Word_isPPT hcap, ⟨hZ, trivial⟩, hdraw, budget, hpoly,
    fun κ =>
      have ht := ⟨trivial, Nat.zero_le _, hrun κ⟩
      ⟨ht, (hCom2_concreteWitness cap hCom2RealNetPort hCom2Source_eligible_dummy).bound
        κ (budget κ) C Z draw ht⟩⟩

-- Boundary rejection: `hCom2RuntimeSource` admits no environment, sampler, adversary, or corruption
-- set at the degenerate zero-state `RuntimeBudget`.
private example (κ : ℕ) {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 HComInput HComOutput
      (MultiNetQ 2 Empty (RoutedNetQ 2 HComInput HComBackdoor))
      (Empty ⊕ RoutedNetR HComOutput (Option HComOutput)) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (draw : Computational.Sampler) :
    ¬ (hCom2RuntimeSource control).tester κ ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ A C Z draw :=
  fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun

end Cslib.Crypto.Protocols.UC

end
