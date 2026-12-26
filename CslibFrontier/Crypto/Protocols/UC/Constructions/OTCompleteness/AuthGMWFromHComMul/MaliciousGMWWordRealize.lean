/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Realize
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Finite
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT
import CslibFrontier.Tactic.RealizePPT

/-!
# Intermediate Synchronous-Barrier Strict-PPT Composition of Malicious GMW over `fHComMulWord`

Intermediate `#1212` composition milestone (falls short of a distributed, party-local,
circuit-independent strict-PPT UC realization because it composes `maliciousGMWAuthHybrid 2 wIn
wOut C` with `authGMW2WordProtocol (gmwCap 2 wIn wOut C)`, inheriting `authGMW2HybridWord`'s
monolithic `finalizeWire` synchronous barrier, cross-party `wireCmd` reads, `i ∈ C`
short-circuiting, atomic honest `ready` logs via `agmwSetReadyWord`, and `Finset.Nonempty`-gated
`AGMWNetQ.abort` via `agmwSetAbortWord`, plus fixed `(wIn, wOut, C)` circuit uniformity;
unresolved scope tracked under `#1212` / `#5285` / `#5293` / `#10521`). Composes
`maliciousGMWAuthHybrid 2 wIn wOut C` (`MaliciousGMW`) with
`authGMW2WordProtocol (gmwCap 2 wIn wOut C)` (`AuthGMWFromHComMul.WordState`)
as `maliciousGMW2WordProtocol wIn wOut C` directly over `fHComMulWord` and certifies fixed-instance
uniform strict PPT (`maliciousGMW2WordProtocol_isPPT_of_fixedFinite`), concrete
`RuntimeBudget`-indexed emulation (`maliciousGMW2Word_concreteEmulates_of_syncBarrier`), and
asymptotic runtime emulation
(`maliciousGMW2Word_emulatesOn_admissible_of_syncBarrier`) against
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` across all four static corruption sets
`C ∈ {∅, {0}, {1}, {0, 1}}` (#1212, #5285, #5293, #8377, #10521, #11047).

## Model boundary

Every result is an intermediate step toward #1212 (not a registered textbook endpoint and not
unrestricted `Computational.Realizes`) in this library's two-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean`, `PPT.lean`, and `RuntimeConcrete.lean`),
with zero computational hardness assumptions and ideal
`fHComMulWord (authGMW2MulCap (gmwCap 2 wIn wOut C))` as the hybrid functionality. No equivalence
to interactive Turing machine UC [Canetti2020] is claimed:

* `maliciousGMW2WordProtocol wIn wOut C` fixes `(wIn, wOut, C)` at the protocol level via
  `maliciousGMWAuthHybrid 2 wIn wOut C` and `gmwCap 2 wIn wOut C`; uniform growing-circuit-family
  SFE remains tracked in #5285.
* `maliciousGMW2WordSource wIn wOut control` uses `maliciousGMW2WordRealNetPort wIn wOut`, imposes
  `SteadyAdversaryAdmissible` on general adversaries `A` (excluding stateful adversaries whose
  additive growth depends on `PPTParam.replyBound` or whose per-activation request cost depends on
  untruncated replies; #5293), and imposes no extra restriction (`tester := fun _ _ _ => True`)
  on strict-PPT environments `Z`.
* Against `dummyAdversary 2 (RoutedNetQ 2 (SFEInput (BitString wIn)) (Unit ⊕ AGMWRealQ))
  (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AGMWRealR))`,
  `maliciousGMW2WordDummySim wIn wOut C` and `maliciousGMW2WordDummyWitness_of_syncBarrier`
  establish simulation directly with `steadyAdversaryAdmissible_dummy` and
  `maliciousGMW2WordDummySim_isPPT_of_fixedFinite`.
* The target profile is uncapped `maliciousGMWAuthTarget 2 wIn wOut Q R` at `gmwAuthIdealNetPort 2
  wIn wOut` without an `ExecCap` bound (#10521). Although `fsfe` has constant-length replies,
  `maliciousGMW2WordRealNetPort wIn wOut` carries `agmwRealNetPort` replies (`HComMulOutput` and
  `HComMulBackR` payloads such as `openedLin` lists and `mulStatus` specs) whose lengths are not
  bounded independently of environment queries and state.
* Because `(exec (maliciousGMW2WordProtocol wIn wOut C) A Cset Z κ z).eval` matches
  `(exec (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol _ Cset Z κ z).eval` with exact
  distinguishing error `0` for every `(A, Cset, Z, κ, z)` (composed via `exec_eq_exec_dummy`,
  `exec_compose_dummy`, `eval_exec_authGMW2Word_dummy_eq`, `eval_exec_fAuthGMWWord_eq`,
  `eval_exec_compose_hybridSim`, `exec_maliciousGMWAuth_eq`, and `exec_compSim`),
  `Computational.ConcreteWitness.of_eval_eq` and
  `Computational.ConcreteEmulates.toEmulatesOn_runtime` yield both `Computational.ConcreteEmulates`
  and `Computational.EmulatesOn` without requiring either a uniform `κ`-only `Machine.IsBounded`
  call-count bound on general adversaries `A` or the `ExecReplyBoundedOn` execution reply-length
  premise of `CslibFrontier/Crypto/Protocols/UC/RuntimeCompositionConcrete.lean` (`dummyAdversary`
  does satisfy `Machine.IsBounded 1` at every port, whereas a uniform `κ`-only `ExecReplyBoundedOn`
  reply-length bound cannot hold for `dummyAdversary` over `maliciousGMW2WordRealNetPort`).
* `authGMW2HybridWord`'s outer-network `finalizeWire` activation remains a monolithic synchronous
  public-control barrier and `AGMWNetQ.abort` branches directly on `Finset.Nonempty` with zero
  `fHComMulWord` calls; `fHComMulWord` itself remains an ideal hybrid functionality not yet realized
  from bit OT under #1212.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordCompNetPort`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordRealNetPort`: unrouted and routed composed network
  word ports for `maliciousGMW2WordProtocol`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordProtocol`: two-party composed protocol
  `compose (maliciousGMWAuthHybrid 2 wIn wOut C) (authGMW2WordProtocol (gmwCap 2 wIn wOut C))`
  directly over `fHComMulWord (authGMW2MulCap (gmwCap 2 wIn wOut C))`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordDummySim`: composed straight-line dummy simulator
  `compSim (maliciousGMWAuthSim 2 wIn wOut C) (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C)))`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordRuntimeSource`: asymptotic and
  `RuntimeBudget`-indexed admissibility profiles at `maliciousGMW2WordRealNetPort wIn wOut`.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordSource_eligible_dummy`: `dummyAdversary` is eligible
  for `maliciousGMW2WordSource` at the routed real-network port.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordProtocol_isPPT_of_fixedFinite`: intermediate
  fixed-instance / synchronous-barrier strict-PPT certificate for
  `maliciousGMW2WordProtocol wIn wOut C` over `(sfePartyPort 2 wIn wOut,
  maliciousGMW2WordCompNetPort)` (`#1212` / `#5285`).
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordDummySim_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMW2WordSim_of_fixedFinite`: intermediate
  fixed-instance / synchronous-barrier strict-PPT simulator certificates against
  `gmwAuthIdealNetPort 2 wIn wOut` (`#1212` / `#5285`).
* `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMW2Word_dummy_eq`,
  `Cslib.Crypto.Protocols.UC.eval_exec_maliciousGMW2Word_eq`: exact zero-error execution
  identities against `fsfe (MPC.circuitFunctionality 2 wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2Word_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2Word_concreteEmulates_of_syncBarrier`:
  synchronous-barrier `RuntimeBudget`-indexed strict-PPT witnesses and concrete emulation of
  `fsfe`.
* `Cslib.Crypto.Protocols.UC.maliciousGMW2WordDummyWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2WordWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMW2Word_emulatesOn_admissible_of_syncBarrier`:
  synchronous-barrier asymptotic strict-PPT UC witnesses and emulation directly over
  `fHComMulWord`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability Cslib.Encoding Cslib.Circuits

/-! ### Ports, protocol, simulator, and admissibility profiles -/

/-- Unrouted network port of `maliciousGMW2WordProtocol`: the outer `Unit` trigger port of
`maliciousGMWAuthHybrid` beside the routed network port `agmwRealNetPort` of `authGMW2WordProtocol`
over `fHComMulWord`. -/
abbrev maliciousGMW2WordCompNetPort : WordPort (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) :=
  WordPort.sum (WordPort.ofDecoder Decoder.unit Decoder.unit) agmwRealNetPort

/-- Routed real-world network port of `maliciousGMW2WordProtocol wIn wOut`: routes outer SFE party
inputs/outputs beside `maliciousGMW2WordCompNetPort`. -/
abbrev maliciousGMW2WordRealNetPort (wIn wOut : ℕ) :
    WordPort (RoutedNetQ 2 (SFEInput (BitString wIn)) (Unit ⊕ AGMWRealQ))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AGMWRealR)) :=
  WordPort.sum (sfePartyPort 2 wIn wOut) maliciousGMW2WordCompNetPort

/-- Composed two-party malicious GMW protocol directly over `fHComMulWord`, obtained by composing
`maliciousGMWAuthHybrid 2 wIn wOut C` with `authGMW2WordProtocol (gmwCap 2 wIn wOut C)`. -/
@[expose] def maliciousGMW2WordProtocol (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Protocol 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) :=
  compose (maliciousGMWAuthHybrid 2 wIn wOut C) (authGMW2WordProtocol (gmwCap 2 wIn wOut C))

/-- Straight-line dummy-adversary simulator for `maliciousGMW2WordProtocol wIn wOut C` against
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)`. -/
@[expose] def maliciousGMW2WordDummySim (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Adversary 2
      (RoutedNetQ 2 (SFEInput (BitString wIn)) (Unit ⊕ AGMWRealQ))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AGMWRealR))
      (GMWAuthIdealQ 2 wIn) (GMWAuthIdealR 2 wOut) :=
  compSim (maliciousGMWAuthSim 2 wIn wOut C)
    (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C)))

/-- Source profile for `maliciousGMW2WordProtocol` at control port `control`: admits every
adversary satisfying `SteadyAdversaryAdmissible (maliciousGMW2WordRealNetPort wIn wOut) control`
and places no extra tester restriction on strict-PPT environments `Z`. -/
@[expose] def maliciousGMW2WordSource (wIn wOut : ℕ) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R where
  network := maliciousGMW2WordRealNetPort wIn wOut
  adversary := SteadyAdversaryAdmissible (maliciousGMW2WordRealNetPort wIn wOut) control
  tester := fun _ _ _ => True

/-- Concrete `RuntimeBudget`-indexed source profile corresponding to
`maliciousGMW2WordSource wIn wOut control`, with reply-cap floor `0`. -/
@[expose] def maliciousGMW2WordRuntimeSource (wIn wOut : ℕ) {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 wIn wOut) control
    (maliciousGMW2WordSource wIn wOut control) (fun _ => 0)

/-- `dummyAdversary` satisfies `maliciousGMW2WordSource` eligibility over
`maliciousGMW2WordRealNetPort wIn wOut`. -/
theorem maliciousGMW2WordSource_eligible_dummy (wIn wOut : ℕ) :
    (maliciousGMW2WordSource wIn wOut (maliciousGMW2WordRealNetPort wIn wOut)).Eligible
      (maliciousGMW2WordRealNetPort wIn wOut) (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 (maliciousGMW2WordRealNetPort wIn wOut),
    steadyAdversaryAdmissible_dummy 2 (maliciousGMW2WordRealNetPort wIn wOut)⟩

/-! ### Protocol uniform strict-PPT certificate -/

private theorem exists_isCostBounded_maliciousGMWAuthHybrid (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    ∃ B : ℕ, ∀ q (s : Fin 2 → Bool), OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) fun a => ((authGMWPartyPort 2).query a).length + 1)
      ((maliciousGMWAuthHybridHandle 2 wIn wOut C q).run s) B := by
  have := finite_sfeInput wIn
  have := finite_authGMWOutput
  have : ∀ q, Finite (probOracleSpec (partySpec 2 (AuthGMWInput 2) AuthGMWOutput) q) := by
    rintro (k | q)
    · exact inferInstanceAs (Finite (Fin (k + 1)))
    · exact inferInstanceAs (Finite (Option AuthGMWOutput))
  obtain ⟨B, hB⟩ := OracleComp.exists_forall_isCostBounded
    (Sum.elim (fun _ => 0) fun a => ((authGMWPartyPort 2).query a).length + 1)
    fun x : ((Fin 2 × SFEInput (BitString wIn)) ⊕ Unit) × (Fin 2 → Bool) =>
      (maliciousGMWAuthHybridHandle 2 wIn wOut C x.1).run x.2
  exact ⟨B, fun q s => hB (q, s)⟩

private theorem isCostBounded_hybridWrap_maliciousGMWAuthHybrid (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {B : ℕ}
    (hB : ∀ q (s : Fin 2 → Bool), OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) fun a => ((authGMWPartyPort 2).query a).length + 1)
      ((maliciousGMWAuthHybridHandle 2 wIn wOut C q).run s) B)
    (p : PPTParam 2)
    (q : (Fin 2 × SFEInput (BitString wIn)) ⊕ (Unit ⊕ AGMWRealQ))
    (s : (maliciousGMWAuthHybrid 2 wIn wOut C p.secParam p.corrupted).State) :
    OracleComp.IsCostBounded
      (WordInterface.protocol (authGMWPartyPort 2) agmwRealNetPort).requestCost
      (((hybridWrap (NQ := AGMWRealQ) (NR := AGMWRealR)
        (maliciousGMWAuthHybrid 2 wIn wOut C p.secParam p.corrupted)).handle q).run s)
      (B + q.elim (fun _ => 0) fun a => (maliciousGMW2WordCompNetPort.query a).length) := by
  rcases q with ix | u | sq
  · rw [hybridWrap_handle_inl]
    exact (isCostBounded_liftParty _ (hB (.inl ix) s)).mono (Nat.le_add_right _ _)
  · rw [hybridWrap_handle_inr_inl]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((isCostBounded_liftParty _ (hB (.inr u) s)).mono (Nat.le_add_right _ _))
  · rw [hybridWrap_handle_inr_inr]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.IsCostBounded.query _).mono (Nat.le_add_left _ _))

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(wIn, wOut, |C|)` strict PPT across growing circuit families because `(wIn, wOut, C)`
and constant `gmwCap 2 wIn wOut C` are fixed outside `Protocol.IsPPT`, the outer hybrid step uses
`maliciousGMWAuthHybridFixedFiniteCert` via `IsOraclePPTOn.finite_cases`, and the subprotocol
retains `authGMW2HybridWord`'s synchronous-barrier stand-ins; not ITM UC [Canetti2020]):
`maliciousGMW2WordProtocol wIn wOut C` satisfies `Protocol.IsPPT` over party port
`sfePartyPort 2 wIn wOut` and unrouted network port `maliciousGMW2WordCompNetPort`. -/
theorem maliciousGMW2WordProtocol_isPPT_of_fixedFinite (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    (maliciousGMW2WordProtocol wIn wOut C).IsPPT
      (sfePartyPort 2 wIn wOut) maliciousGMW2WordCompNetPort := by
  obtain ⟨d, hd⟩ := authGMW2WordProtocol_exists_linear_cert (cap := gmwCap 2 wIn wOut C)
    (.const (gmwCapVal 2 wIn wOut C))
  obtain ⟨B, hB⟩ := exists_isCostBounded_maliciousGMWAuthHybrid wIn wOut C
  refine ((maliciousGMWAuthHybridFixedFiniteCert 2 wIn wOut C).hybridWrap
      (nq := agmwRealNetPort)).isPPT_comp_of_steady_of_reply_le d (fun _ _ _ => ?_)
    (fun _ w => B + (maliciousGMW2WordCompNetPort.query
      (maliciousGMW2WordCompNetPort.queryDecoder.decode w)).length)
    (by realize_ppt) (fun p req s => ?_) (fun _ => 256) (.const 256) hd
  · dsimp only [PPTCertificate.hybridWrap, PPTCertificate.hybridWrapWith,
      PPTCertificate.hybridWrapWithEquiv]
    simp only [growth_maliciousGMWAuthHybridFixedFiniteCert, le_refl]
  · refine (isCostBounded_hybridWrap_maliciousGMWAuthHybrid wIn wOut C hB p _ s).mono
      (Nat.add_le_add_left ?_ B)
    rcases req with ⟨_ | _, w⟩
    · exact Nat.zero_le _
    · exact le_rfl

/-! ### Simulator uniform strict-PPT certificates -/

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(wIn, wOut, |C|)` strict PPT across growing circuit families because `(wIn, wOut, C)`
and constant `gmwCap 2 wIn wOut C` are fixed outside `Adversary.IsPPT`, the outer simulator uses
`isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite` via `IsOraclePPTOn.finite_cases`, and the inner
simulator targets `authGMW2HybridWord`'s synchronous-barrier interface; not ITM UC [Canetti2020]):
`maliciousGMW2WordDummySim wIn wOut C` satisfies `Adversary.IsPPT` over
`(gmwAuthIdealNetPort 2 wIn wOut, maliciousGMW2WordRealNetPort wIn wOut)`. -/
theorem maliciousGMW2WordDummySim_isPPT_of_fixedFinite (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    (maliciousGMW2WordDummySim wIn wOut C).IsPPT
      (gmwAuthIdealNetPort 2 wIn wOut) (maliciousGMW2WordRealNetPort wIn wOut) :=
  isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite 2 wIn wOut C
    (maliciousGMW2WordRealNetPort wIn wOut)
    (Adversary.IsPPT.hybridSim (sfePartyPort 2 wIn wOut)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMW2SimWord_isPPT (cap := gmwCap 2 wIn wOut C) (.const (gmwCapVal 2 wIn wOut C))))

/-- Replies of the simulated outer network port exceed the encoded simulator state by at most a
constant per unit of request cost. -/
private theorem length_hybridSim_authGMW2SimWord_reply_le (wIn wOut : ℕ) {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (p : PPTParam 2)
    (q : RoutedNetQ 2 (SFEInput (BitString wIn)) (Unit ⊕ AGMWRealQ))
    (s : (authGMW2SimWord cap p.secParam p.corrupted).State)
    (y : RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AGMWRealR) ×
      (authGMW2SimWord cap p.secParam p.corrupted).State)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (gmwAuthRealNetPort 2 wIn wOut)) p.replyBound
      (((hybridSim (authGMW2SimWord cap) p.secParam p.corrupted).handle q).run s))) :
    ((maliciousGMW2WordRealNetPort wIn wOut).reply y.1).length ≤
      (((authGMW2SimWordCertificate hcap).codec p.secParam p.corrupted).enc s).length +
        (wOut + 2 ^ 16) * (((maliciousGMW2WordRealNetPort wIn wOut).query q).length + 1) := by
  have houter (prog : ProbOracleComp (netSpec (GMWAuthRealQ 2 wIn) (GMWAuthRealR 2 wOut))
        (GMWAuthRealR 2 wOut))
      (h : y ∈ OracleComp.support (ProbOracleComp.lowerWith
        (WordInterface.net (gmwAuthRealNetPort 2 wIn wOut)) p.replyBound
        ((StateT.lift (outerReply <$> prog)).run s))) :
      ((maliciousGMW2WordRealNetPort wIn wOut).reply y.1).length ≤ wOut + 2 ^ 16 := by
    rw [StateT.run_lift_map, ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at h
    obtain ⟨x, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
    rcases x with o | u | _
    · exact (Nat.succ_le_succ (length_sfePartyPort_reply_le 2 wIn wOut o)).trans (by omega)
    · exact (show 2 ≤ _ by omega)
    · exact (Nat.succ_le_succ (length_sfePartyPort_reply_le 2 wIn wOut none)).trans (by omega)
  have hconst (L k : ℕ) : wOut + 2 ^ 16 ≤ L + (wOut + 2 ^ 16) * (k + 1) :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
  rcases q with pq | u | subQ
  · exact (houter _ hy).trans (hconst _ _)
  · exact (houter _ hy).trans (hconst _ _)
  · change y ∈ OracleComp.support (ProbOracleComp.lowerWith _ _ (liftSubNet
      (((fun r => Sum.inr (Sum.inr r)) <$>
        (authGMW2SimWord cap p.secParam p.corrupted).handle subQ).run s))) at hy
    rw [StateT.run_map, liftSubNet, OracleComp.interpret_map, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_map] at hy
    obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    have hstep := (authGMW2SimWordCertificate_step_le hcap p.secParam p.corrupted _ subQ s u
      (support_lowerWith_liftSubNet (sfePartyPort 2 wIn wOut)
        (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWPartyPort 2) (authGMWBackPort 2)
        p.replyBound _ hu)).1
    change (agmwRealNetPort.reply u.1).length + 1 + 1 ≤ _ +
      (wOut + 2 ^ 16) * ((agmwRealNetPort.query subQ).length + 1 + 1 + 1)
    refine (Nat.add_le_add_right hstep 2).trans ?_
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (by nlinarith) _

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` / `#5293` (falls
short of uniform `poly(wIn, wOut, |C|)` strict PPT across growing circuit families because
`(wIn, wOut, C)` and constant `gmwCap 2 wIn wOut C` are fixed outside `Adversary.IsPPT`, the outer
simulator uses `isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite` via `IsOraclePPTOn.finite_cases`,
and the inner simulator targets `authGMW2HybridWord`'s synchronous-barrier interface under the
`SteadyAdversaryAdmissible` gate; not ITM UC [Canetti2020]): every `SteadyAdversaryAdmissible`
adversary `A` attacking `maliciousGMW2WordRealNetPort wIn wOut` compiles via `maliciousGMWAuthSim`
and `hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))` to a strict-PPT simulator against
`gmwAuthIdealNetPort 2 wIn wOut`. -/
theorem isPPT_compSim_maliciousGMW2WordSim_of_fixedFinite (wIn wOut : ℕ)
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut))
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : SteadyAdversaryAdmissible (maliciousGMW2WordRealNetPort wIn wOut) control A) :
    (compSim (maliciousGMWAuthSim 2 wIn wOut C)
      (compSim (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) A)).IsPPT
      (gmwAuthIdealNetPort 2 wIn wOut) control := by
  refine isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite 2 wIn wOut C control ?_
  obtain ⟨⟨a, hsteady⟩, budget, hbudget, hsends⟩ := hA
  have hcap : ComputableInPolyTime (gmwCap 2 wIn wOut C) encUnary encNat := .const _
  exact a.isPPT_comp_of_steady_of_reply_le ((authGMW2SimWordCertificate hcap).hybridSim
      (sfePartyPort 2 wIn wOut) (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWPartyPort 2) agmwCompNetPort (authGMWBackPort 2))
    hsteady budget hbudget (fun p req s => hsends p req.2 s) (fun _ => wOut + 2 ^ 16) (.const _)
    (length_hybridSim_authGMW2SimWord_reply_le wIn wOut hcap)

/-! ### Exact zero-error execution identities and UC realization theorems -/

/-- **Exact zero-error dummy execution identity:** for every static coalition `Cset`, environment
`Z`, security parameter `κ`, and auxiliary input `z`, executing `maliciousGMW2WordProtocol` with
the dummy adversary equals executing `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` with
`maliciousGMW2WordDummySim`. -/
theorem eval_exec_maliciousGMW2Word_dummy_eq {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ 2 (SFEInput (BitString wIn)) (Unit ⊕ AGMWRealQ))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AGMWRealR)))
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMW2WordProtocol wIn wOut C) (dummyAdversary 2 _ _) Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (maliciousGMW2WordDummySim wIn wOut C) Cset Z κ z).eval := by
  rw [maliciousGMW2WordProtocol, exec_compose_dummy, eval_exec_authGMW2Word_dummy_eq,
    eval_exec_fAuthGMWWord_eq, ← eval_exec_compose_hybridSim]
  change (exec (maliciousGMWAuthProtocol 2 wIn wOut C)
      (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) Cset Z κ z).eval = _
  rw [exec_eq_exec_dummy, exec_maliciousGMWAuth_eq, ← exec_compSim]
  rfl

/-- **Exact zero-error general-adversary execution identity:** for every adversary `A` attacking
`maliciousGMW2WordRealNetPort wIn wOut`, static coalition `Cset`, environment `Z`, security
parameter `κ`, and auxiliary input `z`, executing `maliciousGMW2WordProtocol` with `A` equals
executing `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` with the composed simulator. -/
theorem eval_exec_maliciousGMW2Word_eq {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type}
    (A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R)
    (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    (exec (maliciousGMW2WordProtocol wIn wOut C) A Cset Z κ z).eval =
      (exec (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
        (compSim (maliciousGMWAuthSim 2 wIn wOut C)
          (compSim (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) A))
        Cset Z κ z).eval := by
  have hZ :
      absorbAdversary Cset
          (compSim (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) A) Z =
        absorbAdversary Cset (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C)))
          (absorbAdversary Cset A Z) := by
    funext κ' z'
    simp only [absorbAdversary, compSim, Machine.liftRight_comp, Machine.link_comp]
  rw [exec_eq_exec_dummy, eval_exec_maliciousGMW2Word_dummy_eq, maliciousGMW2WordDummySim,
    exec_compSim, exec_compSim, hZ]

/-- Intermediate `#1212` step (retaining `authGMW2HybridWord`'s monolithic synchronous
`finalizeWire` barrier with cross-party `wireCmd` reads, `i ∈ C` short-circuiting, atomic honest
`ready` logs, and `Finset.Nonempty`-gated `AGMWNetQ.abort`, at fixed `(wIn, wOut, C)`, with the
`SteadyAdversaryAdmissible` gate (`#5293`) and an uncapped target profile (`#10521`); not
unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]; unresolved scope tracked under
`#1212` / `#5285` / `#5293` / `#10521`): every eligible adversary `A` has an explicit strict-PPT
simulator witnessing zero-error `RuntimeBudget`-indexed concrete emulation of
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` by `maliciousGMW2WordProtocol wIn wOut C` over
`fHComMulWord`. -/
theorem maliciousGMW2Word_concreteWitness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : (maliciousGMW2WordSource wIn wOut control).Eligible control A) :
    Computational.ConcreteWitness
      (maliciousGMW2WordRuntimeSource wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 wIn wOut) control
        (maliciousGMWAuthTarget 2 wIn wOut Q R) (fun _ => 0))
      (maliciousGMW2WordProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMWAuthSim 2 wIn wOut C)
        (compSim (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) A))
      (fun _ b => b) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq
    ⟨isPPT_compSim_maliciousGMW2WordSim_of_fixedFinite wIn wOut C hA.2, trivial⟩
    (fun _ _ _ _ _ h => ⟨trivial, h.2⟩)
    (fun Cset Z κ z => eval_exec_maliciousGMW2Word_eq C A Cset Z κ z)

/-- Intermediate `#1212` step (retaining `authGMW2HybridWord`'s monolithic synchronous
`finalizeWire` barrier with cross-party `wireCmd` reads, `i ∈ C` short-circuiting, atomic honest
`ready` logs, and `Finset.Nonempty`-gated `AGMWNetQ.abort`, at fixed `(wIn, wOut, C)`, with the
`SteadyAdversaryAdmissible` gate (`#5293`) and an uncapped target profile (`#10521`); not
unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]; unresolved scope tracked under
`#1212` / `#5285` / `#5293` / `#10521`): `maliciousGMW2WordProtocol wIn wOut C` concretely emulates
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` over `fHComMulWord` with error `0` at every
environment/sampler `RuntimeBudget` (`WithinRuntime`), preserving that environment/sampler
`RuntimeBudget` (the adversary and simulator enter through separate uniform strict-PPT
certificates). -/
theorem maliciousGMW2Word_concreteEmulates_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (maliciousGMW2WordRuntimeSource wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 wIn wOut) control
        (maliciousGMWAuthTarget 2 wIn wOut Q R) (fun _ => 0))
      (maliciousGMW2WordProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨_, maliciousGMW2Word_concreteWitness_of_syncBarrier C control hA⟩

/-- Intermediate `#1212` step (retaining `authGMW2HybridWord`'s monolithic synchronous
`finalizeWire` barrier with cross-party `wireCmd` reads, `i ∈ C` short-circuiting, atomic honest
`ready` logs, and `Finset.Nonempty`-gated `AGMWNetQ.abort`, at fixed `(wIn, wOut, C)`, and against
`dummyAdversary` only; not unrestricted `Computational.Realizes` and not ITM UC [Canetti2020];
unresolved scope tracked under `#1212` / `#5285` / `#10521`): `maliciousGMW2WordDummySim wIn wOut C`
witnesses asymptotic strict-PPT emulation of `fsfe (MPC.circuitFunctionality 2 wIn wOut C)` over
`fHComMulWord` at `maliciousGMW2WordRealNetPort wIn wOut`, for every static corruption set. -/
theorem maliciousGMW2WordDummyWitness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) :
    Computational.Witness (sfePartyPort 2 wIn wOut) (maliciousGMW2WordRealNetPort wIn wOut)
      (maliciousGMW2WordSource wIn wOut (maliciousGMW2WordRealNetPort wIn wOut))
      (maliciousGMWAuthTarget 2 wIn wOut
        (RoutedNetQ 2 (SFEInput (BitString wIn)) (Unit ⊕ AGMWRealQ))
        (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AGMWRealR)))
      (maliciousGMW2WordProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol
      (dummyAdversary 2 _ _) (maliciousGMW2WordDummySim wIn wOut C) :=
  Computational.ConcreteWitness.toWitness_runtime (PolynomiallyBounded.const 0)
    (Computational.ConcreteWitness.of_eval_eq
      ⟨maliciousGMW2WordDummySim_isPPT_of_fixedFinite wIn wOut C, trivial⟩
      (fun _ _ _ _ _ h => ⟨trivial, h.2⟩)
      (fun Cset Z κ z => eval_exec_maliciousGMW2Word_dummy_eq C Cset Z κ z))
    (fun _ _ => negligible_zero)

/-- Intermediate `#1212` step (retaining `authGMW2HybridWord`'s monolithic synchronous
`finalizeWire` barrier with cross-party `wireCmd` reads, `i ∈ C` short-circuiting, atomic honest
`ready` logs, and `Finset.Nonempty`-gated `AGMWNetQ.abort`, at fixed `(wIn, wOut, C)`, with the
`SteadyAdversaryAdmissible` gate (`#5293`) and an uncapped target profile (`#10521`); not
unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]; unresolved scope tracked under
`#1212` / `#5285` / `#5293` / `#10521`): for every `control` port and eligible adversary `A`, the
composed simulator is a `Computational.Witness` for `maliciousGMW2WordProtocol wIn wOut C` against
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` over `fHComMulWord`. -/
theorem maliciousGMW2WordWitness_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R}
    (hA : (maliciousGMW2WordSource wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordSource wIn wOut control) (maliciousGMWAuthTarget 2 wIn wOut Q R)
      (maliciousGMW2WordProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol A
      (compSim (maliciousGMWAuthSim 2 wIn wOut C)
        (compSim (hybridSim (authGMW2SimWord (gmwCap 2 wIn wOut C))) A)) :=
  Computational.ConcreteWitness.toWitness_runtime (PolynomiallyBounded.const 0)
    (maliciousGMW2Word_concreteWitness_of_syncBarrier C control hA)
    (fun _ _ => negligible_zero)

/-- Intermediate `#1212` step (retaining `authGMW2HybridWord`'s monolithic synchronous
`finalizeWire` barrier with cross-party `wireCmd` reads, `i ∈ C` short-circuiting, atomic honest
`ready` logs, and `Finset.Nonempty`-gated `AGMWNetQ.abort`, at fixed `(wIn, wOut, C)`, with the
`SteadyAdversaryAdmissible` gate (`#5293`) and an uncapped target profile (`#10521`); not
unrestricted `Computational.Realizes` and not ITM UC [Canetti2020]; unresolved scope tracked under
`#1212` / `#5285` / `#5293` / `#10521`): `maliciousGMW2WordProtocol wIn wOut C` emulates
`fsfe (MPC.circuitFunctionality 2 wIn wOut C)` over `fHComMulWord` against every adversary eligible
for `maliciousGMW2WordSource wIn wOut control`, for every static corruption set. -/
theorem maliciousGMW2Word_emulatesOn_admissible_of_syncBarrier {wIn wOut : ℕ}
    (C : Circuit Boolean.signature (2 * wIn) (2 * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort 2 wIn wOut) control
      (maliciousGMW2WordSource wIn wOut control) (maliciousGMWAuthTarget 2 wIn wOut Q R)
      (maliciousGMW2WordProtocol wIn wOut C)
      (fsfe (MPC.circuitFunctionality 2 wIn wOut C)).toProtocol :=
  (maliciousGMW2Word_concreteEmulates_of_syncBarrier C control).toEmulatesOn_runtime
    (PolynomiallyBounded.const 0) (fun _ _ => negligible_zero)

/-! ### Checked non-vacuity and boundary witnesses -/

/-- Two-party, one-bit test circuit whose outputs are the conjunction and the disjunction of the
two inputs. -/
private def andOrCircuit : Circuit Boolean.signature (2 * 1) (2 * 1) :=
  { size := 2
    program :=
      .gate
        (.gate .empty ⟨.and, fun | 0 => .input 0 | 1 => .input 1⟩)
        ⟨.or, fun | 0 => .input 0 | 1 => .input 1⟩
    outputs := fun | 0 => .gate ⟨0, by decide⟩ | 1 => .gate ⟨1, by decide⟩ }

-- Scaling non-vacuity witness: `maliciousGMW2WordSource` admits `dummyAdversary` as an eligible
-- adversary and an auxiliary-input-reading strict-PPT environment `Z` as a tester, and
-- `maliciousGMW2WordRuntimeSource` admits both, together with a sampler whose output length is the
-- security parameter, at a polynomial schedule of budgets where the advantage is `0`.
private example (Cset : Finset (Fin 2)) :
    let port := maliciousGMW2WordRealNetPort 1 1
    let D : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) _ _ := dummyAdversary 2 _ _
    let S := compSim (maliciousGMWAuthSim 2 1 1 andOrCircuit)
      (compSim (hybridSim (authGMW2SimWord (gmwCap 2 1 1 andOrCircuit))) D)
    let Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
        (RoutedNetQ 2 (SFEInput (BitString 1)) (Unit ⊕ AGMWRealQ))
        (RoutedNetR (SFEOutput (BitString 1)) (Unit ⊕ AGMWRealR)) :=
      fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    (maliciousGMW2WordSource 1 1 port).Eligible port D ∧
      (maliciousGMW2WordSource 1 1 port).Tests (sfePartyPort 2 1 1) port D Cset Z ∧
      Computational.Close (exec (maliciousGMW2WordProtocol 1 1 andOrCircuit) D Cset Z)
        (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
          (maliciousGMW2WordDummySim 1 1 andOrCircuit) Cset Z) ∧
      ∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (maliciousGMW2WordRuntimeSource 1 1 port).tester κ (budget κ) D Cset Z draw ∧
          Game.advantage
            (Computational.sampled
              (exec (maliciousGMW2WordProtocol 1 1 andOrCircuit) D Cset Z) draw κ)
            (Computational.sampled
              (exec (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol S Cset Z)
              draw κ) ≤ 0 := by
  intro port D S Z draw
  have hD : (maliciousGMW2WordSource 1 1 port).Eligible port D :=
    maliciousGMW2WordSource_eligible_dummy 1 1
  have hZ : Z.IsPPT (sfePartyPort 2 1 1) port := by
    have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
        encEnvParam encBool := by
      realize_ppt
    exact hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  exact ⟨hD, ⟨hZ, trivial⟩,
    (maliciousGMW2WordDummyWitness_of_syncBarrier andOrCircuit).close Cset Z ⟨hZ, trivial⟩,
    budget, hpoly, fun κ =>
      let ht := ⟨trivial, Nat.zero_le _, hrun κ⟩
      ⟨ht, (maliciousGMW2Word_concreteWitness_of_syncBarrier andOrCircuit port hD).bound
        κ (budget κ) Cset Z draw ht⟩⟩

-- The protocol and dummy-simulator certificates and the emulation steps instantiate on a concrete
-- circuit at an arbitrary control port.
private example {Q R : Type} (control : WordPort Q R) :
    (maliciousGMW2WordProtocol 1 1 andOrCircuit).IsPPT
        (sfePartyPort 2 1 1) maliciousGMW2WordCompNetPort ∧
      (maliciousGMW2WordDummySim 1 1 andOrCircuit).IsPPT
        (gmwAuthIdealNetPort 2 1 1) (maliciousGMW2WordRealNetPort 1 1) ∧
      Computational.ConcreteEmulates (maliciousGMW2WordRuntimeSource 1 1 control)
        (Computational.ConcreteProfile.ofRuntime (sfePartyPort 2 1 1) control
          (maliciousGMWAuthTarget 2 1 1 Q R) (fun _ => 0))
        (maliciousGMW2WordProtocol 1 1 andOrCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol
        (fun _ b => b) (fun _ _ => 0) ∧
      Computational.EmulatesOn (sfePartyPort 2 1 1) control
        (maliciousGMW2WordSource 1 1 control) (maliciousGMWAuthTarget 2 1 1 Q R)
        (maliciousGMW2WordProtocol 1 1 andOrCircuit)
        (fsfe (MPC.circuitFunctionality 2 1 1 andOrCircuit)).toProtocol :=
  ⟨maliciousGMW2WordProtocol_isPPT_of_fixedFinite 1 1 andOrCircuit,
    maliciousGMW2WordDummySim_isPPT_of_fixedFinite 1 1 andOrCircuit,
    maliciousGMW2Word_concreteEmulates_of_syncBarrier andOrCircuit control,
    maliciousGMW2Word_emulatesOn_admissible_of_syncBarrier andOrCircuit control⟩

-- Boundary check: `maliciousGMW2WordRuntimeSource` rejects a degenerate zero-state `RuntimeBudget`,
-- for every adversary, corruption set, environment, and sampler.
private example {Q R : Type} (control : WordPort Q R)
    (A : ExecAdversary 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1))
      (Unit ⊕ AGMWRealQ) (Unit ⊕ AGMWRealR) Q R) (Cset : Finset (Fin 2))
    (Z : Environment 2 (SFEInput (BitString 1)) (SFEOutput (BitString 1)) Q R)
    (draw : Computational.Sampler) :
    ¬ (maliciousGMW2WordRuntimeSource 1 1 control).tester 0
      ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ A Cset Z draw :=
  fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun

end Cslib.Crypto.Protocols.UC
