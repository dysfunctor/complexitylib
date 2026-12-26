/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordRealize
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MaliciousGMWWordProtocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# Synchronous-Barrier Strict-PPT UC Emulation Steps for `n`-Party Malicious GMW

Intermediate `#1212` composition step module for `maliciousGMWWordProtocol n wIn wOut C`, the
word-state `n`-party malicious GMW protocol obtained by composing
`maliciousGMWAuthHybrid n wIn wOut C` with `authGMWWordProtocol n (gmwCap n wIn wOut C)` over
ideal `fMultiHComWord` and pairwise `fHComMulWord` sessions. It combines
* the pointwise statistical bound `advantage_authGMWWord_dummy_le` and error bounds
  `corruptErr_le_authGMWWordErr` and `negligible_authGMWWordErr` for `authGMWWordErr`,
* the exact zero-error outer simulation equality `exec_maliciousGMWAuth_eq` and the execution
  identities `exec_compose_dummy`, `eval_exec_compose_hybridSim`, and `eval_exec_fAuthGMWWord_eq`,
* the linear-step strict-PPT certificate `authGMWSimWordCertificate` (with
  `authGMWSimWordCertificate_step_le` and `authGMWSimWord_isPPT`), and
* the unrestricted fixed-instance outer simulator composition theorem
  `isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite`

into concrete `RuntimeBudget`-indexed (`Computational.ConcreteEmulates`) and asymptotic
(`Computational.EmulatesOn`) fixed-instance uniform strict-PPT emulation steps targeting
`fsfe (MPC.circuitFunctionality n wIn wOut C)`, for every fixed Boolean circuit `C` and every
static corruption set `Cset : Finset (Fin n)` (#1212, #5285, #5293, #8377, #10521, #11047).

## Statistical error and simulator composition

Unlike the zero-error two-party specialization `maliciousGMW2WordProtocol`, the `n`-party
authenticated-wire layer incurs a nonzero statistical soundness error from sacrificing and
cross-functionality sync checks. Because the outer `maliciousGMWAuthProtocol` to `fsfe` step is
exact (`exec_maliciousGMWAuth_eq`), composing the two layers adds no extra error term:
* `advantage_maliciousGMWWord_dummy_le` and `advantage_maliciousGMWWord_compSim_le` bound the
  distinguishing advantage by
  `gmwCapVal n wIn wOut C * (Cset.card * (n - Cset.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`, where
  `gmwCapVal n wIn wOut C = 2 * (n * wIn) + 2 + 3 * C.size + n * wOut` via `gmwCapVal_eq` and
  `gmwOutBase_eq`. They hold for every `n : ℕ` (including `n = 0`), every `z : List Bool`, and every
  (possibly unbounded) `A` and `Z`, and vanish when `Cset = ∅` or `Cset = Finset.univ` (hence for
  `n ≤ 1`).
* The concrete theorems use `authGMWWordErr n (gmwCap n wIn wOut C) κ`, which replaces
  `Cset.card * (n - Cset.card)` by `n * (n - 1)`. Because `gmwCap n wIn wOut C` is constant in `κ`,
  both polynomial-time computability and `PolynomiallyBounded` hold automatically, so neither the
  concrete nor the asymptotic theorems require any capacity hypothesis.
* For a general `SteadyAdversaryAdmissible` adversary `A`,
  `isPPT_compSim_maliciousGMWWordSim_of_fixedFinite` first composes
  `hybridSim (authGMWSimWord n (gmwCap n wIn wOut C))` with `A` via
  `PPTCertificate.isPPT_comp_of_steady_of_reply_le` using the linear reply bound of
  `authGMWSimWordCertificate_step_le` and the constant bound `length_sfePartyPort_reply_le`, and
  then applies `isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite` on the outside, avoiding any
  admissibility requirement on the intermediate adversary.

`RuntimeBudget` bounds the environment and the auxiliary-input sampler only (reply-cap floor `0`),
and the budget map is the identity; the adversary and simulator enter through separate uniform
strict-PPT certificates.

## Model boundary

Every result is an intermediate step toward #1212, not unrestricted `Computational.Realizes`, in
this library's constant-party, fixed-circuit, single-session, static-corruption, pull-based,
uniform strict-PPT word-port UC model. No computational hardness assumption is used. No equivalence
with interactive Turing machine UC [Canetti2020] is claimed. The `_of_syncBarrier` suffix marks the
following restrictions inherited from `authGMWHybridWord` (which mirrors `authGMWHybrid`):
1. `finalizeWire` and the `Finset.Nonempty`-gated `abort` (gated on nonempty `Cset`) are monolithic
   synchronous barriers that update all honest parties' `ready` or `aborted` flags in one activation
   (at `Cset = ∅`, `abort` is a no-op).
2. `finalizeWire` branches directly on `i ∈ Cset` and inspects the local state and subroutine
   sessions of several parties (as in `authGMWPartyCanFinalize`).
3. The input owner's pairwise linear-opening check (`mpGMWPairLinIn`) is relayed implicitly to the
   other honest parties (as in `authGMWCheckPeerWire`).
4. Sync challenges, sync responses, and opening readiness live in a shared write-once public
   transcript (as in `AuthGMWHybridState.pub`), not in an explicit authenticated broadcast
   subroutine.

Further restrictions (unresolved scope under #1212, #5285, #5293, #10521, and #11047):
* **Hybrid model (#1212):** the protocol runs over ideal
  `authGMWSubFamilyWord n (gmwCap n wIn wOut C)` sessions (one `fMultiHComWord` and `pairCount n`
  pairwise `fHComMulWord` instances). Realizing those subroutines from bit OT is unresolved scope
  under #1212.
* **Fixed party count and circuit (#1212, #5285):** `(n, wIn, wOut, C)` and constant
  `gmwCap n wIn wOut C` are fixed outside `Protocol.IsPPT`, `Adversary.IsPPT`, and
  `IdealFunctionality.IsPPT`, not functions of `κ`. The profiles and strict-PPT theorems require
  `[NeZero n]` because the party port is empty at `n = 0`. Strict-PPT uniformity holds in
  `(κ, replyBound, Cset, request, state)` only, not across growing circuit families. Although the
  outer state codecs are computable polynomial-length binary codecs (`Decoder.bitString n` for
  `maliciousGMWAuthHybrid`, `boundedAuthStateDecoder` for `maliciousGMWAuthSim`, and an
  `O(n * wIn)` binary codec for `fsfe`) and `fsfe_circuitFunctionality_isPPT_of_fixedFinite`
  evaluates `C` via `Cslib.Complexity.evalCircuitOutputs`, the outer hybrid and simulator handlers
  still rely on fixed-instance `IsOraclePPTOn.finite_cases` witnesses (and simulator initialization
  uses `ComputableInPolyTime.of_finite` over `Finset (Fin n)`), and freezing `(n, wIn, wOut, C)`
  leaves the `fsfe` domain finite. Accordingly, the simulator and endpoint certificates carry the
  `_of_fixedFinite` suffix. Realizing uniform growing-circuit-family SFE is separate unresolved
  scope under #1212 and #5285.
* **Adversaries (#5293):** `maliciousGMWWordSource` restricts general adversaries to
  `SteadyAdversaryAdmissible` (excluding stateful adversaries whose additive growth depends on
  `PPTParam.replyBound` or whose per-activation request cost depends on untruncated replies). The
  dummy adversary satisfies it (`maliciousGMWWordSource_eligible_dummy`) and is simulated directly
  by `maliciousGMWWordDummySim n wIn wOut C` in `maliciousGMWWordDummyWitness_of_syncBarrier`.
* **Uncapped target (#10521):** the target profile is `maliciousGMWAuthTarget n wIn wOut Q R`
  (`Computational.Profile.all` at `gmwAuthIdealNetPort n wIn wOut`), which imposes no
  `Computational.ExecCap` bound on the ideal-world execution. Replies on
  `maliciousGMWWordRealNetPort n wIn wOut` carry `authGMWRealNetPort n` payloads whose lengths
  depend on environment queries and state, and strict PPT of the composed closed execution is not
  stated here.
* **Auxiliary input:** `Computational.Close` ranges over uniform strict-PPT samplers, not
  non-uniform advice. The pointwise bounds cover every auxiliary input.

Fixed-instance strict PPT of the two endpoints is established separately:
`maliciousGMWWordProtocol_isPPT_of_fixedFinite` and
`fsfe_circuitFunctionality_isPPT_of_fixedFinite`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordRealNetPort`: routed real-world network word port for
  `maliciousGMWWordProtocol n wIn wOut C`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordDummySim`: composed straight-line dummy-adversary
  simulator against `fsfe (MPC.circuitFunctionality n wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordSource`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordRuntimeSource`: asymptotic and
  `RuntimeBudget`-indexed real-world profiles over `maliciousGMWWordRealNetPort n wIn wOut`.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMWWordSource_eligible_dummy`: `dummyAdversary` is eligible
  for `maliciousGMWWordSource` at `maliciousGMWWordRealNetPort n wIn wOut`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordDummySim_isPPT_of_fixedFinite`,
  `Cslib.Crypto.Protocols.UC.isPPT_compSim_maliciousGMWWordSim_of_fixedFinite`: intermediate
  fixed-instance / synchronous-barrier strict-PPT simulator certificates against
  `gmwAuthIdealNetPort n wIn wOut` (`#1212` / `#5285`).
* `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWWord_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_maliciousGMWWord_compSim_le`: pointwise
  distinguishing-advantage bounds for the dummy adversary and for every adversary.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWord_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWord_concreteEmulates_of_syncBarrier`: concrete
  `RuntimeBudget`-indexed emulation of `fsfe (MPC.circuitFunctionality n wIn wOut C)` with error
  `authGMWWordErr n (gmwCap n wIn wOut C)`.
* `Cslib.Crypto.Protocols.UC.maliciousGMWWordDummyWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWordWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWWord_emulatesOn_admissible_of_syncBarrier`: asymptotic
  uniform strict-PPT witnesses and emulation of `fsfe (MPC.circuitFunctionality n wIn wOut C)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization
  and hybrid composition, adapted here to this library's word-port framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.4 treat malicious security via the GMW zero-knowledge
  compiler (this construction instead evaluates Boolean circuits via committed authenticated
  shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Routed port, dummy simulator, and computational profiles -/

/-- Routed real-world network word port of `maliciousGMWWordProtocol n wIn wOut C` (`[NeZero n]`),
pairing outer SFE party inputs and outputs (`sfePartyPort n wIn wOut`) with
`maliciousGMWWordNetPort n`. -/
noncomputable abbrev maliciousGMWWordRealNetPort (n wIn wOut : ℕ) [NeZero n] :
    WordPort (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWRealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWRealR n)) :=
  WordPort.sum (sfePartyPort n wIn wOut) (maliciousGMWWordNetPort n)

/-- Library construction (no cited definition): composed straight-line dummy-adversary simulator for
`maliciousGMWWordProtocol n wIn wOut C` against `fsfe (MPC.circuitFunctionality n wIn wOut C)`. -/
@[expose] def maliciousGMWWordDummySim (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Adversary n
      (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWRealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWRealR n))
      (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut) :=
  compSim (maliciousGMWAuthSim n wIn wOut C)
    (hybridSim (authGMWSimWord n (gmwCap n wIn wOut C)))

/-- Library construction (no cited definition): real-world computational UC profile for
`maliciousGMWWordProtocol n wIn wOut C` over control port `control`. It uses
`maliciousGMWWordRealNetPort n wIn wOut`, requires `SteadyAdversaryAdmissible` of adversaries
(#5293), and imposes no tester predicate beyond strict PPT of `Z`. -/
@[expose] noncomputable def maliciousGMWWordSource (n wIn wOut : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) Q R where
  network := maliciousGMWWordRealNetPort n wIn wOut
  adversary := SteadyAdversaryAdmissible (maliciousGMWWordRealNetPort n wIn wOut) control
  tester _ _ _ := True

/-- Concrete `RuntimeBudget`-indexed form of `maliciousGMWWordSource n wIn wOut control` with
reply-cap floor `0` (#11047). -/
@[expose] noncomputable def maliciousGMWWordRuntimeSource (n wIn wOut : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
    (maliciousGMWWordSource n wIn wOut control) (fun _ => 0)

/-- `dummyAdversary` satisfies `maliciousGMWWordSource` eligibility over
`maliciousGMWWordRealNetPort n wIn wOut`. -/
theorem maliciousGMWWordSource_eligible_dummy (n wIn wOut : ℕ) [NeZero n] :
    (maliciousGMWWordSource n wIn wOut (maliciousGMWWordRealNetPort n wIn wOut)).Eligible
      (maliciousGMWWordRealNetPort n wIn wOut) (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n (maliciousGMWWordRealNetPort n wIn wOut),
    steadyAdversaryAdmissible_dummy n (maliciousGMWWordRealNetPort n wIn wOut)⟩

/-! ### Fixed-instance simulator strict-PPT certificates -/

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` (falls short of
uniform `poly(n, wIn, wOut, |C|)` strict PPT across growing circuit families because
`(n, wIn, wOut, C)` and constant `gmwCap n wIn wOut C` are fixed outside `Adversary.IsPPT`, the
outer simulator uses `isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite` via
`IsOraclePPTOn.finite_cases`, and the inner simulator targets `authGMWHybridWord`'s
synchronous-barrier interface; not ITM UC [Canetti2020]): `maliciousGMWWordDummySim n wIn wOut C`
satisfies `Adversary.IsPPT` over `gmwAuthIdealNetPort n wIn wOut` and
`maliciousGMWWordRealNetPort n wIn wOut` at every fixed `n ≥ 1` (`[NeZero n]`) and fixed Boolean
circuit `C`. -/
theorem maliciousGMWWordDummySim_isPPT_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWWordDummySim n wIn wOut C).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) (maliciousGMWWordRealNetPort n wIn wOut) :=
  isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite n wIn wOut C
    (maliciousGMWWordRealNetPort n wIn wOut)
    (Adversary.IsPPT.hybridSim (sfePartyPort n wIn wOut)
      (WordPort.ofDecoder Decoder.unit Decoder.unit)
      (authGMWSimWord_isPPT n (cap := gmwCap n wIn wOut C) (.const (gmwCapVal n wIn wOut C))))

private theorem length_hybridSim_outer_reply_le (n wIn wOut : ℕ) [NeZero n] {σ : Type}
    (b : ℕ) (q' : GMWAuthRealQ n wIn) (s : σ)
    (y : RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWRealR n) × σ)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (gmwAuthRealNetPort n wIn wOut)) b
      ((StateT.lift (outerReply <$> queryNet q')).run s))) :
    ((maliciousGMWWordRealNetPort n wIn wOut).reply y.1).length ≤ wOut + 3 := by
  have h := ProbOracleComp.support_lowerWith_subset _ _ _ hy
  rw [StateT.run_lift_map] at h
  obtain ⟨r, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp h
  rcases r with o | ⟨⟩ | _
  · exact Nat.succ_le_succ (length_sfePartyPort_reply_le n wIn wOut o)
  · exact show 2 ≤ wOut + 3 by omega
  · exact Nat.succ_le_succ (length_sfePartyPort_reply_le n wIn wOut none)

private theorem length_hybridSim_authGMWSimWord_reply_le (n wIn wOut : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) (p : PPTParam n)
    (q : RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWRealQ n))
    (s : (authGMWSimWord n cap p.secParam p.corrupted).State)
    (y : RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWRealR n) ×
      (authGMWSimWord n cap p.secParam p.corrupted).State)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (gmwAuthRealNetPort n wIn wOut)) p.replyBound
      (((hybridSim (authGMWSimWord n cap) p.secParam p.corrupted).handle q).run s))) :
    ((maliciousGMWWordRealNetPort n wIn wOut).reply y.1).length ≤
      (((authGMWSimWordCertificate n hcap).codec p.secParam p.corrupted).enc s).length +
        (wOut + 3 + AuthGMWSimWordState.simStepFactor n p.secParam (cap p.secParam)) *
          (((maliciousGMWWordRealNetPort n wIn wOut).query q).length + 1) := by
  have hconst (L F k : ℕ) : wOut + 3 ≤ L + (wOut + 3 + F) * (k + 1) :=
    (Nat.le_add_right _ _).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _))
  rcases q with pq | u | subQ
  · exact (length_hybridSim_outer_reply_le n wIn wOut p.replyBound (.inl pq) s y hy).trans
      (hconst _ _ _)
  · exact (length_hybridSim_outer_reply_le n wIn wOut p.replyBound (.inr (.inl u)) s y hy).trans
      (hconst _ _ _)
  · change y ∈ OracleComp.support (ProbOracleComp.lowerWith _ _ (liftSubNet
      (((fun r => Sum.inr (Sum.inr r)) <$>
        (authGMWSimWord n cap p.secParam p.corrupted).handle subQ).run s))) at hy
    rw [StateT.run_map, liftSubNet, OracleComp.interpret_map, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_map] at hy
    obtain ⟨u, hu, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    have hstep := (authGMWSimWordCertificate_step_le n hcap p.secParam p.corrupted _ subQ s u
      (support_lowerWith_liftSubNet (sfePartyPort n wIn wOut)
        (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWPartyPort n) (authGMWBackPort n)
        p.replyBound _ hu)).1
    have hr : ((maliciousGMWWordRealNetPort n wIn wOut).reply (.inr (.inr u.1))).length =
        ((authGMWRealNetPort n).reply u.1).length + 2 := rfl
    have hq : ((maliciousGMWWordRealNetPort n wIn wOut).query (.inr (.inr subQ))).length =
        ((authGMWRealNetPort n).query subQ).length + 2 := rfl
    rw [hr, hq]
    nlinarith only [hstep]

/-- Intermediate fixed-instance / synchronous-barrier step of `#1212` / `#5285` / `#5293` (falls
short of uniform `poly(n, wIn, wOut, |C|)` strict PPT across growing circuit families because
`(n, wIn, wOut, C)` and constant `gmwCap n wIn wOut C` are fixed outside `Adversary.IsPPT`, the
outer simulator uses `isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite` via
`IsOraclePPTOn.finite_cases`, and the inner simulator targets `authGMWHybridWord`'s
synchronous-barrier interface under the `SteadyAdversaryAdmissible` gate; not ITM UC
[Canetti2020]): every `SteadyAdversaryAdmissible` adversary `A` over
`maliciousGMWWordRealNetPort n wIn wOut` compiles via `maliciousGMWAuthSim` and
`hybridSim (authGMWSimWord n (gmwCap n wIn wOut C))` to a strict-PPT simulator against
`gmwAuthIdealNetPort n wIn wOut` at every fixed `n ≥ 1` (`[NeZero n]`) and fixed Boolean circuit
`C`. -/
theorem isPPT_compSim_maliciousGMWWordSim_of_fixedFinite (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) Q R}
    (hA : SteadyAdversaryAdmissible (maliciousGMWWordRealNetPort n wIn wOut) control A) :
    (compSim (maliciousGMWAuthSim n wIn wOut C)
      (compSim (hybridSim (authGMWSimWord n (gmwCap n wIn wOut C))) A)).IsPPT
      (gmwAuthIdealNetPort n wIn wOut) control := by
  refine isPPT_compSim_maliciousGMWAuthSim_of_fixedFinite n wIn wOut C control ?_
  obtain ⟨⟨a, hsteady⟩, budget, hbudget, hsends⟩ := hA
  have hcap : ComputableInPolyTime (gmwCap n wIn wOut C) encUnary encNat := .const _
  have hK := ComputableInPolyTime.unary_add' (.const (wOut + 3))
    (AuthGMWSimWordState.computable_simStepFactor n hcap)
  exact a.isPPT_comp_of_steady_of_reply_le
    ((authGMWSimWordCertificate n hcap).hybridSim (sfePartyPort n wIn wOut)
      (WordPort.ofDecoder Decoder.unit Decoder.unit) (authGMWPartyPort n)
      (authGMWCompNetPort n) (authGMWBackPort n))
    hsteady budget hbudget (fun p req s => hsends p req.2 s) _ hK
    (length_hybridSim_authGMWSimWord_reply_le n wIn wOut hcap)

/-! ### Pointwise statistical bounds -/

private theorem exec_fsfe_compSim_maliciousGMWAuthSim_eq (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (B : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))
      (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n)) Q R)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    exec (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (compSim (maliciousGMWAuthSim n wIn wOut C) B) Cset Z κ z =
      exec (maliciousGMWAuthProtocol n wIn wOut C) B Cset Z κ z := by
  rw [exec_compSim, ← exec_maliciousGMWAuth_eq, ← exec_eq_exec_dummy]

/-- Intermediate `#1212` step, for the synchronous-barrier protocol described in the module
docstring: the dummy adversary's distinguishing advantage between
`maliciousGMWWordProtocol n wIn wOut C` and `fsfe (MPC.circuitFunctionality n wIn wOut C)` with
simulator `maliciousGMWWordDummySim n wIn wOut C` is at most
`gmwCapVal n wIn wOut C * (Cset.card * (n - Cset.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`, for every `n`,
`wIn`, `wOut`, `C`, `Cset`, `Z`, `κ`, and `z`. -/
theorem advantage_maliciousGMWWord_dummy_le (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWRealQ n))
      (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWRealR n)))
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocol n wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
        (dummyAdversary n _ _) (maliciousGMWWordDummySim n wIn wOut C) Cset Z κ z ≤
      (gmwCapVal n wIn wOut C : ℝ≥0) *
        ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  dsimp only [advantage]
  rw [maliciousGMWWordProtocol, exec_compose_dummy, maliciousGMWWordDummySim,
    exec_fsfe_compSim_maliciousGMWAuthSim_eq, maliciousGMWAuthProtocol,
    eval_exec_compose_hybridSim, ← eval_exec_fAuthGMWWord_eq]
  exact advantage_authGMWWord_dummy_le n (gmwCap n wIn wOut C) Cset
    (absorbHybrid Cset (maliciousGMWAuthHybrid n wIn wOut C) Z) κ z

/-- Intermediate `#1212` step, for the synchronous-barrier protocol described in the module
docstring: the bound of `advantage_maliciousGMWWord_dummy_le` holds for every (possibly unbounded)
adversary `A` with the composed simulator `compSim (maliciousGMWAuthSim n wIn wOut C)
(compSim (hybridSim (authGMWSimWord n (gmwCap n wIn wOut C))) A)`. -/
theorem advantage_maliciousGMWWord_compSim_le (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type}
    (A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) Q R)
    (Cset : Finset (Fin n))
    (Z : Environment n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (maliciousGMWWordProtocol n wIn wOut C)
        (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
        (compSim (maliciousGMWAuthSim n wIn wOut C)
          (compSim (hybridSim (authGMWSimWord n (gmwCap n wIn wOut C))) A))
        Cset Z κ z ≤
      (gmwCapVal n wIn wOut C : ℝ≥0) *
        ((Cset.card * (n - Cset.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  dsimp only [advantage]
  rw [exec_eq_exec_dummy (maliciousGMWWordProtocol n wIn wOut C) A,
    exec_fsfe_compSim_maliciousGMWAuthSim_eq, exec_compSim,
    ← exec_fsfe_compSim_maliciousGMWAuthSim_eq]
  exact advantage_maliciousGMWWord_dummy_le n wIn wOut C Cset (absorbAdversary Cset A Z) κ z

/-! ### Concrete `RuntimeBudget`-indexed emulation steps -/

/-- Synchronous-barrier step of `#1212` (hybrid-model, fixed-circuit #5285,
`SteadyAdversaryAdmissible` #5293, and uncapped-target #10521 restrictions as in the module
docstring; not ITM UC [Canetti2020]): `RuntimeBudget`-indexed `Computational.ConcreteWitness`
pairing any `maliciousGMWWordSource`-eligible adversary `A` with the composed simulator against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`, with identity budget map and statistical error
`authGMWWordErr n (gmwCap n wIn wOut C) κ`. -/
theorem maliciousGMWWord_concreteWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) Q R}
    (hA : (maliciousGMWWordSource n wIn wOut control).Eligible control A) :
    Computational.ConcreteWitness
      (maliciousGMWWordRuntimeSource n wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthTarget n wIn wOut Q R) (fun _ => 0))
      (maliciousGMWWordProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWAuthSim n wIn wOut C)
        (compSim (hybridSim (authGMWSimWord n (gmwCap n wIn wOut C))) A))
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) where
  eligible := ⟨isPPT_compSim_maliciousGMWWordSim_of_fixedFinite n wIn wOut C hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ Cset Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_maliciousGMWWord_compSim_le n wIn wOut C A Cset Z κ z).trans
      (corruptErr_le_authGMWWordErr (gmwCap n wIn wOut C) Cset κ)

/-- Synchronous-barrier step of `#1212` (hybrid-model, fixed-circuit #5285,
`SteadyAdversaryAdmissible` #5293, and uncapped-target #10521 restrictions as in the module
docstring; not ITM UC [Canetti2020]): `RuntimeBudget`-indexed concrete emulation of
`fsfe (MPC.circuitFunctionality n wIn wOut C)` by `maliciousGMWWordProtocol n wIn wOut C` over any
control port, with identity budget map and statistical error
`authGMWWordErr n (gmwCap n wIn wOut C) κ`. -/
theorem maliciousGMWWord_concreteEmulates_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (maliciousGMWWordRuntimeSource n wIn wOut control)
      (Computational.ConcreteProfile.ofRuntime (sfePartyPort n wIn wOut) control
        (maliciousGMWAuthTarget n wIn wOut Q R) (fun _ => 0))
      (maliciousGMWWordProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (fun _ b => b) (fun κ _ => authGMWWordErr n (gmwCap n wIn wOut C) κ) :=
  fun _ hA => ⟨_, maliciousGMWWord_concreteWitness_of_syncBarrier n wIn wOut C control hA⟩

/-! ### Asymptotic uniform strict-PPT witnesses and emulation step -/

/-- Synchronous-barrier step of `#1212` (hybrid-model, fixed-circuit #5285, and uncapped-target
#10521 restrictions as in the module docstring; not ITM UC [Canetti2020]): uniform strict-PPT
`Computational.Witness` pairing `dummyAdversary` directly with
`maliciousGMWWordDummySim n wIn wOut C` against `fsfe (MPC.circuitFunctionality n wIn wOut C)`, for
every strict-PPT environment, strict-PPT sampler, and static corruption set. No
`SteadyAdversaryAdmissible` premise is required. -/
theorem maliciousGMWWordDummyWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Computational.Witness (sfePartyPort n wIn wOut) (maliciousGMWWordRealNetPort n wIn wOut)
      (maliciousGMWWordSource n wIn wOut (maliciousGMWWordRealNetPort n wIn wOut))
      (maliciousGMWAuthTarget n wIn wOut
        (RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ AuthGMWRealQ n))
        (RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ AuthGMWRealR n)))
      (maliciousGMWWordProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
      (dummyAdversary n _ _) (maliciousGMWWordDummySim n wIn wOut C) where
  eligible := ⟨maliciousGMWWordDummySim_isPPT_of_fixedFinite n wIn wOut C, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close Cset Z _ draw _ :=
    negligible_of_le (negligible_authGMWWordErr n (.const (gmwCapVal n wIn wOut C))) fun κ =>
      Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
        (advantage_maliciousGMWWord_dummy_le n wIn wOut C Cset Z κ z).trans
          (corruptErr_le_authGMWWordErr (gmwCap n wIn wOut C) Cset κ)

/-- Synchronous-barrier step of `#1212` (hybrid-model, fixed-circuit #5285,
`SteadyAdversaryAdmissible` #5293, and uncapped-target #10521 restrictions as in the module
docstring; not ITM UC [Canetti2020]): uniform strict-PPT `Computational.Witness` pairing any
`maliciousGMWWordSource`-eligible adversary `A` with the composed simulator against
`fsfe (MPC.circuitFunctionality n wIn wOut C)` over any control port. -/
theorem maliciousGMWWordWitness_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (SFEInput (BitString wIn)) (SFEOutput (BitString wOut))
      (Unit ⊕ AuthGMWRealQ n) (Unit ⊕ AuthGMWRealR n) Q R}
    (hA : (maliciousGMWWordSource n wIn wOut control).Eligible control A) :
    Computational.Witness (sfePartyPort n wIn wOut) control
      (maliciousGMWWordSource n wIn wOut control) (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol A
      (compSim (maliciousGMWAuthSim n wIn wOut C)
        (compSim (hybridSim (authGMWSimWord n (gmwCap n wIn wOut C))) A)) :=
  (maliciousGMWWord_concreteWitness_of_syncBarrier n wIn wOut C control hA).toWitness_runtime
    (.const 0) fun _ _ => negligible_authGMWWordErr n (.const (gmwCapVal n wIn wOut C))

/-- Synchronous-barrier step of `#1212` (hybrid-model, fixed-circuit #5285,
`SteadyAdversaryAdmissible` #5293, and uncapped-target #10521 restrictions as in the module
docstring; neither unrestricted `Computational.Realizes` nor ITM UC [Canetti2020]): uniform
strict-PPT emulation of `fsfe (MPC.circuitFunctionality n wIn wOut C)` by
`maliciousGMWWordProtocol n wIn wOut C` across all static corruption sets, for every fixed `n ≥ 1`,
`wIn`, `wOut`, and Boolean circuit `C`. -/
theorem maliciousGMWWord_emulatesOn_admissible_of_syncBarrier (n wIn wOut : ℕ) [NeZero n]
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (sfePartyPort n wIn wOut) control
      (maliciousGMWWordSource n wIn wOut control) (maliciousGMWAuthTarget n wIn wOut Q R)
      (maliciousGMWWordProtocol n wIn wOut C)
      (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol :=
  fun _ hA => ⟨_, maliciousGMWWordWitness_of_syncBarrier n wIn wOut C control hA⟩

end Cslib.Crypto.Protocols.UC

end
