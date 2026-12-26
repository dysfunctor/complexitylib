/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSim
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWRealStepEval
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimFinalizeSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimMulSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimOpenSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimSacOpenSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimSacPrepSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimSubSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimSyncSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWireFinishSteps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWireStartSteps
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness

/-!
# Intermediate Synchronous-Barrier UC Realization Steps for Multi-Party Authenticated GMW

Intermediate `#1212` synchronous-barrier step module (`authGMWProtocol n cap` is an intermediate
synchronous-barrier, `C`-branching, and shared-transcript `#1212` stand-in that falls short of a
distributed, party-local, `C`-independent UC realization because `authGMWHybrid` retains monolithic
`finalizeWire` and `C.Nonempty`-gated `abort` barriers, `i ∈ C` branching in
`authGMWPartyCanFinalize`, implicit `mpGMWPairLinIn` relay in `authGMWCheckPeerWire`, and shared
write-once `AuthGMWHybridState.pub` transcript; `#1212` remains open). This module assembles the
all-corrupt simulation identity `eval_exec_authGMW_allCorrupt` (`AuthGMWRealStepEval.lean`) and
the nonempty-honest single-step simulation discharges for `authGMWProtocol n cap` and its
straight-line dummy-adversary simulator `authGMWSim n cap` (call budget
`authGMWSimBudget n = n + 2`) into intermediate synchronous-barrier concrete and asymptotic
call-bounded statistical UC realization steps targeting `fAuthGMW n cap` for arbitrary fixed party
count `n : ℕ` and arbitrary static corruption set `C : Finset (Fin n)`.

## Security guarantees, hybrid-model idealizations, and scope

* **Concrete error bound (`advantage_authGMW_dummy_le`):** for every `n : ℕ`, `cap : ℕ → ℕ`,
  static corruption set `C : Finset (Fin n)`, and environment `Z`, bounds the dummy-adversary
  distinguishing advantage by `cap κ * (C.card * (n - C.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`,
  independent of adversary and environment call budgets. This bound is identically `0` when
  `C = ∅`, when `C = Finset.univ` (proved by exact `PMF.pure` kernel intertwining via
  `eval_exec_authGMW_allCorrupt`), and for `n = 0, 1`. When `Finset.univ \ C` is nonempty,
  `Machine.closeTo_eval_run_of_kernel` tracks the adaptive Markov potential
  `AuthGMWSim.totalBudget` over all `κ + 4` cross-functionality sync kinds per
  `(corrupt, honest, wire)` triple and the `(κ + 1)`-round sacrificing check per wire, accommodating
  adaptive round-by-round scheduling of `sacOpenCoin` and `syncChallenge`.
* **Call-bounded statistical UC layer:** `RealizesWithin` and `Realizes` (`Emulation.lean`) bound
  oracle-call and coin counts (`PolyBounded`) while leaving local computation, state size, and
  message lengths unbounded, in a fixed-`n`, static-corruption, pull-only port model. Strict-PPT
  `Computational.EmulatesOn` over word ports is not proved here, and no equivalence with
  interactive Turing machine UC ([Canetti2020]) is claimed. This is an intermediate step in this
  library's independent call-bounded UC formulation (no claim of novelty or source-identical
  coverage).
* **Hybrid functionalities (`authGMWSubFamily`):** `authGMWProtocol n cap` runs in the
  `(fMultiHCom n (authGMWMultiCap n cap), fHComMul (authGMWPairCap cap))`-hybrid model (session `0`
  plus `pairCount n` pairwise embedded `fHComMul` instances). Composing those subroutines down to
  1-out-of-2 bit OT (`fot Bool`) and compiling circuit evaluation remain separate steps under
  `#1212`.
* **Embedded synchronous/shared-state idealizations (`AuthGMWProtocol.lean`, `#1212`):** matching
  `authGMWHybrid`, the protocol retains four intermediate abstractions not yet decomposed into
  explicit broadcast/agreement subroutines:
  1. Monolithic synchronous `finalizeWire` and `C.Nonempty`-gated `abort` barriers updating honest
     parties' `ready` or `aborted` flags atomically (at `C = ∅`, `.abort` is a no-op).
  2. Direct `i ∈ C` branching and cross-party local-state/subroutine inspection in
     `authGMWPartyCanFinalize` during `finalizeWire` (whereas `sendOpen` gates on the
     `C`-independent public latch `authGMWAllOpenStarted`).
  3. Implicit relay of the input owner's `mpGMWPairLinIn` check (`authGMWCheckPeerWire`) gating
     every honest party's `ready w` transition on `.input owner`.
  4. Shared write-once public control/sync transcript `AuthGMWHybridState.pub` (`syncChallenge`,
     `syncResponse`, `openReady`) rather than an explicit authenticated broadcast (`fbc`)
     subroutine.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_authGMW_dummy_le`: concrete dummy-adversary distinguishing
  advantage bound `≤ cap κ * (C.card * (n - C.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`.
* `Cslib.Crypto.Protocols.UC.realizesWithin_authGMW_of_syncBarrier`: intermediate synchronous-
  barrier step proving concrete call-bounded statistical UC realization of `fAuthGMW n cap` with
  black-box simulator overhead `compSimPoly (Polynomial.C (authGMWSimBudget n))` and error
  `cap κ * (n * (n - 1) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`.
* `Cslib.Crypto.Protocols.UC.realizes_authGMW_of_syncBarrier`: intermediate synchronous-barrier
  step proving asymptotic call-bounded statistical UC realization
  `Realizes (authGMWProtocol n cap) (fAuthGMW n cap)` for every fixed `n : ℕ` and
  `PolynomiallyBounded cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Sections 4 and 6.3: UC realization,
  dummy adversary, and hybrid composition adapted to this library's call-bounded port model.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party GMW protocol context.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: UC
  commitment interface context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open AuthGMWSim Cslib.Probability
open scoped NNReal ENNReal

/-! ### Nonempty honest-set simulation and synchronous-barrier UC steps -/

private theorem closeTo_exec_authGMW_someHonest {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ)
    {C : Finset (Fin n)} (hH : (Finset.univ \ C).Nonempty)
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput (AuthGMWRealQ n) (AuthGMWRealR n))
    (z : List Bool) :
    CloseTo (exec (authGMWProtocol n cap) (dummyAdversary n _ _) C Z κ z).eval
      (exec (fAuthGMW n cap).toProtocol (authGMWSim n cap) C Z κ z).eval
      ((cap κ : ℝ≥0∞) * ((C.card * (n - C.card) * (κ + 5) : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹) ^ (κ + 1)) := by
  rw [exec_dummyAdversary]
  refine Machine.closeTo_eval_run_of_kernel (RealM cap κ C) (IdealM cap κ C)
    (fun st : IdealState n => Inv κ (cap κ) C hH st.1 st.2)
    (authGMWKernel cap κ C (pivot C hH))
    (totalBudget κ (cap κ) C (pivot C hH)) _ (Z κ z) ?_ (fun st hst => ?_)
    (fun q ⟨s, sF⟩ k₁ k₂ hI hIH => ?_)
  · refine (eval_real_init cap κ C).trans ?_
    symm
    refine (congrArg (fun d : PMF (IdealState n) =>
      d.bind (authGMWKernel cap κ C (pivot C hH))) (eval_ideal_init cap κ C)).trans ?_
    rw [PMF.pure_bind]
    dsimp only [authGMWKernel, mkReal]
    simp_rw [mkRealSnap_init]
    exact PMF.bind_const _ (PMF.pure _)
  · have hst' : st = (initState n κ (cap κ) C,
        ({ cap := cap κ, canAbort := decide C.Nonempty } : AuthGMWState n)) :=
      (PMF.mem_support_pure_iff _ _).mp (eval_ideal_init cap κ C ▸ hst)
    subst hst'
    exact ⟨Inv.init κ (cap κ) C hH, totalBudget_init_le κ (cap κ) C hH _⟩
  · have hstep : StepOK cap κ C hH q s sF := by
      rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (oq | ⟨j, subQ⟩))
      · exact step_party hI i x
      · exact step_routedParty hI i x
      · cases oq with
        | initZero i => exact step_initZero hI i
        | startWire i w op => exact step_startWire hI i w op
        | finishInputShare i w => exact step_finishInputShare hI i w
        | finishAndShare i w => exact step_finishAndShare hI i w
        | sacStart i w t => exact step_sacStart hI i w t
        | sacFinishProd i w t => exact step_sacFinishProd hI i w t
        | sacCommitCoin i w t => exact step_sacCommitCoin hI i w t
        | sacOpenCoin i w t => exact step_sacOpenCoin hI i w t
        | sacOpenD i w t => exact step_sacOpenD hI i w t
        | sacOpenV i w t => exact step_sacOpenV hI i w t
        | sacVerify i w t => exact step_sacVerify hI i w t
        | syncCommitMask sk => exact step_syncCommitMask hI sk
        | syncChallenge sk cC => exact step_syncChallenge hI sk cC
        | syncRespond sk zC => exact step_syncRespond hI sk zC
        | syncVerify sk => exact step_syncVerify hI sk
        | finalizeWire w op => exact step_finalizeWire hI w op
        | startOpen i w r => exact step_startOpen hI i w r
        | sendOpen sd w r => exact step_sendOpen hI sd w r
        | finalizeOpen w r => exact step_finalizeOpen hI w r
        | abort => exact step_abort hI
      · exact Fin.cases (fun sq => step_sub_mh hI sq) (fun e sq => step_sub_pair hI e sq) j subQ
    exact hstep _ k₁ k₂ hIH

/-- Intermediate `#1212` step (inheriting `authGMWHybrid`'s synchronous `finalizeWire` and
`C.Nonempty`-gated `abort` barriers, `i ∈ C` branching in `authGMWPartyCanFinalize`, implicit
`mpGMWPairLinIn` relay in `authGMWCheckPeerWire`, and shared `AuthGMWHybridState.pub` sync/open
transcript over `(fMultiHCom n (authGMWMultiCap n cap), fHComMul (authGMWPairCap cap))`;
call-bounded only, with no strict-PPT `Computational.EmulatesOn` or ITM UC claim): concrete
dummy-adversary distinguishing advantage bound
`≤ cap κ * (C.card * (n - C.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)` for `authGMWProtocol n cap`
against `fAuthGMW n cap` with straight-line simulator `authGMWSim n cap`, for every `n : ℕ`,
`cap : ℕ → ℕ`, static corruption set `C : Finset (Fin n)`, and environment `Z` (vanishing when
`C = ∅`, `C = Finset.univ`, or `n ≤ 1`). -/
theorem advantage_authGMW_dummy_le (n : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput (AuthGMWRealQ n) (AuthGMWRealR n))
    (κ : ℕ) (z : List Bool) :
    advantage (authGMWProtocol n cap) (fAuthGMW n cap).toProtocol
      (dummyAdversary n _ _) (authGMWSim n cap) C Z κ z ≤
      (cap κ : ℝ≥0) * ((C.card * (n - C.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  by_cases hH : (Finset.univ \ C).Nonempty
  · have hcoe :
        (((cap κ : ℝ≥0) * ((C.card * (n - C.card) * (κ + 5) : ℕ) : ℝ≥0) *
          (2 : ℝ≥0)⁻¹ ^ (κ + 1) : ℝ≥0) : ℝ≥0∞) =
        (cap κ : ℝ≥0∞) * ((C.card * (n - C.card) * (κ + 5) : ℕ) : ℝ≥0∞) *
          ((2 : ℝ≥0∞)⁻¹) ^ (κ + 1) := by
      simp only [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow,
        ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
    have hclose := closeTo_exec_authGMW_someHonest cap κ hH Z z
    rw [← hcoe] at hclose
    exact Game.closeTo_iff_advantage_le.mp hclose
  · have hall : ∀ i : Fin n, i ∈ C := fun i =>
      by_contra fun hi => hH ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩⟩
    dsimp only [advantage]
    rw [eval_exec_authGMW_allCorrupt cap κ hall Z z, Game.advantage_self]
    exact zero_le

/-- Intermediate synchronous-barrier step of `#1212` (`authGMWProtocol n cap` is an intermediate
synchronous-barrier, `C`-branching, and shared-transcript `#1212` stand-in that falls short of a
distributed, party-local, `C`-independent UC realization: it inherits `authGMWHybrid`'s
synchronous `finalizeWire` and `C.Nonempty`-gated `abort` barriers, `i ∈ C` branching in
`authGMWPartyCanFinalize`, implicit `mpGMWPairLinIn` relay in `authGMWCheckPeerWire`, and shared
`AuthGMWHybridState.pub` sync/open transcript over
`(fMultiHCom n (authGMWMultiCap n cap), fHComMul (authGMWPairCap cap))`; `#1212` remains open and
no strict-PPT `Computational.EmulatesOn` or ITM UC claim is made): concrete unconditional
call-bounded statistical UC realization step for `fAuthGMW n cap` via `authGMWProtocol n cap`
with straight-line black-box simulator call overhead
`compSimPoly (Polynomial.C (authGMWSimBudget n))` and environment-independent statistical error
`cap κ * (n * (n - 1) * (κ + 5)) * 2⁻¹ ^ (κ + 1)` for every fixed `n : ℕ` and `cap : ℕ → ℕ`. -/
theorem realizesWithin_authGMW_of_syncBarrier (n : ℕ) (cap : ℕ → ℕ) :
    RealizesWithin (authGMWProtocol n cap) (fAuthGMW n cap)
      (compSimPoly (Polynomial.C (authGMWSimBudget n)))
      (fun _ _ κ =>
        (cap κ : ℝ≥0) * ((n * (n - 1) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  refine EmulatesDummyWithin.emulatesWithin
    (ε := fun _ κ =>
      (cap κ : ℝ≥0) * ((n * (n - 1) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1))
    ⟨authGMWSim n cap, authGMWSim_polyBounded n cap, fun C Z _ _ κ z => ?_⟩
  refine (advantage_authGMW_dummy_le n cap C Z κ z).trans ?_
  have hle : C.card * (n - C.card) ≤ n * (n - 1) := by
    have hk : C.card ≤ n := by simpa using Finset.card_le_univ C
    by_cases h0 : C.card = 0
    · simp [h0]
    · exact Nat.mul_le_mul hk (by omega)
  have hmul : C.card * (n - C.card) * (κ + 5) ≤ n * (n - 1) * (κ + 5) :=
    Nat.mul_le_mul_right (κ + 5) hle
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmul) zero_le) zero_le

/-- Intermediate synchronous-barrier step of `#1212` (`authGMWProtocol n cap` is an intermediate
synchronous-barrier, `C`-branching, and shared-transcript `#1212` stand-in that falls short of a
distributed, party-local, `C`-independent UC realization: it inherits `authGMWHybrid`'s
synchronous `finalizeWire` and `C.Nonempty`-gated `abort` barriers, `i ∈ C` branching in
`authGMWPartyCanFinalize`, implicit `mpGMWPairLinIn` relay in `authGMWCheckPeerWire`, and shared
`AuthGMWHybridState.pub` sync/open transcript over
`(fMultiHCom n (authGMWMultiCap n cap), fHComMul (authGMWPairCap cap))`; `#1212` remains open and
no strict-PPT `Computational.EmulatesOn` or ITM UC claim is made): unconditional asymptotic
call-bounded statistical UC realization step for `fAuthGMW n cap` via `authGMWProtocol n cap` for
every fixed `n : ℕ` and polynomially bounded capacity `cap : ℕ → ℕ`, with zero computational
assumptions and arbitrary static corruption sets `C : Finset (Fin n)`. -/
theorem realizes_authGMW_of_syncBarrier (n : ℕ) {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap) :
    Realizes (authGMWProtocol n cap) (fAuthGMW n cap) := by
  refine (realizesWithin_authGMW_of_syncBarrier n cap).emulates fun _ _ => ?_
  have hpb : PolynomiallyBounded (fun κ : ℕ => cap κ * (n * (n - 1) * (κ + 5))) :=
    hcap.mul (by fun_prop)
  simpa only [Nat.cast_mul, pow_succ, inv_pow, ← mul_assoc] using
    Crypto.Negligible.mul_const hpb.negligible_mul_inv_two_pow (2 : ℝ≥0)⁻¹

/-! ### Checked non-vacuity witnesses -/

/-- Non-vacuity of the concrete error bound at `n = 3`, `cap κ = κ + 4`: strictly below `1` at
`κ = 10` (`14 * 90 / 2^11 = 1260 / 2048 < 1`) and below `1 / 10` at `κ = 14`
(`18 * 114 / 2^15 = 2052 / 32768 < 1 / 10`), plus `C = {1}` (`14 * 30 / 2^11 < 1 / 4`). -/
private example :
    (((10 + 4 : ℕ) : ℝ≥0) * ((3 * (3 - 1) * (10 + 5) : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (10 + 1) < 1) ∧
    (((14 + 4 : ℕ) : ℝ≥0) * ((3 * (3 - 1) * (14 + 5) : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (14 + 1) < (10 : ℝ≥0)⁻¹) ∧
    (((10 + 4 : ℕ) : ℝ≥0) *
        ((({1} : Finset (Fin 3)).card * (3 - ({1} : Finset (Fin 3)).card) * (10 + 5) : ℕ) : ℝ≥0) *
        (2 : ℝ≥0)⁻¹ ^ (10 + 1) < (4 : ℝ≥0)⁻¹) := by
  norm_num

end Cslib.Crypto.Protocols.UC

end
