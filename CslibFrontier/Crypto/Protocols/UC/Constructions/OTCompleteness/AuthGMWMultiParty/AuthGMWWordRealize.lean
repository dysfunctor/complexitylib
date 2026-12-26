/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.Ports
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.WordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimWordState
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.HybridEquiv

/-!
# Synchronous-Barrier Strict-PPT UC Emulation Steps for `n`-Party Authenticated GMW

Intermediate `#1212` step module for `authGMWWordProtocol n cap`, the word-state `n`-party
authenticated GMW protocol. It combines
* the statistical dummy-adversary bound `advantage_authGMW_dummy_le`
  (`AuthGMWMultiParty.AuthGMWRealize`),
* the execution equivalences `eval_exec_authGMWWordProtocol_eq` and
  `eval_exec_fAuthGMWWord_authGMWSimWord_eq`, and
* the strict-PPT simulator certificates `authGMWSimWord_isPPT` and `isPPT_compSim_authGMWSimWord`
  (`AuthGMWMultiParty.AuthGMWSimWordState`)

into concrete `RuntimeBudget`-indexed (`Computational.ConcreteEmulates`) and asymptotic
(`Computational.EmulatesOn`) uniform strict-PPT emulation steps targeting `fAuthGMWWord n cap` and
its abstract counterpart `fAuthGMW n cap`, for every static corruption set `C : Finset (Fin n)`
(#1212, #5293, #8377, #11047).

## Statistical error and capacity hypotheses

Unlike the zero-error two-party protocol `authGMW2WordProtocol`, the `n`-party protocol checks
corrupt parties by sacrificing and by cross-functionality sync challenges, each of which a corrupt
party can pass by guessing. The distinguishing error is therefore nonzero in general:
* The pointwise bounds `advantage_authGMWWord_dummy_le` and `advantage_authGMWWord_compSim_le` are
  `cap κ * (C.card * (n - C.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`. They hold for every `n : ℕ`
  (including `n = 0`), every `cap : ℕ → ℕ`, every `z : List Bool`, and every (possibly unbounded)
  `A` and `Z`. They vanish when `C = ∅` or `C = Finset.univ`, hence for `n ≤ 1`.
* `authGMWWordErr n cap κ` replaces `C.card * (n - C.card)` by its `C`-independent upper bound
  `n * (n - 1)`. The concrete theorems use it as their error and need only
  `ComputableInPolyTime cap encUnary encNat`, so `cap κ = 2 ^ κ` is admitted (with a bound that is
  then larger than `1`).
* The asymptotic theorems additionally assume `PolynomiallyBounded cap`, which makes
  `authGMWWordErr n cap` negligible.

`RuntimeBudget` bounds the environment and the auxiliary-input sampler only (reply-cap floor `0`),
and the budget map is the identity, because the error does not depend on either.

## Model boundary

Every result is an intermediate step toward #1212, not unrestricted `Computational.Realizes`, in
this library's constant-party, single-session, static-corruption, pull-based, uniform strict-PPT
word-port UC model. No computational hardness assumption is used. No equivalence with interactive
Turing machine UC [Canetti2020] is claimed. The `_of_syncBarrier` suffix marks the following
restrictions, inherited from `authGMWHybridWord` (which mirrors `authGMWHybrid`):
1. `finalizeWire` and the `C.Nonempty`-gated `abort` are monolithic synchronous barriers that update
   all honest parties' `ready` or `aborted` flags in one activation (at `C = ∅`, `abort` is a
   no-op).
2. `finalizeWire` branches directly on `i ∈ C` and inspects the local state and subroutine sessions
   of several parties (as in `authGMWPartyCanFinalize`).
3. The input owner's pairwise linear-opening check is relayed implicitly to the other honest
   parties (as in `authGMWCheckPeerWire`).
4. Sync challenges, sync responses, and opening readiness live in a shared write-once public
   transcript (as in `AuthGMWHybridState.pub`), not in an explicit authenticated broadcast
   subroutine.

Further restrictions of the statements:
* **Hybrid model:** the protocol runs over ideal `authGMWSubFamilyWord n cap` sessions (one
  `fMultiHComWord` and `pairCount n` pairwise `fHComMulWord` instances). Realizing them from bit OT
  and composing with the circuit-evaluation layer are separate steps under #1212.
* **Adversaries (#5293):** `authGMWWordSource` restricts general adversaries to
  `SteadyAdversaryAdmissible`. The dummy adversary satisfies it (`authGMWWordSource_eligible_dummy`)
  and is simulated directly by `authGMWSimWord n cap` in `authGMWWordDummyWitness_of_syncBarrier`.
* **Uncapped target (#10521):** `authGMWWordTarget` is `Computational.Profile.all` and imposes no
  `Computational.ExecCap` bound on the ideal-world execution.
* **Party count:** `n` is a constant, not a function of `κ`. The profiles and strict-PPT theorems
  need `[NeZero n]` because the party port is empty at `n = 0`.
* **Auxiliary input:** `Computational.Close` ranges over uniform strict-PPT samplers, not
  non-uniform advice. The pointwise bounds above cover every auxiliary input.

Strict PPT of the two word-state endpoints is a separate statement under the same `cap` hypothesis:
`authGMWWordProtocol_isPPT` (`AuthGMWMultiParty.AuthGMWWordState`) and `fAuthGMWWord_isPPT`
(`Functionality.AuthGMW.WordState`). The abstract `fAuthGMW n cap` stores total functions on `ℕ` and
carries no word codec, so for that target only emulation is stated.

## Main definitions

* `Cslib.Crypto.Protocols.UC.authGMWWordErr`: the `C`-independent statistical error
  `cap κ * (n * (n - 1) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`.
* `Cslib.Crypto.Protocols.UC.authGMWWordSource`, `Cslib.Crypto.Protocols.UC.authGMWWordTarget`:
  real- and ideal-world `Computational.Profile`s over `authGMWRealNetPort n` and
  `authGMWIdealNetPort n`.
* `Cslib.Crypto.Protocols.UC.authGMWWordRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.authGMWWordRuntimeTarget`: their `RuntimeBudget`-indexed concrete
  counterparts.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_authGMWWord_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_authGMWWord_compSim_le`: pointwise distinguishing-advantage
  bounds for the dummy adversary and for every adversary.
* `Cslib.Crypto.Protocols.UC.authGMWWord_concreteWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWord_concreteEmulates_of_syncBarrier`: concrete emulation of
  `fAuthGMWWord n cap` with error `authGMWWordErr n cap`.
* `Cslib.Crypto.Protocols.UC.authGMWWordDummyWitness_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWordWitness_of_syncBarrier`: asymptotic witnesses for the dummy
  adversary and for every eligible adversary.
* `Cslib.Crypto.Protocols.UC.authGMWWord_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier`,
  `Cslib.Crypto.Protocols.UC.authGMWWord_emulatesOn_admissible_of_syncBarrier`: asymptotic emulation
  of `fAuthGMWWord n cap` and of `fAuthGMW n cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's word-port framework.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party GMW protocol context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Error function and computational profiles -/

/-- `C`-independent statistical error `cap κ * (n * (n - 1) * (κ + 5)) * 2⁻¹ ^ (κ + 1)` of the
`n`-party authenticated GMW emulation steps, matching `realizesWithin_authGMW_of_syncBarrier`. It is
`0` for `n ≤ 1`. -/
@[expose] noncomputable def authGMWWordErr (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) : ℝ≥0 :=
  (cap κ : ℝ≥0) * ((n * (n - 1) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)

/-- Library construction (no cited definition): real-world computational UC profile for
`authGMWWordProtocol n cap` over control port `control`. It uses `authGMWRealNetPort n`, requires
`SteadyAdversaryAdmissible` of adversaries (#5293), and imposes no tester predicate beyond strict
PPT of `Z`. -/
@[expose] noncomputable def authGMWWordSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n) Q R where
  network := authGMWRealNetPort n
  adversary A := SteadyAdversaryAdmissible (authGMWRealNetPort n) control A
  tester _ _ _ := True

/-- Library construction (no cited definition): ideal-world computational UC profile for
`fAuthGMWWord n cap` and `fAuthGMW n cap` at `authGMWIdealNetPort n`, with no predicates beyond
strict PPT and no execution cap (#10521). -/
@[expose] def authGMWWordTarget (n : ℕ) [NeZero n] (Q R : Type) :
    Computational.Profile n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n) Q R :=
  Computational.Profile.all (authGMWIdealNetPort n)

/-- Concrete `RuntimeBudget`-indexed form of `authGMWWordSource n control` with reply-cap floor `0`
(#11047). -/
@[expose] noncomputable def authGMWWordRuntimeSource (n : ℕ) [NeZero n] {Q R : Type}
    (control : WordPort Q R) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (authGMWPartyPort n) control
    (authGMWWordSource n control) (fun _ => 0)

/-- Concrete `RuntimeBudget`-indexed form of `authGMWWordTarget n Q R` over control port `control`
with reply-cap floor `0` (#11047). -/
@[expose] def authGMWWordRuntimeTarget (n : ℕ) [NeZero n] {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWBackQ n) (AuthGMWBackR n) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime (authGMWPartyPort n) control
    (authGMWWordTarget n Q R) (fun _ => 0)

/-- `dummyAdversary` satisfies `authGMWWordSource` eligibility over `authGMWRealNetPort n`. -/
theorem authGMWWordSource_eligible_dummy (n : ℕ) [NeZero n] :
    (authGMWWordSource n (authGMWRealNetPort n)).Eligible (authGMWRealNetPort n)
      (dummyAdversary n (AuthGMWRealQ n) (AuthGMWRealR n)) :=
  ⟨Adversary.isPPT_dummyAdversary n (authGMWRealNetPort n),
    steadyAdversaryAdmissible_dummy n (authGMWRealNetPort n)⟩

/-! ### Pointwise statistical bounds -/

/-- Intermediate `#1212` step, for the synchronous-barrier protocol described in the module
docstring: the dummy adversary's distinguishing advantage between `authGMWWordProtocol n cap` and
`fAuthGMWWord n cap` with simulator `authGMWSimWord n cap` is at most
`cap κ * (C.card * (n - C.card) * (κ + 5)) * 2⁻¹ ^ (κ + 1)`, for every `n`, `cap`, `C`, `Z`, `κ`,
and `z`. -/
theorem advantage_authGMWWord_dummy_le (n : ℕ) (cap : ℕ → ℕ) (C : Finset (Fin n))
    (Z : Environment n (AuthGMWInput n) AuthGMWOutput (AuthGMWRealQ n) (AuthGMWRealR n))
    (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocol n cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWRealQ n) (AuthGMWRealR n)) (authGMWSimWord n cap) C Z κ z ≤
      (cap κ : ℝ≥0) * ((C.card * (n - C.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  dsimp only [advantage]
  rw [eval_exec_authGMWWordProtocol_eq, eval_exec_fAuthGMWWord_authGMWSimWord_eq]
  exact advantage_authGMW_dummy_le n cap C Z κ z

/-- Intermediate `#1212` step, for the synchronous-barrier protocol described in the module
docstring: the bound of `advantage_authGMWWord_dummy_le` holds for every (possibly unbounded)
adversary `A` with simulator `compSim (authGMWSimWord n cap) A`. -/
theorem advantage_authGMWWord_compSim_le (n : ℕ) (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n) Q R)
    (C : Finset (Fin n)) (Z : Environment n (AuthGMWInput n) AuthGMWOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (authGMWWordProtocol n cap) (fAuthGMWWord n cap).toProtocol A
      (compSim (authGMWSimWord n cap) A) C Z κ z ≤
      (cap κ : ℝ≥0) * ((C.card * (n - C.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  dsimp only [advantage]
  rw [exec_eq_exec_dummy (authGMWWordProtocol n cap) A, exec_compSim]
  exact advantage_authGMWWord_dummy_le n cap C (absorbAdversary C A Z) κ z

/-- The corruption-set-dependent pointwise error of `authGMWWordProtocol n cap` is at most
`authGMWWordErr n cap κ`. -/
theorem corruptErr_le_authGMWWordErr {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n)) (κ : ℕ) :
    (cap κ : ℝ≥0) * ((C.card * (n - C.card) * (κ + 5) : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) ≤
      authGMWWordErr n cap κ := by
  have hpairs : C.card * (n - C.card) ≤ n * (n - 1) := by
    rcases C.card.eq_zero_or_pos with h | h
    · rw [h, Nat.zero_mul]
      exact Nat.zero_le _
    · exact Nat.mul_le_mul (card_finset_fin_le C) (Nat.sub_le_sub_left h n)
  unfold authGMWWordErr
  gcongr

/-- `authGMWWordErr n cap` is negligible whenever `cap` is polynomially bounded. -/
theorem negligible_authGMWWordErr (n : ℕ) {cap : ℕ → ℕ} (hpoly : PolynomiallyBounded cap) :
    Negligible (authGMWWordErr n cap) := by
  have hnum : PolynomiallyBounded fun κ => cap κ * (n * (n - 1) * (κ + 5)) :=
    hpoly.mul (by fun_prop)
  refine negligible_of_le hnum.negligible_mul_inv_two_pow fun κ => ?_
  rw [authGMWWordErr, ← Nat.cast_mul, inv_pow]
  gcongr
  · exact one_le_two
  · exact Nat.le_succ κ

/-! ### Concrete `RuntimeBudget`-indexed emulation steps -/

/-- Synchronous-barrier step of `#1212` (hybrid-model, `SteadyAdversaryAdmissible` #5293, and
uncapped-target #10521 restrictions as in the module docstring; not ITM UC [Canetti2020]):
`RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing any `authGMWWordSource`-eligible
adversary `A` with `compSim (authGMWSimWord n cap) A`, with identity budget map and statistical
error `authGMWWordErr n cap κ`. `PolynomiallyBounded cap` is not required. -/
theorem authGMWWord_concreteWitness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n) Q R}
    (hA : (authGMWWordSource n control).Eligible control A) :
    Computational.ConcreteWitness
      (authGMWWordRuntimeSource n control) (authGMWWordRuntimeTarget n control)
      (authGMWWordProtocol n cap) (fAuthGMWWord n cap).toProtocol A
      (compSim (authGMWSimWord n cap) A) (fun _ b => b) (fun κ _ => authGMWWordErr n cap κ) where
  eligible := ⟨isPPT_compSim_authGMWSimWord n hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    (advantage_authGMWWord_compSim_le n cap A C Z κ z).trans (corruptErr_le_authGMWWordErr cap C κ)

/-- Synchronous-barrier step of `#1212` (hybrid-model, `SteadyAdversaryAdmissible` #5293, and
uncapped-target #10521 restrictions as in the module docstring; not ITM UC [Canetti2020]):
`RuntimeBudget`-indexed concrete emulation of `fAuthGMWWord n cap` by `authGMWWordProtocol n cap`
over any control port, with identity budget map and statistical error `authGMWWordErr n cap κ`.
`PolynomiallyBounded cap` is not required. -/
theorem authGMWWord_concreteEmulates_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (authGMWWordRuntimeSource n control) (authGMWWordRuntimeTarget n control)
      (authGMWWordProtocol n cap) (fAuthGMWWord n cap).toProtocol (fun _ b => b)
      (fun κ _ => authGMWWordErr n cap κ) :=
  fun _ hA => ⟨_, authGMWWord_concreteWitness_of_syncBarrier n hcap control hA⟩

/-! ### Asymptotic uniform strict-PPT witnesses and emulation steps -/

/-- Synchronous-barrier step of `#1212` (hybrid-model and uncapped-target #10521 restrictions as in
the module docstring; not ITM UC [Canetti2020]): uniform strict-PPT `Computational.Witness` pairing
`dummyAdversary` directly with `authGMWSimWord n cap`, for every strict-PPT environment, strict-PPT
sampler, and static corruption set. No `SteadyAdversaryAdmissible` premise is required. -/
theorem authGMWWordDummyWitness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hpoly : PolynomiallyBounded cap) :
    Computational.Witness (authGMWPartyPort n) (authGMWRealNetPort n)
      (authGMWWordSource n (authGMWRealNetPort n))
      (authGMWWordTarget n (AuthGMWRealQ n) (AuthGMWRealR n))
      (authGMWWordProtocol n cap) (fAuthGMWWord n cap).toProtocol
      (dummyAdversary n (AuthGMWRealQ n) (AuthGMWRealR n)) (authGMWSimWord n cap) where
  eligible := ⟨authGMWSimWord_isPPT n hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ draw _ := negligible_of_le (negligible_authGMWWordErr n hpoly) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      (advantage_authGMWWord_dummy_le n cap C Z κ z).trans (corruptErr_le_authGMWWordErr cap C κ)

/-- Synchronous-barrier step of `#1212` (hybrid-model, `SteadyAdversaryAdmissible` #5293, and
uncapped-target #10521 restrictions as in the module docstring; not ITM UC [Canetti2020]): uniform
strict-PPT `Computational.Witness` pairing any `authGMWWordSource`-eligible adversary `A` with
`compSim (authGMWSimWord n cap) A` over any control port. -/
theorem authGMWWordWitness_of_syncBarrier (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hpoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary n (AuthGMWInput n) AuthGMWOutput
      (AuthGMWCompNetQ n) (AuthGMWCompNetR n) Q R}
    (hA : (authGMWWordSource n control).Eligible control A) :
    Computational.Witness (authGMWPartyPort n) control
      (authGMWWordSource n control) (authGMWWordTarget n Q R)
      (authGMWWordProtocol n cap) (fAuthGMWWord n cap).toProtocol
      A (compSim (authGMWSimWord n cap) A) :=
  (authGMWWord_concreteWitness_of_syncBarrier n hcap control hA).toWitness_runtime (.const 0)
    fun _ _ => negligible_authGMWWordErr n hpoly

/-- Synchronous-barrier step of `#1212` (hybrid-model, `SteadyAdversaryAdmissible` #5293, and
uncapped-target #10521 restrictions as in the module docstring; neither unrestricted
`Computational.Realizes` nor ITM UC [Canetti2020]): uniform strict-PPT emulation of
`fAuthGMWWord n cap` by `authGMWWordProtocol n cap` across all static corruption sets, for every
constant `n ≥ 1` and every polynomially bounded, polynomial-time computable `cap`. -/
theorem authGMWWord_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWWordSource n control) (authGMWWordTarget n Q R)
      (authGMWWordProtocol n cap) (fAuthGMWWord n cap).toProtocol :=
  fun _ hA => ⟨_, authGMWWordWitness_of_syncBarrier n hcap hpoly control hA⟩

/-- Synchronous-barrier step of `#1212` with the same restrictions as
`authGMWWord_emulatesOn_fAuthGMWWord_admissible_of_syncBarrier`: transfer to the abstract ideal
functionality `fAuthGMW n cap` along the exact execution equivalence `eval_exec_fAuthGMWWord_eq`. -/
theorem authGMWWord_emulatesOn_admissible_of_syncBarrier (n : ℕ) [NeZero n]
    {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat)
    (hpoly : PolynomiallyBounded cap) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn (authGMWPartyPort n) control
      (authGMWWordSource n control) (authGMWWordTarget n Q R)
      (authGMWWordProtocol n cap) (fAuthGMW n cap).toProtocol :=
  fun _ hA =>
    let w := authGMWWordWitness_of_syncBarrier n hcap hpoly control hA
    ⟨_, w.eligible, w.carry, fun C Z hZ => (w.close C Z hZ).trans
      (Computational.Close.of_eval_eq fun κ z => eval_exec_fAuthGMWWord_eq n cap _ C Z κ z)⟩

end Cslib.Crypto.Protocols.UC

end
