/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.ProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Ports
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.WordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.Equiv
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimWord.PPT

/-!
# Computational Strict-PPT UC Emulation Steps for `hComProtocol0Word`

Intermediate step toward #1212. It falls short of unrestricted `Computational.Realizes`, and it does
not certify strict PPT of the composed protocol `hComProtocol0Word cap`; see the model boundary
below.

The statistical bound `advantage_hCom0_dummy_le` of `HCom.Realize` concerns the function-state
protocol `hComProtocol0 cap` and simulator `hComSim0 cap`, whose states are uncountable. This module
transfers it to the word-state protocol `hComProtocol0Word cap`, simulator `hComSim0Word cap`, and
functionality `fHComWord 0 cap`, and combines it with the strict-PPT certificates of
`HCom.SimWord.PPT`. The result is concrete (`Computational.ConcreteEmulates`) and asymptotic
(`Computational.EmulatesOn`) emulation in the dynamic-SID `fotFixedLen (hComOTLen cap)` hybrid
model, for all four static corruption sets `∅`, `{0}`, `{1}`, `{0, 1}`.

## Model boundary

Every result holds in this library's two-party, static-corruption, pull-based word-port UC model
(`Computational.lean`, `PPT.lean`, `RuntimeConcrete.lean`), with no computational hardness
assumption. No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

* **Adversaries.** `hComSource control` restricts general adversaries to
  `SteadyAdversaryAdmissible`. Lifting this restriction is unresolved scope of #5293. Strict-PPT
  environments are not restricted further. `hComWordDummyWitness` pairs `dummyAdversary` with
  `hComSim0Word cap` directly.
* **Uncapped target.** `hComTarget` is `Computational.Profile.all hComIdealNetPort`, without an
  `ExecCap` bound (unresolved scope of #10521).
* **Protocol endpoint.** `hComHybrid0Word_isPPT` certifies the hybrid protocol alone, and
  `fHComWord_isPPT` certifies the ideal functionality. Strict PPT of the composition
  `hComProtocol0Word cap` is not certified: its `fotFixedLen` sessions are stored as a function on
  all session identifiers (unresolved scope of #1212).
* **Hybrid functionality.** String OT is the ideal `fotFixedLen (hComOTLen cap)`. Realizing it from
  bit OT and composing the result with this module is a separate step, as is uniformity of the
  circuit families evaluated on top of the commitments (#1212).
* **Outer channel.** As in `hComHybrid0`, messages between honest parties on the outer network port
  are authenticated: the adversary schedules and reads them but cannot alter them.
* **Capacity.** The statistical bounds hold for every `cap : ℕ → ℕ` and for unbounded adversaries
  and environments. The other theorems assume `ComputableInPolyTime cap encUnary encUnary`. The
  output is unary because the committer and the simulator handle strings of `cap κ + κ` bits. The
  error `(κ + 1) * 2⁻¹ ^ κ` does not depend on `cap`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComSource`, `Cslib.Crypto.Protocols.UC.hComTarget`: real- and
  ideal-world `Computational.Profile`s.
* `Cslib.Crypto.Protocols.UC.hComRuntimeSource`, `Cslib.Crypto.Protocols.UC.hComRuntimeTarget`: the
  same profiles indexed by `Computational.RuntimeBudget`.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_hComProtocol0Word_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_hComProtocol0Word_compSim_le`: pointwise distinguishing
  advantage at most `(κ + 1) * 2⁻¹ ^ κ` for `dummyAdversary` and for an arbitrary adversary.
* `Cslib.Crypto.Protocols.UC.hComWord_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.hComWord_concreteEmulates`: concrete emulation of `fHComWord 0 cap`
  with the identity budget map and the same error.
* `Cslib.Crypto.Protocols.UC.hComWordDummyWitness`, `Cslib.Crypto.Protocols.UC.hComWordWitness`:
  asymptotic witnesses for `dummyAdversary` and for every `hComSource`-eligible adversary.
* `Cslib.Crypto.Protocols.UC.hComWord_emulatesOn_fHComWord_admissible`,
  `Cslib.Crypto.Protocols.UC.hComWord_emulatesOn_admissible`: asymptotic emulation of
  `fHComWord 0 cap` and of the abstract functionality `fHCom 0 cap`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's static-corruption pull-based word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  UC commitment interface, extended by the linear openings of `fHCom`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Source, target, and runtime-indexed concrete profiles -/

/-- Library construction (no cited definition): real-world computational UC profile for
`hComProtocol0Word cap` over control port `control` (#1212). It uses `hComRealNetPort`, requires
`SteadyAdversaryAdmissible` of adversaries (#5293), and places no condition on environments beyond
strict PPT. -/
@[expose] noncomputable def hComSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R where
  network := hComRealNetPort
  adversary A := SteadyAdversaryAdmissible hComRealNetPort control A
  tester _ _ _ := True

/-- Library construction (no cited definition): ideal-world computational UC profile for
`(fHComWord 0 cap).toProtocol` and `(fHCom 0 cap).toProtocol` at `hComIdealNetPort`, with no
condition beyond strict PPT and no `ExecCap` bound (#1212, #10521). -/
@[expose] def hComTarget (Q R : Type) :
    Computational.Profile 2 HComInput HComOutput HComBackdoor (Option HComOutput) Q R :=
  Computational.Profile.all hComIdealNetPort

/-- `hComSource control` indexed by `Computational.RuntimeBudget` (#11047, #1212). -/
@[expose] noncomputable def hComRuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomPartyPort control (hComSource control) (fun _ => 0)

/-- `hComTarget Q R` over control port `control`, indexed by `Computational.RuntimeBudget`
(#11047, #1212). -/
@[expose] def hComRuntimeTarget {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComInput HComOutput HComBackdoor (Option HComOutput) Q R
      Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomPartyPort control (hComTarget Q R) (fun _ => 0)

/-- `dummyAdversary` satisfies `hComSource` eligibility over `hComRealNetPort`. -/
theorem hComSource_eligible_dummy :
    (hComSource hComRealNetPort).Eligible hComRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 HComInput HComCompNetQ)
        (RoutedNetR HComOutput HComCompNetR)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 hComRealNetPort,
    steadyAdversaryAdmissible_dummy 2 hComRealNetPort⟩

/-! ### Concrete statistical and `RuntimeBudget`-indexed bounds -/

/-- Pointwise distinguishing advantage at most `(κ + 1) * 2⁻¹ ^ κ` between `hComProtocol0Word cap`
with `dummyAdversary` and `(fHComWord 0 cap).toProtocol` with the straight-line simulator
`hComSim0Word cap`, for every capacity `cap`, static corruption set, environment, security
parameter, and auxiliary input. -/
theorem advantage_hComProtocol0Word_dummy_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol
      (dummyAdversary 2 _ _) (hComSim0Word cap) C Z κ z ≤
      ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [advantage, eval_exec_hComProtocol0Word_eq, eval_exec_fHComWord_hComSim0Word_eq]
  exact advantage_hCom0_dummy_le cap C Z κ z

/-- Pointwise distinguishing advantage at most `(κ + 1) * 2⁻¹ ^ κ` between `hComProtocol0Word cap`
with any adversary `A` and `(fHComWord 0 cap).toProtocol` with `compSim (hComSim0Word cap) A`, for
every capacity `cap`, static corruption set, environment, security parameter, and auxiliary input.
-/
theorem advantage_hComProtocol0Word_compSim_le (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComInput HComOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol A
      (compSim (hComSim0Word cap) A) C Z κ z ≤ ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  rw [advantage, exec_eq_exec_dummy, exec_compSim]
  exact advantage_hComProtocol0Word_dummy_le cap C (absorbAdversary C A Z) κ z

/-- Intermediate step toward `#1212` (general adversaries are restricted to
`SteadyAdversaryAdmissible`, `#5293`, and `hComTarget` is uncapped, `#10521`):
`Computational.ConcreteWitness` pairing any `hComSource`-eligible adversary `A` with
`compSim (hComSim0Word cap) A`, for any `cap` computable in polynomial time from unary to unary,
with the identity budget map and error `(κ + 1) * 2⁻¹ ^ κ`. -/
theorem hComWord_concreteWitness {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R}
    (hA : (hComSource control).Eligible control A) :
    Computational.ConcreteWitness (hComRuntimeSource control) (hComRuntimeTarget control)
      (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol A (compSim (hComSim0Word cap) A)
      (fun _ b => b) (fun κ _ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) where
  eligible := ⟨isPPT_compSim_hComSim0Word hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    advantage_hComProtocol0Word_compSim_le cap A C Z κ z

/-- Intermediate step toward `#1212` (general adversaries are restricted to
`SteadyAdversaryAdmissible`, `#5293`, and `hComTarget` is uncapped, `#10521`):
`Computational.ConcreteEmulates` of `(fHComWord 0 cap).toProtocol` by `hComProtocol0Word cap` over
any control port, for any `cap` computable in polynomial time from unary to unary, with the identity
budget map and error `(κ + 1) * 2⁻¹ ^ κ`. -/
theorem hComWord_concreteEmulates {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (hComRuntimeSource control) (hComRuntimeTarget control)
      (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol
      (fun _ b => b) (fun κ _ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  fun _ hA => ⟨compSim (hComSim0Word cap) _, hComWord_concreteWitness hcap control hA⟩

/-! ### Asymptotic uniform strict-PPT witnesses and `Computational.EmulatesOn` -/

private theorem negligible_succ_mul_inv_two_pow :
    Negligible (fun κ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) := by
  simpa only [inv_pow] using
    (by fun_prop : PolynomiallyBounded (fun κ : ℕ => κ + 1)).negligible_mul_inv_two_pow

/-- Intermediate step toward `#1212` (`hComTarget` is uncapped, `#10521`; pull-based word-port model
over ideal `fotFixedLen (hComOTLen cap)`, not ITM UC [Canetti2020]): `Computational.Witness` pairing
`dummyAdversary` over `hComRealNetPort` directly with the simulator `hComSim0Word cap`, for any
`cap` computable in polynomial time from unary to unary. -/
theorem hComWordDummyWitness {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary) :
    Computational.Witness hcomPartyPort hComRealNetPort (hComSource hComRealNetPort)
      (hComTarget (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
      (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 HComInput HComCompNetQ)
        (RoutedNetR HComOutput HComCompNetR))
      (hComSim0Word cap) where
  eligible := ⟨hComSim0Word_isPPT hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ draw _ := negligible_of_le negligible_succ_mul_inv_two_pow fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      advantage_hComProtocol0Word_dummy_le cap C Z κ z

/-- Intermediate step toward `#1212` (general adversaries are restricted to
`SteadyAdversaryAdmissible`, `#5293`, and `hComTarget` is uncapped, `#10521`; pull-based word-port
model over ideal `fotFixedLen (hComOTLen cap)`, not ITM UC [Canetti2020]): `Computational.Witness`
pairing any `hComSource`-eligible adversary `A` with `compSim (hComSim0Word cap) A` over any control
port, for any `cap` computable in polynomial time from unary to unary. -/
theorem hComWordWitness {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComInput HComOutput HComCompNetQ HComCompNetR Q R}
    (hA : (hComSource control).Eligible control A) :
    Computational.Witness hcomPartyPort control (hComSource control) (hComTarget Q R)
      (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol A (compSim (hComSim0Word cap) A) :=
  (hComWord_concreteWitness hcap control hA).toWitness_runtime (.const 0) fun _ _ =>
    negligible_succ_mul_inv_two_pow

/-- Intermediate step toward `#1212` (general adversaries are restricted to
`SteadyAdversaryAdmissible`, `#5293`; `hComTarget` is uncapped, `#10521`; strict PPT of the composed
protocol `hComProtocol0Word cap` is not certified; pull-based word-port model over ideal
`fotFixedLen (hComOTLen cap)`, not ITM UC [Canetti2020]): `Computational.EmulatesOn` of
`(fHComWord 0 cap).toProtocol` by `hComProtocol0Word cap` for all static corruption sets, for any
`cap` computable in polynomial time from unary to unary, with no computational hardness
assumption. -/
theorem hComWord_emulatesOn_fHComWord_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomPartyPort control (hComSource control) (hComTarget Q R)
      (hComProtocol0Word cap) (fHComWord 0 cap).toProtocol :=
  fun _ hA => ⟨compSim (hComSim0Word cap) _, hComWordWitness hcap control hA⟩

/-- Intermediate step toward `#1212` (same restrictions as
`hComWord_emulatesOn_fHComWord_admissible`, `#5293`, `#10521`): `Computational.EmulatesOn` of the
abstract functionality `(fHCom 0 cap).toProtocol` by `hComProtocol0Word cap`, by the execution
equivalence `eval_exec_fHComWord_eq`. -/
theorem hComWord_emulatesOn_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encUnary) {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomPartyPort control (hComSource control) (hComTarget Q R)
      (hComProtocol0Word cap) (fHCom 0 cap).toProtocol :=
  fun A hA =>
    let w := hComWordWitness hcap control hA
    ⟨compSim (hComSim0Word cap) A, w.eligible, w.carry, fun C Z hZ =>
      Game.Indistinguishable.trans (w.close C Z hZ)
        (Computational.Close.of_eval_eq (eval_exec_fHComWord_eq 0 cap _ C Z))⟩

end Cslib.Crypto.Protocols.UC

end
