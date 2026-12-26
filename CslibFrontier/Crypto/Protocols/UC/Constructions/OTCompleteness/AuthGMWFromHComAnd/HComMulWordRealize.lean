/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord.Core
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulWordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulBothHonest
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulRealize
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimWord

/-!
# Computational Strict-PPT UC Emulation Steps for `hComMulWordProtocol`

Intermediate step toward #1212 (falls short of unrestricted `Computational.Realizes`; see the model
boundary below). Transfers the statistical dummy-adversary simulation results for the
function-state protocol `hComMulProtocol` and simulator `hComMulSim` (`advantage_hComMul_dummy_le`
in `HComMulRealize.lean`, `eval_exec_hComMul_bothHonest` in `HComMulBothHonest.lean`, and
`eval_exec_hComMul_bothCorrupt` in `HComMulSimProps.lean`) to the word-state protocol
`hComMulWordProtocol`, simulator `hComMulSimWord`, and ideal functionality `fHComMulWord` with zero
extra error via `eval_exec_hComMulWordProtocol_eq` (in the protocol word-state `Hybrid.lean`) and
`eval_exec_fHComMulWord_hComMulSimWord_eq` (`HComMulSimWord.lean`). Combining these bounds with the
uniform strict-PPT simulator certificates `hComMulSimWord_isPPT` and `isPPT_compSim_hComMulSimWord`
(`HComMulSimWord.lean`) yields concrete `Computational.RuntimeBudget`-indexed
(`Computational.ConcreteWitness`, `Computational.ConcreteEmulates`) and asymptotic
(`Computational.Witness`, `Computational.EmulatesOn`) uniform strict-PPT UC emulation steps
targeting `fHComMulWord` (and its abstract counterpart `fHComMul`) across all four static
corruption sets `∅`, `{0}`, `{1}`, and `{0, 1}` (#1212, #5293, #8377, #11047).

## Model boundary

Every result is an intermediate step toward #1212 (not a registered textbook endpoint and not
unrestricted `Computational.Realizes`) in this library's fixed two-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model
(`CslibFrontier/Crypto/Protocols/UC/Computational.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`, and
`CslibFrontier/Crypto/Protocols/UC/RuntimeConcrete.lean`), with zero computational hardness
assumptions. No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

* **Hybrid functionalities:** `hComMulWordProtocol` runs over the two-session heterogeneous ideal
  subroutine family `hComMulWordIdealSubs`: `fHComAndWord` at extended capacity `mulExtCap` on
  session `0`, and `fMulOTWord` at string width `mulOTLen` on session `1` (the word-state
  counterpart of dynamic multi-session `fotFixedLen` indexed by `MulOTSID`).
* **Party isolation, outer channel, and selective abort:** `hComMulHybridWord` keeps
  `MulP0WordState` and `MulP1WordState` isolated: every party activation and `MulNetQ` command
  branches only on the owning party's membership in `C`, reads and updates only that party's state,
  and queries only that party's subroutine ports. Challenge delivery in `MulNetQ.respondChal1` and
  `MulNetQ.respondChal2` accepts adversary-supplied bit lists (unauthenticated on the outer network
  port), while commitments and linear openings go through `fHComAndWord` and string OT goes through
  `fMulOTWord`. Under this library's pull-model network-drop convention, `MulNetQ.abortParty`
  (matching `HComMulBackdoor.abortMul` in `fHComMul` and `fHComMulWord`) may abort an undelivered
  requested session selectively per party, including at `C = ∅`; if `HComMulBackdoor.commitMulOut`
  runs before a later abort, the write-once output slot stays occupied.
* **Adversaries (#5293):** `hComMulSource` uses `HComMulSimWord.hcomMulRealNetPort`, restricts
  general adversaries to `SteadyAdversaryAdmissible` (excluding stateful adversaries whose additive
  encoded-state growth depends on `PPTParam.replyBound` or whose per-activation request cost is not
  bounded by a uniform polynomial-time unary function of the parameter and request word), and
  imposes no extra tester condition on strict-PPT environments. Lifting `SteadyAdversaryAdmissible`
  to `Computational.Profile.all` and `Computational.Realizes` is unresolved scope of #5293. Against
  `dummyAdversary`, `hComMulSource_eligible_dummy` establishes eligibility, and
  `hComMulWordDummyWitness` pairs `dummyAdversary` directly with `hComMulSimWord` without a
  `SteadyAdversaryAdmissible` premise.
* **Uncapped target (#10521) and port encoding:** `hComMulTarget` is `Computational.Profile.all` at
  `hcomMulIdealNetPort`, without a `Computational.ExecCap` bound (unresolved scope of #10521).
  Replies carrying `HComMulOutput.openedLin` or `HComAndOutput.openedLin` echo environment-supplied
  identifier lists, so neither network port has a global `Machine.IsReplyBounded` bound in
  `PPTParam` alone. `hComMulSource` and `hComMulRuntimeSource` are `noncomputable` solely because
  `HComMulSimWord.hcomMulRealNetPort` uses `WordPort.hetMultiNet` to tag the fixed two-element
  `Fin 2` subroutine session index (via `encFinite` and `Decoder.finite` on `Fin 2` only); all slot,
  session, and repetition indices use binary `encNat` and all bit strings use `encBits` with no
  truncation.
* **Statistical error, auxiliary input, and capacity hypotheses:**
  `eval_exec_hComMulWord_bothHonest` and `eval_exec_hComMulWord_bothCorrupt` give exact zero-error
  `PMF` equality when both parties are honest or both are corrupted. Across all four static
  corruption sets, `advantage_hComMulWord_dummy_le` and `advantage_hComMulWord_compSim_le` bound
  distinguishing advantage by `cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` (when only party `1` is corrupt,
  `closeTo_exec_hComMul_corrupt1` yields the tighter factor `κ + 1`). All four pointwise statements
  hold for every `cap : ℕ → ℕ`, every (possibly unbounded) adversary and environment, and every
  auxiliary input `z : List Bool`. The concrete theorems (`hComMulWord_concreteWitness`,
  `hComMulWord_concreteEmulates`) use `Computational.RuntimeBudget` (bounding the environment and
  auxiliary-input sampler only, with reply-cap floor `0` and identity budget map) and require only
  `ComputableInPolyTime cap encUnary encNat`; superpolynomial binary capacities such as `2 ^ κ` are
  admitted, though at `cap κ = 2 ^ κ` the bound `(κ + 2) / 2 ≥ 1` is trivial. The asymptotic
  theorems (`hComMulWordDummyWitness`, `hComMulWordWitness`,
  `hComMulWord_emulatesOn_fHComMulWord_admissible`, `hComMulWord_emulatesOn_admissible`)
  additionally require `PolynomiallyBounded cap` so the error is negligible, and quantify over
  uniform strict-PPT auxiliary-input samplers via `Computational.Close` rather than non-uniform
  advice.
* **Separate endpoint efficiency, completeness, and unresolved #1212 scope:** Under
  `ComputableInPolyTime cap encUnary encNat`, both word-state endpoints and the composed ideal
  execution machine are separately certified uniform strict PPT: `hComMulWordProtocol_isPPT` (with
  `hComMulHybridWord_isPPT` and `hComMulWordIdealSubs_isPPT` in `HComMulProtocolWord.lean`),
  `fHComMulWord_isPPT` (`HComMulWordState.lean`), and `isPPTFamily_execMachine_hComMulSimWord`
  (`HComMulSimWord.lean`). The abstract `hComMulProtocol` and `fHComMul` store `ℕ`-indexed total
  functions and carry no `WordCodec`; `hComMulWord_emulatesOn_admissible` transfers emulation to
  `fHComMul` via `eval_exec_fHComMulWord_eq` for callers stated against `fHComMul`, while
  `hcomMulIdealNetPort` matches the routed subroutine port embedded in `agmwCompNetPort`
  (`CslibFrontier/Crypto/Protocols/UC/Constructions/OTCompleteness/AuthGMWFromHComMul/Ports.lean`).
  Honest-run completeness (`eval_exec_hComMulHonestEnv` in `HComMulCompleteness.lean`, at `C = ∅`
  and `4 ≤ cap κ`) transfers directly to `hComMulWordProtocol` via
  `eval_exec_hComMulWordProtocol_eq`. Realizing `fHComAndWord` and `fMulOTWord` down to bit OT in
  the strict-PPT layer and composing `hComMulWordProtocol` into the two-party and multi-party
  authenticated-GMW and circuit-evaluation layers are unresolved scope of #1212.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComMulSource`, `Cslib.Crypto.Protocols.UC.hComMulTarget`: real- and
  ideal-world `Computational.Profile`s over `HComMulSimWord.hcomMulRealNetPort` and
  `hcomMulIdealNetPort`.
* `Cslib.Crypto.Protocols.UC.hComMulRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.hComMulRuntimeTarget`: `Computational.RuntimeBudget`-indexed concrete
  profiles lifting `hComMulSource` and `hComMulTarget` over an arbitrary control port with reply-cap
  floor `0`.

## Main results

* `Cslib.Crypto.Protocols.UC.hComMulSource_eligible_dummy`: `dummyAdversary` is eligible under
  `hComMulSource` at `HComMulSimWord.hcomMulRealNetPort`.
* `Cslib.Crypto.Protocols.UC.eval_exec_hComMulWord_bothHonest`,
  `Cslib.Crypto.Protocols.UC.eval_exec_hComMulWord_bothCorrupt`: exact zero-error `PMF` execution
  equality against `dummyAdversary` and `hComMulSimWord` when both parties are honest or both are
  corrupted.
* `Cslib.Crypto.Protocols.UC.advantage_hComMulWord_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_hComMulWord_compSim_le`: pointwise distinguishing advantage
  at most `cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` for `dummyAdversary` and for an arbitrary adversary.
* `Cslib.Crypto.Protocols.UC.hComMulWord_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.hComMulWord_concreteEmulates`: `Computational.RuntimeBudget`-indexed
  concrete emulation of `fHComMulWord` with the identity budget map and error
  `cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`.
* `Cslib.Crypto.Protocols.UC.hComMulWordDummyWitness`,
  `Cslib.Crypto.Protocols.UC.hComMulWordWitness`: asymptotic `Computational.Witness`es for
  `dummyAdversary` (directly via `hComMulSimWord`) and for every `hComMulSource`-eligible adversary
  (via `compSim`).
* `Cslib.Crypto.Protocols.UC.hComMulWord_emulatesOn_fHComMulWord_admissible`,
  `Cslib.Crypto.Protocols.UC.hComMulWord_emulatesOn_admissible`: asymptotic
  `Computational.EmulatesOn` of `fHComMulWord` and of the abstract functionality `fHComMul`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.7
  (p. 1056): ideal 1-out-of-2 oblivious transfer interface.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model, adapted here to this library's static-corruption pull-based word-port framework.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2:
  ideal commitment interface extended by `fHComMul`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM HComMulSimWord
open scoped NNReal

/-! ### Source, target, and runtime-indexed concrete profiles -/

/-- Library construction (no cited definition): real-world computational UC profile for
`hComMulWordProtocol cap` over control port `control` (#1212, #5293, #8377). Uses
`HComMulSimWord.hcomMulRealNetPort`, requires `SteadyAdversaryAdmissible` of adversaries, and
places no condition on environments beyond strict PPT. -/
@[expose] noncomputable def hComMulSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R where
  network := hcomMulRealNetPort
  adversary A := SteadyAdversaryAdmissible hcomMulRealNetPort control A
  tester _ _ _ := True

/-- Library construction (no cited definition): ideal-world computational UC profile for
`(fHComMulWord cap).toProtocol` and `(fHComMul cap).toProtocol` at `hcomMulIdealNetPort`, with no
condition beyond strict PPT and no `Computational.ExecCap` bound (#1212, #10521). -/
@[expose] def hComMulTarget (Q R : Type) :
    Computational.Profile 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR Q R :=
  Computational.Profile.all hcomMulIdealNetPort

/-- `hComMulSource control` indexed by `Computational.RuntimeBudget` with reply-cap floor `0`
(#11047, #1212). -/
@[expose] noncomputable def hComMulRuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR
      Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomMulPartyPort control (hComMulSource control)
    (fun _ => 0)

/-- `hComMulTarget Q R` over control port `control`, indexed by `Computational.RuntimeBudget` with
reply-cap floor `0` (#11047, #1212). -/
@[expose] def hComMulRuntimeTarget {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 HComMulInput HComMulOutput HComMulBackdoor HComMulBackR
      Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime hcomMulPartyPort control (hComMulTarget Q R)
    (fun _ => 0)

/-- `dummyAdversary` satisfies `hComMulSource` eligibility over
`HComMulSimWord.hcomMulRealNetPort`. -/
theorem hComMulSource_eligible_dummy :
    (hComMulSource hcomMulRealNetPort).Eligible hcomMulRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
        (RoutedNetR HComMulOutput HComMulCompNetR)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 hcomMulRealNetPort,
    steadyAdversaryAdmissible_dummy 2 hcomMulRealNetPort⟩

/-! ### Pointwise statistical simulation bounds -/

/-- Exact zero-error `PMF` execution equality between `hComMulWordProtocol cap` (with
`dummyAdversary`) and `(fHComMulWord cap).toProtocol` (with `hComMulSimWord cap`) when both parties
are honest (`0 ∉ C` and `1 ∉ C`), for every capacity `cap`, security parameter `κ`, environment `Z`,
and auxiliary input `z`. -/
theorem eval_exec_hComMulWord_bothHonest (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C)
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR))
    (z : List Bool) :
    (exec (hComMulWordProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHComMulWord cap).toProtocol (hComMulSimWord cap) C Z κ z).eval :=
  (eval_exec_hComMulWordProtocol_eq cap _ C Z κ z).trans <|
    (eval_exec_hComMul_bothHonest cap κ h0 h1 Z z).trans
      (eval_exec_fHComMulWord_hComMulSimWord_eq cap C Z κ z).symm

/-- Exact zero-error `PMF` execution equality between `hComMulWordProtocol cap` (with
`dummyAdversary`) and `(fHComMulWord cap).toProtocol` (with `hComMulSimWord cap`) when both parties
are corrupted (`0 ∈ C` and `1 ∈ C`), for every capacity `cap`, security parameter `κ`, environment
`Z`, and auxiliary input `z`. -/
theorem eval_exec_hComMulWord_bothCorrupt (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR))
    (z : List Bool) :
    (exec (hComMulWordProtocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHComMulWord cap).toProtocol (hComMulSimWord cap) C Z κ z).eval :=
  (eval_exec_hComMulWordProtocol_eq cap _ C Z κ z).trans <|
    (eval_exec_hComMul_bothCorrupt cap κ h0 h1 Z z).trans
      (eval_exec_fHComMulWord_hComMulSimWord_eq cap C Z κ z).symm

/-- Pointwise distinguishing advantage at most `cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` between
`hComMulWordProtocol cap` with `dummyAdversary` and `(fHComMulWord cap).toProtocol` with
`hComMulSimWord cap`, across all four static corruption sets `C : Finset (Fin 2)`, for every
capacity `cap`, environment `Z`, security parameter `κ`, and auxiliary input `z` (zero hardness or
complexity assumptions). -/
theorem advantage_hComMulWord_dummy_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComMulInput HComMulOutput
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ) (RoutedNetR HComMulOutput HComMulCompNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (hComMulWordProtocol cap) (fHComMulWord cap).toProtocol
      (dummyAdversary 2 _ _) (hComMulSimWord cap) C Z κ z ≤
      (cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [advantage, eval_exec_hComMulWordProtocol_eq, eval_exec_fHComMulWord_hComMulSimWord_eq]
  exact advantage_hComMul_dummy_le cap C Z κ z

/-- Pointwise distinguishing advantage at most `cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)` between
`hComMulWordProtocol cap` with any (possibly unbounded) adversary `A` and
`(fHComMulWord cap).toProtocol` with `compSim (hComMulSimWord cap) A`, across all four static
corruption sets `C : Finset (Fin 2)`, for every capacity `cap`, environment `Z`, security parameter
`κ`, and auxiliary input `z` (zero hardness or complexity assumptions). -/
theorem advantage_hComMulWord_compSim_le (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComMulInput HComMulOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (hComMulWordProtocol cap) (fHComMulWord cap).toProtocol A
      (compSim (hComMulSimWord cap) A) C Z κ z ≤
      (cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  rw [advantage, exec_eq_exec_dummy, exec_compSim]
  exact advantage_hComMulWord_dummy_le cap C (absorbAdversary C A Z) κ z

/-! ### Concrete `RuntimeBudget`-indexed emulation steps -/

/-- Intermediate step toward `#1212` (two-party static-corruption pull-based word-port model over
ideal `fHComAndWord (mulExtCap cap)` and `fMulOTWord mulOTLen`, not ITM UC [Canetti2020]; general
adversaries are restricted to `SteadyAdversaryAdmissible`, `#5293`, and `hComMulTarget` is uncapped
without `Computational.ExecCap`, `#10521`): `Computational.ConcreteWitness` pairing any
`hComMulSource`-eligible adversary `A` with `compSim (hComMulSimWord cap) A` for
`hComMulWordProtocol cap` targeting `(fHComMulWord cap).toProtocol`, for any `cap` computable in
polynomial time from unary `κ` to binary `encNat` (no `PolynomiallyBounded cap` required), with the
identity budget map and statistical error `cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`. -/
theorem hComMulWord_concreteWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R}
    (hA : (hComMulSource control).Eligible control A) :
    Computational.ConcreteWitness (hComMulRuntimeSource control) (hComMulRuntimeTarget control)
      (hComMulWordProtocol cap) (fHComMulWord cap).toProtocol A (compSim (hComMulSimWord cap) A)
      (fun _ b => b)
      (fun κ _ => (cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) where
  eligible := ⟨isPPT_compSim_hComMulSimWord hcap hA.2, trivial⟩
  carry _ _ _ _ _ h := h
  bound κ _ C Z draw _ := Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
    advantage_hComMulWord_compSim_le cap A C Z κ z

/-- Intermediate step toward `#1212` (two-party static-corruption pull-based word-port model over
ideal `fHComAndWord (mulExtCap cap)` and `fMulOTWord mulOTLen`, not ITM UC [Canetti2020]; general
adversaries are restricted to `SteadyAdversaryAdmissible`, `#5293`, and `hComMulTarget` is uncapped
without `Computational.ExecCap`, `#10521`): `Computational.ConcreteEmulates` of
`(fHComMulWord cap).toProtocol` by `hComMulWordProtocol cap` over any control port `control`, for
any `cap` computable in polynomial time from unary `κ` to binary `encNat` (no
`PolynomiallyBounded cap` required), with the identity budget map and statistical error
`cap κ * (κ + 2) * 2⁻¹ ^ (κ + 1)`. -/
theorem hComMulWord_concreteEmulates {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (hComMulRuntimeSource control) (hComMulRuntimeTarget control)
      (hComMulWordProtocol cap) (fHComMulWord cap).toProtocol (fun _ b => b)
      (fun κ _ => (cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  fun _ hA => ⟨compSim (hComMulSimWord cap) _, hComMulWord_concreteWitness hcap control hA⟩

/-! ### Asymptotic uniform strict-PPT witnesses and `Computational.EmulatesOn` -/

private theorem negligible_hComMul_err {cap : ℕ → ℕ} (hcapPoly : PolynomiallyBounded cap) :
    Negligible (fun κ => (cap κ : ℝ≥0) * ((κ + 2 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  have hpb : PolynomiallyBounded (fun κ : ℕ => cap κ * (κ + 2)) := hcapPoly.mul (by fun_prop)
  simpa only [Nat.cast_mul, pow_succ, inv_pow, ← mul_assoc] using
    Crypto.Negligible.mul_const hpb.negligible_mul_inv_two_pow (2 : ℝ≥0)⁻¹

/-- Intermediate step toward `#1212` (two-party static-corruption pull-based word-port model over
ideal `fHComAndWord (mulExtCap cap)` and `fMulOTWord mulOTLen`, not ITM UC [Canetti2020];
`hComMulTarget` is uncapped without `Computational.ExecCap`, `#10521`): uniform strict-PPT
`Computational.Witness` pairing `dummyAdversary` over `HComMulSimWord.hcomMulRealNetPort` directly
with `hComMulSimWord cap` targeting `(fHComMulWord cap).toProtocol`, for every strict-PPT
environment, uniform strict-PPT auxiliary-input sampler, and static corruption set
`C : Finset (Fin 2)`, whenever `cap` is computable in polynomial time from unary `κ` to binary
`encNat` and polynomially bounded. No `SteadyAdversaryAdmissible` premise is required. -/
theorem hComMulWordDummyWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness hcomMulPartyPort hcomMulRealNetPort
      (hComMulSource hcomMulRealNetPort)
      (hComMulTarget (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
        (RoutedNetR HComMulOutput HComMulCompNetR))
      (hComMulWordProtocol cap) (fHComMulWord cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
        (RoutedNetR HComMulOutput HComMulCompNetR))
      (hComMulSimWord cap) where
  eligible := ⟨hComMulSimWord_isPPT hcap, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ draw _ := negligible_of_le (negligible_hComMul_err hcapPoly) fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      advantage_hComMulWord_dummy_le cap C Z κ z

/-- Intermediate step toward `#1212` (two-party static-corruption pull-based word-port model over
ideal `fHComAndWord (mulExtCap cap)` and `fMulOTWord mulOTLen`, not ITM UC [Canetti2020]; general
adversaries are restricted to `SteadyAdversaryAdmissible`, `#5293`, and `hComMulTarget` is uncapped
without `Computational.ExecCap`, `#10521`): uniform strict-PPT `Computational.Witness` pairing any
`hComMulSource`-eligible adversary `A` with `compSim (hComMulSimWord cap) A` for
`hComMulWordProtocol cap` targeting `(fHComMulWord cap).toProtocol` over any control port `control`,
whenever `cap` is computable in polynomial time from unary `κ` to binary `encNat` and polynomially
bounded, derived from `hComMulWord_concreteWitness` via
`Computational.ConcreteWitness.toWitness_runtime`. -/
theorem hComMulWordWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComMulInput HComMulOutput HComMulCompNetQ HComMulCompNetR Q R}
    (hA : (hComMulSource control).Eligible control A) :
    Computational.Witness hcomMulPartyPort control (hComMulSource control) (hComMulTarget Q R)
      (hComMulWordProtocol cap) (fHComMulWord cap).toProtocol A (compSim (hComMulSimWord cap) A) :=
  (hComMulWord_concreteWitness hcap control hA).toWitness_runtime (.const 0) fun _ _ =>
    negligible_hComMul_err hcapPoly

/-- Intermediate step toward `#1212` (two-party static-corruption pull-based word-port model over
ideal `fHComAndWord (mulExtCap cap)` and `fMulOTWord mulOTLen`, neither unrestricted
`Computational.Realizes` nor ITM UC [Canetti2020]; general adversaries are restricted to
`SteadyAdversaryAdmissible`, `#5293`, and `hComMulTarget` is uncapped without
`Computational.ExecCap`, `#10521`): uniform strict-PPT `Computational.EmulatesOn` of
`(fHComMulWord cap).toProtocol` by `hComMulWordProtocol cap` across all four static corruption sets
`C : Finset (Fin 2)`, whenever `cap` is computable in polynomial time from unary `κ` to binary
`encNat` and polynomially bounded, with zero computational hardness assumptions. Both endpoints are
separately certified uniform strict PPT under `hcap` (`hComMulWordProtocol_isPPT` and
`fHComMulWord_isPPT`). Derived from `hComMulWord_concreteEmulates` via
`Computational.ConcreteEmulates.toEmulatesOn_runtime`. -/
theorem hComMulWord_emulatesOn_fHComMulWord_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomMulPartyPort control (hComMulSource control) (hComMulTarget Q R)
      (hComMulWordProtocol cap) (fHComMulWord cap).toProtocol :=
  (hComMulWord_concreteEmulates hcap control).toEmulatesOn_runtime (.const 0) fun _ _ =>
    negligible_hComMul_err hcapPoly

/-- Intermediate step toward `#1212` (same model boundary, `SteadyAdversaryAdmissible` `#5293`, and
uncapped-target `#10521` restrictions as `hComMulWord_emulatesOn_fHComMulWord_admissible`; neither
unrestricted `Computational.Realizes` nor ITM UC [Canetti2020]): transfers `hComMulWordWitness` from
`(fHComMulWord cap).toProtocol` to the abstract ideal functionality `(fHComMul cap).toProtocol` via
the exact execution equivalence `eval_exec_fHComMulWord_eq`. -/
theorem hComMulWord_emulatesOn_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomMulPartyPort control (hComMulSource control) (hComMulTarget Q R)
      (hComMulWordProtocol cap) (fHComMul cap).toProtocol :=
  fun A hA =>
    let w := hComMulWordWitness hcap hcapPoly control hA
    ⟨compSim (hComMulSimWord cap) A, w.eligible, w.carry, fun C Z hZ =>
      Game.Indistinguishable.trans (w.close C Z hZ)
        (Computational.Close.of_eval_eq (eval_exec_fHComMulWord_eq cap _ C Z))⟩

end Cslib.Crypto.Protocols.UC

end
