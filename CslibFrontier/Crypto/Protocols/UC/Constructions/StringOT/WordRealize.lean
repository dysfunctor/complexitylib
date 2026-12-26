/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.PPT
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.Realize
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.SimWord.Equiv
import CslibFrontier.Crypto.Protocols.UC.Constructions.StringOT.WordState
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Computational UC Realization Steps for `stringOTProtocol`

Intermediate `#1212` step module (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fauth` realization: `stringOTHybrid` models sender `0`'s authenticated `0 → 1`
ciphertext channel inline on `StringOTNetQ` via `readCipher` / `deliverCipher` rather than
factoring over `fauth`, `stringOTSource` restricts general adversaries to
`SteadyAdversaryAdmissible`, and `stringOTTarget` is uncapped without `ExecCap`; unresolved scope
is tracked under `#1212`, `#5293`, and `#10521`).

Composes the unconditional dynamic-SID bit-OT-to-string-OT simulation theorems
`eval_exec_stringOT_dummy_eq_of_not_corruptReceiver` and `advantage_stringOT_dummy_le`
(`Constructions.StringOT.Realize`), the exact word-state simulator equivalence
`eval_exec_stringOTSimWord_eq` (`Constructions.StringOT.SimWord.Equiv`), and the uniform
strict-PPT simulator certificates `stringOTSimWord_isPPT` and `isPPT_compSim_stringOTSimWord`
(`Constructions.StringOT.SimWord.PPT`) to prove concrete `RuntimeBudget`-indexed
(`Computational.ConcreteWitness`, `Computational.ConcreteEmulates`) and asymptotic
(`Computational.Witness`, `Computational.EmulatesOn`) uniform strict-PPT UC emulation of
`fotFixedLen len` by `stringOTProtocol len := composeDyn (stringOTHybrid len) (fot Bool).toProtocol`
across all four static corruption sets `C ∈ {∅, {0}, {1}, {0, 1}}`, under
`ComputableInPolyTime len encUnary encUnary` with zero computational hardness assumptions (#1212,
#5293, #8377, #11047).

## Model boundary

Every result lives in this library's two-party, single-session, static-corruption, pull-based,
uniform strict-PPT word-port UC model (`Computational.lean`, `PPT.lean`, `RuntimeConcrete.lean`)
with zero computational hardness assumptions and ideal dynamic-SID `fot Bool` sessions as the
hybrid subroutine. No equivalence to interactive Turing machine UC [Canetti2020] is claimed:

* **Inline authenticated `0 → 1` channel (`StringOT.Protocol`):** sender `0`'s wire ciphertext is
  modeled inline on `StringOTNetQ` with separated `readCipher` (leak) and `deliverCipher` (deliver)
  activations rather than factored over `fauth`, so `UC.compose` with an `fauth`
  realization does not apply directly.
* **Source and target profiles:** `stringOTSource control` uses `stringOTRoutedNetPort`, requires
  `SteadyAdversaryAdmissible` on general adversaries `A` (excluding stateful adversaries whose
  additive growth depends on `PPTParam.replyBound` or whose per-activation request cost depends on
  untruncated replies; lifting this restriction to `Computational.Profile.all` and
  `Computational.Realizes` is tracked in #5293), and imposes no extra restriction (`tester := True`)
  on strict-PPT environments `Z`. `stringOTTarget` is uncapped
  `Computational.Profile.all fotFixedLenIdealNetPort` without an `ExecCap` bound (#10521).
* **Dummy-adversary witness:** against `dummyAdversary 2 _ _` at `stringOTRoutedNetPort`,
  `stringOTSource_eligible_dummy` and `stringOTWordDummyWitness` cover every strict-PPT environment
  `Z` and uniform strict-PPT auxiliary-input sampler across all four static corruption sets
  directly via `stringOTSimWord len`, without `SteadyAdversaryAdmissible` or cryptographic hardness
  assumptions.
* **Statistical error, exact `0`-error regime, and `len` hypothesis:** `Computational.Close`
  quantifies over uniform strict-PPT auxiliary-input samplers rather than non-uniform advice;
  however, `eval_exec_stringOTSimWord_dummy_eq_of_not_corruptReceiver` (exact `0` error when
  `0 ∈ C ∨ 1 ∉ C`, covering `∅`, `{0}`, and `{0, 1}`) and `advantage_stringOTSimWord_compSim_le`
  (`≤ (2 : ℝ≥0)⁻¹ ^ (κ + 1)` unconditionally across all `C`, including `{1}`) hold for every
  `len : ℕ → ℕ`, every (possibly unbounded) `A` and `Z`, and every `z : List Bool`. Because the
  global error `(2 : ℝ≥0)⁻¹ ^ (κ + 1)` is independent of `A`, `Z`, and `len`,
  `stringOTWord_concreteWitness`, `stringOTWord_concreteEmulates`, `stringOTWordDummyWitness`,
  `stringOTWordWitness`, and `stringOTWord_emulatesOn_admissible` require only
  `ComputableInPolyTime len encUnary encUnary` (matching `fotFixedLen_isPPT` and
  `stringOTHybrid_isPPT`).
* **Endpoint efficiency, completeness, and lower bound:** the hybrid and ideal endpoints are
  separately certified uniform strict PPT under the same
  `ComputableInPolyTime len encUnary encUnary` hypothesis: `stringOTHybrid_isPPT` and
  `stringOTHybrid_isReplyBounded` (`StringOT.WordState`), `fotBool_isPPT`, `fotBool_isReplyBounded`,
  `fotFixedLen_isPPT`, and `fotFixedLen_exists_stepPolyBounded`
  (`Functionality.StringOT.WordState`), and `stringOTSimWord_isPPT`,
  `stringOTSimWord_isReplyBounded`, and `isPPTFamily_execMachine_stringOTSimWord`
  (`StringOT.SimWord.PPT`). Honest-run completeness (`eval_exec_stringOTHonestEnv` in
  `StringOT.Realize`, `C = ∅`) and the corrupted-receiver `(1 / 3) * (3 / 4) ^ (3 * κ + 9)`
  zero-error impossibility (`C = {1}`, `StringOT.Concrete`) apply directly to `stringOTProtocol len`
  and `(fotFixedLen len).toProtocol`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.stringOTSource`, `Cslib.Crypto.Protocols.UC.stringOTTarget`: real- and
  ideal-world `Computational.Profile`s over `stringOTRoutedNetPort` and `fotFixedLenIdealNetPort`.
* `Cslib.Crypto.Protocols.UC.stringOTRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.stringOTRuntimeTarget`: `RuntimeBudget`-indexed concrete profiles
  lifting `stringOTSource` and `stringOTTarget` over an arbitrary control port with reply-cap floor
  `0`.

## Main results

* `Cslib.Crypto.Protocols.UC.stringOTSource_eligible_dummy`: `dummyAdversary` is eligible under
  `stringOTSource stringOTRoutedNetPort`.
* `Cslib.Crypto.Protocols.UC.eval_exec_stringOTSimWord_dummy_eq_of_not_corruptReceiver`: exact
  `0`-error execution equality between `stringOTProtocol len` (with `dummyAdversary`) and
  `(fotFixedLen len).toProtocol` (with `stringOTSimWord len`) whenever `0 ∈ C ∨ 1 ∉ C`.
* `Cslib.Crypto.Protocols.UC.advantage_stringOTSimWord_dummy_le`,
  `Cslib.Crypto.Protocols.UC.advantage_stringOTSimWord_compSim_le`: unconditional concrete
  pointwise advantage bound `≤ (2 : ℝ≥0)⁻¹ ^ (κ + 1)` across all static corruption sets `C`.
* `Cslib.Crypto.Protocols.UC.stringOTWord_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.stringOTWord_concreteEmulates`: `RuntimeBudget`-indexed
  `Computational.ConcreteWitness` and `Computational.ConcreteEmulates` steps with identity budget
  map and error `(2 : ℝ≥0)⁻¹ ^ (κ + 1)`.
* `Cslib.Crypto.Protocols.UC.stringOTWordDummyWitness`: designated `Computational.Witness` step
  pairing `dummyAdversary` directly with `stringOTSimWord len`.
* `Cslib.Crypto.Protocols.UC.stringOTWordWitness`: designated `Computational.Witness` step pairing
  any `stringOTSource`-eligible adversary `A` with `compSim (stringOTSimWord len) A`.
* `Cslib.Crypto.Protocols.UC.stringOTWord_emulatesOn_admissible`: uniform strict-PPT
  `Computational.EmulatesOn` step for `stringOTProtocol len` targeting
  `(fotFixedLen len).toProtocol` over `stringOTSource control` and uncapped
  `stringOTTarget Q R`.

## References

* [G. Brassard, C. Crépeau, J.-M. Robert,
  *All-or-Nothing Disclosure of Secrets*][BrassardCrepeauRobert1987] and
  [C. Crépeau, *Equivalence between Two Flavours of Oblivious Transfers*][Crepeau1988]:
  unconditional reductions from bit OT to string OT.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC realization in the
  hybrid model; adapted here to this library's static-corruption pull-based word-port framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Source, target, and runtime-indexed concrete profiles -/

/-- Library construction (no cited definition): real-world computational UC profile for
`stringOTProtocol len` over control port `control` (#1212, #5293, #8377). Uses
`stringOTRoutedNetPort`, requires `SteadyAdversaryAdmissible` on adversaries `A`, and imposes no
extra tester predicate beyond strict PPT of `Z`. -/
@[expose] noncomputable def stringOTSource {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R where
  network := stringOTRoutedNetPort
  adversary A := SteadyAdversaryAdmissible stringOTRoutedNetPort control A
  tester _ _ _ := True

/-- Library construction (no cited definition): ideal-world computational UC profile for
`(fotFixedLen len).toProtocol` at `fotFixedLenIdealNetPort`, imposing no extra predicates beyond
strict PPT (#1212, #5293, #8377). -/
@[expose] def stringOTTarget (Q R : Type) :
    Computational.Profile 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply Q R :=
  Computational.Profile.all fotFixedLenIdealNetPort

/-- Concrete `RuntimeBudget`-indexed real-world profile for `stringOTProtocol len` over control
port `control` with reply-cap floor `0` (#11047, #1212). -/
@[expose] noncomputable def stringOTRuntimeSource {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime fotFixedLenPartyPort control (stringOTSource control)
    (fun _ => 0)

/-- Concrete `RuntimeBudget`-indexed ideal-world profile for `(fotFixedLen len).toProtocol` over an
arbitrary control port `control` with reply-cap floor `0` (#11047, #1212). -/
@[expose] def stringOTRuntimeTarget {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteProfile 2 (OTInput (List Bool)) (OTOutput (List Bool))
      OTBackdoor OTBackdoorReply Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime fotFixedLenPartyPort control (stringOTTarget Q R)
    (fun _ => 0)

/-- `dummyAdversary` satisfies `stringOTSource` eligibility over `stringOTRoutedNetPort`. -/
theorem stringOTSource_eligible_dummy :
    (stringOTSource stringOTRoutedNetPort).Eligible stringOTRoutedNetPort
      (dummyAdversary 2 _ _) :=
  ⟨Adversary.isPPT_dummyAdversary 2 stringOTRoutedNetPort,
    steadyAdversaryAdmissible_dummy 2 stringOTRoutedNetPort⟩

/-! ### Exact and statistical word-state simulation bounds -/

/-- Exact `0`-error execution equality between `stringOTProtocol len` (with `dummyAdversary`) and
`(fotFixedLen len).toProtocol` (with computable `stringOTSimWord len`) whenever
`0 ∈ C ∨ 1 ∉ C` (`C = ∅`, `{0}`, `{0, 1}`), for every `len`, `Z`, `κ`, and `z` (zero hardness or
complexity assumptions). -/
theorem eval_exec_stringOTSimWord_dummy_eq_of_not_corruptReceiver (len : ℕ → ℕ)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∉ C)
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (stringOTProtocol len) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fotFixedLen len).toProtocol (stringOTSimWord len) C Z κ z).eval :=
  (eval_exec_stringOT_dummy_eq_of_not_corruptReceiver len hC Z κ z).trans
    (eval_exec_stringOTSimWord_eq len C Z κ z).symm

/-- Unconditional concrete dummy-adversary distinguishing advantage bound `≤ (2 : ℝ≥0)⁻¹ ^ (κ + 1)`
between `stringOTProtocol len` and `(fotFixedLen len).toProtocol` with computable
`stringOTSimWord len`, across all static corruption sets `C : Finset (Fin 2)` and arbitrary
`len`, `Z`, `κ`, `z` (zero hardness or complexity assumptions). -/
theorem advantage_stringOTSimWord_dummy_le (len : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
      (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (stringOTProtocol len) (fotFixedLen len).toProtocol
      (dummyAdversary 2 _ _) (stringOTSimWord len) C Z κ z ≤ (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  dsimp only [advantage]
  rw [eval_exec_stringOTSimWord_eq len C Z κ z]
  exact advantage_stringOT_dummy_le len C Z κ z

/-- Unconditional concrete pointwise distinguishing advantage bound `≤ (2 : ℝ≥0)⁻¹ ^ (κ + 1)`
between `stringOTProtocol len` with any adversary `A` and `(fotFixedLen len).toProtocol` with
`compSim (stringOTSimWord len) A`, across all static corruption sets `C : Finset (Fin 2)` and
arbitrary `len`, `Z`, `κ`, `z` (zero hardness or complexity assumptions). -/
theorem advantage_stringOTSimWord_compSim_le (len : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool)) Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (stringOTProtocol len) (fotFixedLen len).toProtocol A
      (compSim (stringOTSimWord len) A) C Z κ z ≤ (2 : ℝ≥0)⁻¹ ^ (κ + 1) := by
  dsimp only [advantage]
  rw [exec_eq_exec_dummy (stringOTProtocol len) A, exec_compSim]
  exact advantage_stringOTSimWord_dummy_le len C (absorbAdversary C A Z) κ z

/-! ### Concrete `RuntimeBudget`-indexed strict-PPT UC emulation steps -/

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fauth` realization: `stringOTHybrid` models sender `0`'s authenticated `0 → 1`
ciphertext channel inline on `StringOTNetQ`; restricts general adversaries to
`SteadyAdversaryAdmissible`, `#5293`, and leaves `stringOTTarget` uncapped without `ExecCap`,
`#10521`; pull-based word-port model, not ITM UC [Canetti2020]; unresolved scope tracked under
`#1212`):
`RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing any `stringOTSource`-eligible
adversary `A` with `compSim (stringOTSimWord len) A` for `stringOTProtocol len` targeting
`(fotFixedLen len).toProtocol` whenever `ComputableInPolyTime len encUnary encUnary`, with identity
budget map and unconditional concrete statistical error `(2 : ℝ≥0)⁻¹ ^ (κ + 1)` across all static
corruption sets `C : Finset (Fin 2)`. -/
theorem stringOTWord_concreteWitness {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : (stringOTSource control).Eligible control A) :
    Computational.ConcreteWitness
      (stringOTRuntimeSource control) (stringOTRuntimeTarget control)
      (stringOTProtocol len) (fotFixedLen len).toProtocol A
      (compSim (stringOTSimWord len) A) (fun _ b => b)
      (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  ⟨⟨isPPT_compSim_stringOTSimWord hlen hA.2, trivial⟩, fun _ _ _ _ _ h => h,
    fun κ _ C Z draw _ => Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      advantage_stringOTSimWord_compSim_le len A C Z κ z⟩

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fauth` realization: `stringOTHybrid` models sender `0`'s authenticated `0 → 1`
ciphertext channel inline on `StringOTNetQ`; restricts general adversaries to
`SteadyAdversaryAdmissible`, `#5293`, and leaves `stringOTTarget` uncapped without `ExecCap`,
`#10521`; pull-based word-port model, not ITM UC [Canetti2020]; unresolved scope tracked under
`#1212`):
`RuntimeBudget`-indexed `Computational.ConcreteEmulates` step targeting
`(fotFixedLen len).toProtocol` for `stringOTProtocol len` over any control port `control`, whenever
`ComputableInPolyTime len encUnary encUnary`, with identity budget map and concrete statistical
error `(2 : ℝ≥0)⁻¹ ^ (κ + 1)`. -/
theorem stringOTWord_concreteEmulates {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates
      (stringOTRuntimeSource control) (stringOTRuntimeTarget control)
      (stringOTProtocol len) (fotFixedLen len).toProtocol
      (fun _ b => b) (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) :=
  fun _ hA => ⟨compSim (stringOTSimWord len) _, stringOTWord_concreteWitness hlen control hA⟩

/-! ### Asymptotic uniform strict-PPT witnesses and `Computational.EmulatesOn` -/

private theorem negligible_stringOT_err :
    Negligible (fun κ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  simpa only [one_div, inv_pow] using Crypto.negligible_inv_two_pow_of_le (fun κ => Nat.le_succ κ)

/-- Intermediate step of `#1212` (falls short of an explicit-`fauth` realization and of a capped
target: `stringOTHybrid` models sender `0`'s authenticated `0 → 1` ciphertext channel inline on
`StringOTNetQ`; `stringOTTarget` is uncapped without `ExecCap`, `#10521`; pull-based word-port
model, not ITM UC [Canetti2020]; unresolved scope tracked under `#1212`): designated uniform
strict-PPT `Computational.Witness` pairing `dummyAdversary` directly with `stringOTSimWord len`
over
`stringOTRoutedNetPort` for `stringOTProtocol len` targeting `(fotFixedLen len).toProtocol`, for
every strict-PPT environment `Z`, uniform strict-PPT sampler `draw`, and static corruption set
`C : Finset (Fin 2)`, whenever `ComputableInPolyTime len encUnary encUnary`. No
`SteadyAdversaryAdmissible` premise or computational hardness assumption is required. -/
theorem stringOTWordDummyWitness {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary) :
    Computational.Witness fotFixedLenPartyPort stringOTRoutedNetPort
      (stringOTSource stringOTRoutedNetPort)
      (stringOTTarget (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
      (stringOTProtocol len) (fotFixedLen len).toProtocol
      (dummyAdversary 2 _ _) (stringOTSimWord len) where
  eligible := ⟨stringOTSimWord_isPPT hlen, trivial⟩
  carry _ _ h := ⟨h.1, trivial⟩
  close C Z _ draw _ := negligible_of_le negligible_stringOT_err fun κ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      advantage_stringOTSimWord_dummy_le len C Z κ z

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fauth` realization: `stringOTHybrid` models sender `0`'s authenticated `0 → 1`
ciphertext channel inline on `StringOTNetQ`; restricts general adversaries to
`SteadyAdversaryAdmissible`, `#5293`, and leaves `stringOTTarget` uncapped without `ExecCap`,
`#10521`; pull-based word-port model, not ITM UC [Canetti2020]; unresolved scope tracked under
`#1212`): designated
uniform strict-PPT `Computational.Witness` pairing any `stringOTSource`-eligible adversary `A` with
`compSim (stringOTSimWord len) A` for `stringOTProtocol len` targeting
`(fotFixedLen len).toProtocol` over any control port `control`, derived from
`stringOTWord_concreteWitness` via `Computational.ConcreteWitness.toWitness_runtime`. -/
theorem stringOTWordWitness {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 (OTInput (List Bool)) (OTOutput (List Bool))
      StringOTCompNetQ StringOTCompNetR Q R}
    (hA : (stringOTSource control).Eligible control A) :
    Computational.Witness fotFixedLenPartyPort control
      (stringOTSource control) (stringOTTarget Q R)
      (stringOTProtocol len) (fotFixedLen len).toProtocol
      A (compSim (stringOTSimWord len) A) :=
  (stringOTWord_concreteWitness hlen control hA).toWitness_runtime (.const 0) fun _ _ =>
    negligible_stringOT_err

/-- Intermediate step of `#1212` (falls short of unrestricted `Computational.Realizes` and of an
explicit-`fauth` realization: `stringOTHybrid` models sender `0`'s authenticated `0 → 1`
ciphertext channel inline on `StringOTNetQ`; restricts general adversaries to
`SteadyAdversaryAdmissible`, `#5293`, and leaves `stringOTTarget` uncapped without `ExecCap`,
`#10521`; pull-based word-port model, not ITM UC [Canetti2020]; unresolved scope tracked under
`#1212`): uniform
strict-PPT computational UC emulation step (`Computational.EmulatesOn`) targeting
`(fotFixedLen len).toProtocol` for `stringOTProtocol len` over `stringOTSource control` and
`stringOTTarget Q R` across all four static corruption sets `∅, {0}, {1}, {0, 1}`, whenever
`ComputableInPolyTime len encUnary encUnary`, with zero computational hardness assumptions.
Hybrid and ideal endpoints are separately certified uniform strict PPT under `hlen`
(`stringOTHybrid_isPPT`, `fotBool_isPPT`, `fotFixedLen_isPPT`,
`isPPTFamily_execMachine_stringOTSimWord`). Derived from `stringOTWord_concreteEmulates` via
`Computational.ConcreteEmulates.toEmulatesOn_runtime`; `stringOTWordDummyWitness` covers
`dummyAdversary` directly via `stringOTSimWord len` without `SteadyAdversaryAdmissible`. -/
theorem stringOTWord_emulatesOn_admissible {len : ℕ → ℕ}
    (hlen : ComputableInPolyTime len encUnary encUnary)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn fotFixedLenPartyPort control
      (stringOTSource control) (stringOTTarget Q R)
      (stringOTProtocol len) (fotFixedLen len).toProtocol :=
  (stringOTWord_concreteEmulates hlen control).toEmulatesOn_runtime (.const 0) fun _ _ =>
    negligible_stringOT_err

/-! ### Checked scaling and boundary witnesses -/

-- Scaling non-vacuity witness at `len κ = κ`: all endpoints are uniform strict PPT, and the
-- concrete, dummy, and general-adversary emulation theorems instantiate on `dummyAdversary`, an
-- auxiliary-input-reading strict-PPT environment `Z`, and a scaling strict-PPT sampler `draw`
-- across every static corruption set `C : Finset (Fin 2)` and every security parameter `κ`.
private example {Q R : Type} (control : WordPort Q R) (C : Finset (Fin 2)) :
    let len : ℕ → ℕ := fun κ => κ
    let D := dummyAdversary 2 (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
    let Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :=
      fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun κ => pure (encUnary κ)
    DynHybridProtocol.IsPPT Decoder.nat (stringOTHybrid len)
        fotFixedLenPartyPort stringOTNetPort fotBoolPartyPort ∧
      (fot Bool).IsPPT fotBoolPartyPort fotBoolBackPort ∧
      (fotFixedLen len).IsPPT fotFixedLenPartyPort fotBoolBackPort ∧
      (stringOTSimWord len).IsPPT fotFixedLenIdealNetPort stringOTRoutedNetPort ∧
      Machine.IsPPTFamily (execMachine (fotFixedLen len).toProtocol (stringOTSimWord len))
        WordInterface.empty (WordInterface.exec fotFixedLenPartyPort stringOTRoutedNetPort) ∧
      Computational.EmulatesOn fotFixedLenPartyPort control
        (stringOTSource control) (stringOTTarget Q R)
        (stringOTProtocol len) (fotFixedLen len).toProtocol ∧
      Computational.ConcreteEmulates (stringOTRuntimeSource control)
        (stringOTRuntimeTarget control) (stringOTProtocol len) (fotFixedLen len).toProtocol
        (fun _ b => b) (fun κ _ => (2 : ℝ≥0)⁻¹ ^ (κ + 1)) ∧
      Computational.Close (exec (stringOTProtocol len) D C Z)
        (exec (fotFixedLen len).toProtocol (stringOTSimWord len) C Z) ∧
      Computational.Close (exec (stringOTProtocol len) D C Z)
        (exec (fotFixedLen len).toProtocol (compSim (stringOTSimWord len) D) C Z) ∧
      (∃ budget : ℕ → Computational.RuntimeBudget,
        Computational.RuntimeBudget.IsPolynomial budget ∧
        ∀ κ, (stringOTRuntimeSource stringOTRoutedNetPort).tester κ (budget κ) D C Z draw ∧
          Game.advantage
            (Computational.sampled (exec (stringOTProtocol len) D C Z) draw κ)
            (Computational.sampled (exec (fotFixedLen len).toProtocol
              (compSim (stringOTSimWord len) D) C Z) draw κ) ≤ (2 : ℝ≥0)⁻¹ ^ (κ + 1)) := by
  intro len D Z draw
  have hlen : ComputableInPolyTime len encUnary encUnary := ComputableInPolyTime.id'
  have hZ : Z.IsPPT fotFixedLenPartyPort stringOTRoutedNetPort := by
    have hhead : ComputableInPolyTime (fun e : EnvParam => e.aux.headD false)
        encEnvParam encBool := by realize_ppt
    exact hhead.isOraclePPTOn.congr fun _ _ _ _ => rfl
  have hTests :
      (stringOTSource stringOTRoutedNetPort).Tests fotFixedLenPartyPort
        stringOTRoutedNetPort D C Z := ⟨hZ, trivial⟩
  have hdraw : IsPPTOn encUnary encBits draw :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun κ => encUnary κ) encUnary encBits).isPPTOn
  obtain ⟨budget, hpoly, _, hrun⟩ :=
    Computational.exists_polyRuntimeSchedule hZ hdraw (fun _ => 0) (.const 0)
  have wC := stringOTWord_concreteWitness hlen stringOTRoutedNetPort stringOTSource_eligible_dummy
  exact ⟨stringOTHybrid_isPPT hlen, fotBool_isPPT, fotFixedLen_isPPT hlen,
    stringOTSimWord_isPPT hlen, isPPTFamily_execMachine_stringOTSimWord hlen,
    stringOTWord_emulatesOn_admissible hlen control,
    stringOTWord_concreteEmulates hlen control,
    (stringOTWordDummyWitness hlen).close C Z hTests,
    (stringOTWordWitness hlen stringOTRoutedNetPort stringOTSource_eligible_dummy).close C Z hTests,
    ⟨budget, hpoly, fun κ =>
      let ht := ⟨trivial, Nat.zero_le _, hrun κ⟩
      ⟨ht, wC.bound κ (budget κ) C Z draw ht⟩⟩⟩

-- Boundary witness at `len κ = 0`, `κ = 0`, `z = []`, exact `0`-error when `0 ∈ C ∨ 1 ∉ C`, and
-- rejection of a degenerate zero-state `RuntimeBudget` by `stringOTRuntimeSource`.
private example (C : Finset (Fin 2)) :
    let len : ℕ → ℕ := fun _ => 0
    let D := dummyAdversary 2 (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
      (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR)
    let Z : Environment 2 (OTInput (List Bool)) (OTOutput (List Bool))
        (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
        (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR) :=
      fun _ z => pure (z.headD false)
    let draw : Computational.Sampler := fun _ => pure []
    (exec (stringOTProtocol len) D ∅ Z 0 []).eval =
        (exec (fotFixedLen len).toProtocol (stringOTSimWord len) ∅ Z 0 []).eval ∧
      advantage (stringOTProtocol len) (fotFixedLen len).toProtocol D
        (compSim (stringOTSimWord len) D) C Z 0 [] ≤ (2 : ℝ≥0)⁻¹ ^ 1 ∧
      Computational.EmulatesOn fotFixedLenPartyPort stringOTRoutedNetPort
        (stringOTSource stringOTRoutedNetPort)
        (stringOTTarget (RoutedNetQ 2 (OTInput (List Bool)) StringOTCompNetQ)
          (RoutedNetR (OTOutput (List Bool)) StringOTCompNetR))
        (stringOTProtocol len) (fotFixedLen len).toProtocol ∧
      ¬ (stringOTRuntimeSource stringOTRoutedNetPort).tester 0
        ⟨⟨0, 0, 0⟩, ⟨0, 0, 0⟩, 0, 0⟩ D C Z draw := by
  intro len D Z draw
  have hlen : ComputableInPolyTime len encUnary encUnary := .const 0
  exact ⟨eval_exec_stringOTSimWord_dummy_eq_of_not_corruptReceiver len (Or.inr (by simp)) Z 0 [],
    advantage_stringOTSimWord_compSim_le len D C Z 0 [],
    stringOTWord_emulatesOn_admissible hlen stringOTRoutedNetPort,
    fun ⟨_, _, hrun, _⟩ => Computational.not_withinEnvControlTime_zero_states hrun⟩

end Cslib.Crypto.Protocols.UC

end
