/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.ProtocolWord.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Realize

/-!
# Computational Strict-PPT UC Emulation Steps for `comAndWordProtocol`

Intermediate step toward #1212 (falls short of unrestricted `Computational.Realizes`:
`comAndSource` restricts general adversaries to `SteadyAdversaryAdmissible`, `comAndTarget` is
uncapped without `ExecCap`, the hybrid functionality is ideal `fHCom2Word (extCap cap)`, and
`comAndHybridWord` retains the authenticated proof-announcement check (authOk); #1212, #5293, and
#10521 remain open).

Lifts the concrete `RuntimeBudget`-indexed (`Computational.ConcreteWitness`,
`Computational.ConcreteEmulates`) and asymptotic (`Computational.Witness`,
`Computational.EmulatesOn`) uniform strict-PPT UC emulation theorems of `ComAnd.Realize` from the
function-state protocol `comAndProtocol cap` to its association-list word-state counterpart
`comAndWordProtocol cap` (`ComAnd.ProtocolWord.Hybrid`), targeting the word-state ideal
functionality `(fHComAndWord cap).toProtocol` (and transferring back to `(fHComAnd cap).toProtocol`
for callers stated against the abstract functionality) across all four static corruption sets
`C ∈ {∅, {0}, {1}, {0, 1}}` (#1212, #5293, #8377, #11047).

All profiles (`comAndSource`, `comAndTarget`, `comAndRuntimeSource`, `comAndRuntimeTarget`) and
`comAndSource_eligible_dummy` are reused directly from `ComAnd.Realize` over `hcomAndPartyPort`,
`comAndRealNetPort`, and `comAndIdealNetPort`. Both endpoints of the primary theorems are
separately certified uniform strict PPT under `ComputableInPolyTime cap encUnary encNat` by
`comAndWordProtocol_isPPT` (`ComAnd.ProtocolWord`, over `fHCom2Word (extCap cap)`) and
`fHComAndWord_isPPT` (`Functionality.HomomorphicCommitment.AndWordState`).

## Model boundary

Every result is an intermediate step toward #1212 in this library's two-party, single-session,
static-corruption, pull-based, uniform strict-PPT word-port UC model (`Computational.lean`,
`PPT.lean`, `RuntimeConcrete.lean`), with zero computational hardness assumptions and ideal
`fHCom2Word (extCap cap)` as the hybrid functionality. No equivalence with interactive Turing
machine UC [Canetti2020] is claimed:

* `comAndSource control` restricts general adversaries `A` to `SteadyAdversaryAdmissible` (excluding
  stateful adversaries whose additive growth depends on `PPTParam.replyBound` or whose
  per-activation request cost is not bounded by a uniform polynomial-time unary function of
  `(p, req)`; lifting this restriction is tracked in #5293), and places no extra restriction
  (`tester := True`) on strict-PPT environments `Z`.
* `comAndTarget` is uncapped `Computational.Profile.all comAndIdealNetPort` without an `ExecCap`
  bound (#10521); replies carrying `HComAndOutput.openedLin` or `HComOutput.openedLin` echo the
  queried slot list and are not bounded independently of the query.
* Against `dummyAdversary` at `comAndRealNetPort`, `comAndWordDummyWitness` pairs `dummyAdversary`
  directly with `comAndSimWord cap` without a `SteadyAdversaryAdmissible` hypothesis.
* `comAndHybridWord` retains `comAndHybrid`'s authenticated proof-announcement check (authOk) in
  `sendChallenge` for honest provers and unauthenticated challenge delivery in `deliverChallenge`
  (#1212).
* `advantage_comAndWordProtocol_compSim_le` holds for every `cap : ℕ → ℕ`, every (possibly
  unbounded) `A` and `Z`, and every `z : List Bool` with statistical error
  `(cap κ : ℝ≥0) * 2⁻¹ ^ κ`. `comAndWord_concreteWitness` and `comAndWord_concreteEmulates` require
  only `ComputableInPolyTime cap encUnary encNat` (no `PolynomiallyBounded cap`). The asymptotic
  theorems (`comAndWordDummyWitness`, `comAndWordWitness`,
  `comAndWord_emulatesOn_fHComAndWord_admissible`, `comAndWord_emulatesOn_admissible`) additionally
  require `PolynomiallyBounded cap` so that `(cap κ : ℝ≥0) * 2⁻¹ ^ κ` is negligible, and quantify
  over uniform strict-PPT auxiliary-input samplers via `Computational.Close`.

## Main results

* `Cslib.Crypto.Protocols.UC.advantage_comAndWordProtocol_compSim_le`: concrete pointwise
  distinguishing advantage `≤ (cap κ : ℝ≥0) * 2⁻¹ ^ κ` between `comAndWordProtocol cap` and
  `(fHComAndWord cap).toProtocol` for any adversary `A` and `compSim (comAndSimWord cap) A`.
* `Cslib.Crypto.Protocols.UC.comAndWord_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.comAndWord_concreteEmulates`: `RuntimeBudget`-indexed
  `Computational.ConcreteWitness` and `Computational.ConcreteEmulates` for `comAndWordProtocol cap`
  targeting `(fHComAndWord cap).toProtocol` with identity budget map and error
  `(cap κ : ℝ≥0) * 2⁻¹ ^ κ`.
* `Cslib.Crypto.Protocols.UC.comAndWordDummyWitness`: designated `Computational.Witness` pairing
  `dummyAdversary` directly with `comAndSimWord cap` targeting `(fHComAndWord cap).toProtocol`.
* `Cslib.Crypto.Protocols.UC.comAndWordWitness`: designated `Computational.Witness` pairing any
  `comAndSource`-eligible adversary `A` with `compSim (comAndSimWord cap) A` targeting
  `(fHComAndWord cap).toProtocol`.
* `Cslib.Crypto.Protocols.UC.comAndWord_emulatesOn_fHComAndWord_admissible`: uniform strict-PPT
  `Computational.EmulatesOn` of `(fHComAndWord cap).toProtocol` by `comAndWordProtocol cap` over
  `comAndSource control` and uncapped `comAndTarget Q R`.
* `Cslib.Crypto.Protocols.UC.comAndWord_emulatesOn_admissible`: transfer of
  `comAndWord_emulatesOn_fHComAndWord_admissible` to the abstract `(fHComAnd cap).toProtocol`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete statistical and `RuntimeBudget`-indexed bounds -/

/-- Concrete pointwise distinguishing advantage between `comAndWordProtocol cap` with any adversary
`A` and `(fHComAndWord cap).toProtocol` with `compSim (comAndSimWord cap) A`: at most
`(cap κ : ℝ≥0) * 2⁻¹ ^ κ` for every capacity schedule `cap`, static corruption set
`C : Finset (Fin 2)`, environment `Z`, security parameter `κ`, and auxiliary input `z`, with no
hardness or complexity assumptions. -/
theorem advantage_comAndWordProtocol_compSim_le (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComAndInput HComAndOutput Q R)
    (κ : ℕ) (z : List Bool) :
    advantage (comAndWordProtocol cap) (fHComAndWord cap).toProtocol A
      (compSim (comAndSimWord cap) A) C Z κ z ≤ (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  dsimp only [advantage]
  rw [eval_exec_comAndWordProtocol_eq, eval_exec_fHComAndWord_eq]
  exact advantage_comAndWord_compSim_le cap A C Z κ z

/-- Intermediate step toward `#1212` (restricts general adversaries to `SteadyAdversaryAdmissible`,
`#5293`, and leaves `comAndTarget` uncapped without `ExecCap`, `#10521`; pull-based word-port model
over ideal `fHCom2Word (extCap cap)` with the authenticated proof-announcement check (authOk)):
`RuntimeBudget`-indexed `Computational.ConcreteWitness` pairing any `comAndSource`-eligible
adversary `A` with `compSim (comAndSimWord cap) A` for `comAndWordProtocol cap` targeting
`(fHComAndWord cap).toProtocol`, for any `cap` computable in polynomial time from unary `κ` to
binary `encNat`, with identity budget map and concrete statistical error
`(cap κ : ℝ≥0) * 2⁻¹ ^ κ` across all static corruption sets `C : Finset (Fin 2)`. -/
theorem comAndWord_concreteWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R}
    (hA : (comAndSource control).Eligible control A) :
    Computational.ConcreteWitness (comAndRuntimeSource control) (comAndRuntimeTarget control)
      (comAndWordProtocol cap) (fHComAndWord cap).toProtocol A (compSim (comAndSimWord cap) A)
      (fun _ b => b) (fun κ _ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  let w := comAnd_concreteWitness hcap control hA
  { eligible := w.eligible
    carry := w.carry
    bound := fun κ _ C Z draw _ =>
      Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
        advantage_comAndWordProtocol_compSim_le cap A C Z κ z }

/-- Intermediate step toward `#1212` (restricts general adversaries to `SteadyAdversaryAdmissible`,
`#5293`, and leaves `comAndTarget` uncapped without `ExecCap`, `#10521`; pull-based word-port model
over ideal `fHCom2Word (extCap cap)` with the authenticated proof-announcement check (authOk)):
`RuntimeBudget`-indexed `Computational.ConcreteEmulates` of `(fHComAndWord cap).toProtocol` by
`comAndWordProtocol cap` over any control port `control`, for any `cap` computable in polynomial
time from unary `κ` to binary `encNat`, with identity budget map and statistical error
`(cap κ : ℝ≥0) * 2⁻¹ ^ κ`. -/
theorem comAndWord_concreteEmulates {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat)
    {Q R : Type} (control : WordPort Q R) :
    Computational.ConcreteEmulates (comAndRuntimeSource control) (comAndRuntimeTarget control)
      (comAndWordProtocol cap) (fHComAndWord cap).toProtocol
      (fun _ b => b) (fun κ _ => (cap κ : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  fun _ hA => ⟨compSim (comAndSimWord cap) _, comAndWord_concreteWitness hcap control hA⟩

/-! ### Asymptotic uniform strict-PPT witnesses and `Computational.EmulatesOn` -/

private theorem close_lift_word (cap : ℕ → ℕ) {Q R : Type}
    (A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R)
    (S : ExecAdversary 2 HComAndInput HComAndOutput HComAndBackdoor (Option HComAndOutput) Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 HComAndInput HComAndOutput Q R)
    (h : Computational.Close (exec (comAndProtocol cap) A C Z)
      (exec (fHComAnd cap).toProtocol S C Z)) :
    Computational.Close (exec (comAndWordProtocol cap) A C Z)
      (exec (fHComAndWord cap).toProtocol S C Z) :=
  Game.Indistinguishable.trans
    (Computational.Close.of_eval_eq (eval_exec_comAndWordProtocol_eq cap A C Z))
    (Game.Indistinguishable.trans h
      (Computational.Close.of_eval_eq fun κ z => (eval_exec_fHComAndWord_eq cap S C Z κ z).symm))

/-- Intermediate step toward `#1212` (leaves `comAndTarget` uncapped without `ExecCap`, `#10521`;
pull-based word-port model over ideal `fHCom2Word (extCap cap)` with the authenticated
proof-announcement check (authOk), not ITM UC [Canetti2020]): designated uniform strict-PPT
`Computational.Witness` pairing `dummyAdversary` directly with `comAndSimWord cap` over
`comAndRealNetPort` for `comAndWordProtocol cap` targeting `(fHComAndWord cap).toProtocol`, across
all static corruption sets `C : Finset (Fin 2)`, whenever `cap` is polynomial-time computable
(`encUnary → encNat`) and polynomially bounded (no `SteadyAdversaryAdmissible`, `#5293`, needed for
`dummyAdversary`). -/
theorem comAndWordDummyWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap) :
    Computational.Witness hcomAndPartyPort comAndRealNetPort
      (comAndSource comAndRealNetPort)
      (comAndTarget (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
        (RoutedNetR HComAndOutput ComAndFullNetR))
      (comAndWordProtocol cap) (fHComAndWord cap).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 HComAndInput ComAndFullNetQ)
        (RoutedNetR HComAndOutput ComAndFullNetR))
      (comAndSimWord cap) :=
  let w := comAndDummyWitness hcap hcapPoly
  ⟨w.eligible, w.carry, fun C Z hZ => close_lift_word cap _ _ C Z (w.close C Z hZ)⟩

/-- Intermediate step toward `#1212` (restricts general adversaries to `SteadyAdversaryAdmissible`,
`#5293`, and leaves `comAndTarget` uncapped without `ExecCap`, `#10521`; pull-based word-port model
over ideal `fHCom2Word (extCap cap)` with the authenticated proof-announcement check (authOk), not
ITM UC [Canetti2020]): designated uniform strict-PPT `Computational.Witness` pairing any
`comAndSource`-eligible adversary `A` with `compSim (comAndSimWord cap) A` for
`comAndWordProtocol cap` targeting `(fHComAndWord cap).toProtocol` over any control port `control`,
whenever `cap` is polynomial-time computable (`encUnary → encNat`) and polynomially bounded. -/
theorem comAndWordWitness {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R)
    {A : ExecAdversary 2 HComAndInput HComAndOutput ComAndFullNetQ ComAndFullNetR Q R}
    (hA : (comAndSource control).Eligible control A) :
    Computational.Witness hcomAndPartyPort control (comAndSource control) (comAndTarget Q R)
      (comAndWordProtocol cap) (fHComAndWord cap).toProtocol A (compSim (comAndSimWord cap) A) :=
  let w := comAndWitness hcap hcapPoly control hA
  ⟨w.eligible, w.carry, fun C Z hZ => close_lift_word cap A _ C Z (w.close C Z hZ)⟩

/-- Intermediate step toward `#1212` (restricts general adversaries to `SteadyAdversaryAdmissible`,
`#5293`, and leaves `comAndTarget` uncapped without `ExecCap`, `#10521`; pull-based word-port model
over ideal `fHCom2Word (extCap cap)` with the authenticated proof-announcement check (authOk), not
ITM UC [Canetti2020]): uniform strict-PPT computational UC emulation (`Computational.EmulatesOn`)
of `(fHComAndWord cap).toProtocol` by `comAndWordProtocol cap` over `comAndSource control` and
`comAndTarget Q R` across all static corruption sets `C : Finset (Fin 2)`, whenever `cap` is
polynomial-time computable (`encUnary → encNat`) and polynomially bounded, with zero computational
hardness assumptions. Both endpoints are separately certified uniform strict PPT under `hcap`
(`comAndWordProtocol_isPPT` and `fHComAndWord_isPPT`); `comAndWordDummyWitness` covers
`dummyAdversary` directly via `comAndSimWord cap` without `SteadyAdversaryAdmissible`. -/
theorem comAndWord_emulatesOn_fHComAndWord_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomAndPartyPort control (comAndSource control) (comAndTarget Q R)
      (comAndWordProtocol cap) (fHComAndWord cap).toProtocol :=
  fun _ hA => ⟨compSim (comAndSimWord cap) _, comAndWordWitness hcap hcapPoly control hA⟩

/-- Intermediate step toward `#1212` (same model boundary, `SteadyAdversaryAdmissible` /
uncapped-target restrictions, ideal `fHCom2Word (extCap cap)`, and authOk check as
`comAndWord_emulatesOn_fHComAndWord_admissible`, `#5293`, `#10521`): transfers
`comAndWord_emulatesOn_fHComAndWord_admissible` to the abstract ideal functionality
`(fHComAnd cap).toProtocol`. -/
theorem comAndWord_emulatesOn_admissible {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) (hcapPoly : PolynomiallyBounded cap)
    {Q R : Type} (control : WordPort Q R) :
    Computational.EmulatesOn hcomAndPartyPort control (comAndSource control) (comAndTarget Q R)
      (comAndWordProtocol cap) (fHComAnd cap).toProtocol :=
  fun A hA =>
    let w := comAndWitness hcap hcapPoly control hA
    ⟨compSim (comAndSimWord cap) A, w.eligible, w.carry, fun C Z hZ =>
      Game.Indistinguishable.trans
        (Computational.Close.of_eval_eq (eval_exec_comAndWordProtocol_eq cap A C Z))
        (w.close C Z hZ)⟩

end Cslib.Crypto.Protocols.UC

end
