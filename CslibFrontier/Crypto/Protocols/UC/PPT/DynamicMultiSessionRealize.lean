/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSessionConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSession
public import CslibFrontier.Crypto.Protocols.UC.PPT.DynamicMultiSessionRealize.WordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.ReplyCaps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Strict-PPT concrete and asymptotic dynamic-SID UC composition

Library infrastructure (no cited theorem) toward `#1212`, `#5293`, and `#11047`: combines the
word-state lazy session-table certificates of
`CslibFrontier/Crypto/Protocols/UC/PPT/DynamicMultiSessionRealize/WordState.lean`
(`composeDynWord`, `dynHybridSimWord`, `isPPT_compSim_dynHybridSimWord`) with the uniform
randomized-hop reduction `dynUniformHopEnv` and the call-bounded concrete bounds of
`CslibFrontier/Crypto/Protocols/UC/DynamicMultiSessionConcrete.lean` to prove end-to-end
`Computational.ConcreteEmulates` and `Computational.EmulatesOn` composition theorems for
`composeDyn` and `composeDynWord`.

## Sampled telescoping and uniform-statistical shortcut

Because `Computational.Close` quantifies over uniform strict-PPT auxiliary-input samplers `draw`
rather than fixed advice sequences `z : ℕ → List Bool`,
`advantage_sampled_composeDyn_eq_dyadicSize_mul` proves the exact `dyadicSize (b κ + 1)`
telescoping identity directly for `Computational.sampled` using `Game.advantage_hybrid_average`,
while `negligible_advantage_composeDynWord_of_isPPT` transfers the pointwise
`negligible_advantage_composeDyn_of_isPPT` headline directly to `composeDynWord` and
`dynHybridSimWord`.

For subroutines carrying an unconditional (environment-independent) statistical single-session
bound `ε κ`, `composeDyn_concreteEmulates_runtime_of_uniform`, `composeDyn_emulatesOn_of_uniform`,
and `composeDynWord_emulatesOn_of_uniform` bypass `dynUniformHopEnv` and require neither
subroutine/simulator call-budget schedules nor a global `IsReplyBounded` certificate on
`execMachine φ S · C` (only `Adversary.IsPPT` and `Machine.IsReplyBounded` on `S`, plus `ρ`'s call
bound; the `RuntimeBudget` version also takes the component reply caps `DynComposeReplyCaps`).

## Reply caps for the `RuntimeBudget` theorems

The `RuntimeBudget` theorems need every reply reaching the environment to fit in `minCap κ` bits, in
both the real and the ideal execution. `DynComposeReplyCaps.execReplyBoundedOn` derives both bounds
from caps on the inputs `ρ`, `π`, `φ`, `S` (`DynComposeReplyCaps`) and one cap on the adversary
`A` (`Machine.RepliesWithin`, a clause of `dynComposeRuntimeSource`), so no hypothesis mentions the
composed simulator `compSim (dynHybridSimWord S) A`. The caps bound reply lengths only, so the
adversary's reply type may be infinite. For globally reply-bounded components,
`exists_dynComposeReplyCaps` provides polynomially bounded caps.

## Model boundary

All theorems hold in this library's pull-based, fixed-`n`-party, depth-1 dynamic-SID,
static-corruption, uniform strict-PPT word-port UC model, with separate call-budget
(`PolyBounded` / `Machine.IsBounded`) and strict-PPT (`PPTCertificate`) premises. No equivalence
to Canetti's interactive Turing machine UC composition theorem ([Canetti2020], Theorem 22) is
claimed; unresolved scope is tracked under `#1212`, `#5293`, and `#11047`.

* **Profile restrictions (not unrestricted `Computational.Realizes`):** `dynComposeSource`
  restricts strict-PPT adversaries to `AdversaryRequestCostBounded` (providing the
  state-independent, untruncated-reply-independent per-activation `WordInterface.requestCost` bound
  needed to certify `compSim (dynHybridSimWord S) A`, without requiring
  `SteadyAdversaryAdmissible.steady`, so stateful reply-retaining adversaries are admitted;
  unresolved scope tracked under `#5293`) plus `PolyBounded`, and restricts testers to
  `Computational.AdversaryCap` plus `PolyBounded`. Accordingly, the asymptotic theorems conclude
  `Computational.EmulatesOn` rather than unrestricted `Computational.Realizes` over
  `Computational.Profile.all`.
* **Target reply caps (`#10521`):** `dynComposeTarget` carries `Computational.AdversaryCap` and
  tester `PolyBounded`, not `Computational.ProtocolCap` / `Computational.ExecCap`. When both `ρ`
  and `φ` are globally `Machine.IsReplyBounded`, `composeDyn_emulatesOn_execCut` and
  `composeDynWord_emulatesOn_execCut` refine the target to `Computational.Profile.execCut`
  (unresolved scope on uncapped target profiles is tracked under `#10521`).
* **Runtime profile adversary budget:** `Computational.ConcreteProfile.ofRuntime` does not bound
  the adversary by `RuntimeBudget`, so `dynComposeRuntimeSource` fixes an explicit adversary
  call-budget schedule `qA : ℕ → ℕ`, network-reply cap `netCap : ℕ → ℕ`, and reply-cap floor
  `minCap : ℕ → ℕ`, and admits only adversaries whose `control` replies fit in `minCap κ` bits
  whenever their network replies fit in `netCap κ` bits. Adversaries exporting longer replies are
  outside this concrete profile. In the machine-polymorphic `composeDyn_concreteEmulates`,
  callers supplying time-based `tester` predicates must bound description size (unresolved scope
  tracked under `#5285`).
* **Component reply caps:** the four `RuntimeBudget` theorems assume `DynComposeReplyCaps`: numeric
  reply caps on `ρ`, `π`, `φ`, and `S` separately. Components with replies of unbounded,
  environment-chosen length are outside these theorems.
* **Inhabited outer network ports:** `WordPort.dynNet` requires a total `WordPort` on the outer
  network interface (hence inhabited `NetQ` and `NetR`, so `Empty` outer ports must be presented
  with a `Unit` port or a dedicated empty-outer encoding).
* **Uniform auxiliary input:** `Computational.Close` quantifies over uniform strict-PPT samplers
  (`IsPPTOn encUnary encBits`), not non-uniform advice sequences.

## Main definitions

* `Cslib.Crypto.Protocols.UC.dynComposeSource`,
  `Cslib.Crypto.Protocols.UC.dynComposeTarget`: asymptotic `Computational.Profile` pair for
  strict-PPT dynamic-SID composition on `dynOuterNetPort`.
* `Cslib.Crypto.Protocols.UC.dynComposeRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.dynComposeRuntimeTarget`: `RuntimeBudget`-indexed
  `Computational.ConcreteProfile` pair parameterized by an adversary call schedule, a network-reply
  cap, and a reply-cap floor.
* `Cslib.Crypto.Protocols.UC.dynComposeReplyCap`,
  `Cslib.Crypto.Protocols.UC.DynComposeReplyCaps`: explicit composed reply cap, and the component
  reply caps on `ρ`, `π`, `φ`, and `S` assumed by the `RuntimeBudget` theorems.

## Main results

* `Cslib.Crypto.Protocols.UC.negligible_advantage_composeDynWord_of_isPPT`: pointwise asymptotic
  dynamic-SID composition for `composeDynWord` and `dynHybridSimWord`.
* `Cslib.Crypto.Protocols.UC.advantage_sampled_composeDyn_eq_dyadicSize_mul`: exact
  `dyadicSize (b κ + 1)` telescoping identity over any auxiliary-input sampler `draw`.
* `Cslib.Crypto.Protocols.UC.dynComposeSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.dynComposeSource_tests_dummy`: `dummyAdversary` eligibility and tester
  admission in `dynComposeSource`.
* `Cslib.Crypto.Protocols.UC.repliesWithin_corruptRouter_composeDyn`,
  `Cslib.Crypto.Protocols.UC.repliesWithin_dynHybridSimWord`,
  `Cslib.Crypto.Protocols.UC.DynComposeReplyCaps.execReplyBoundedOn`,
  `Cslib.Crypto.Protocols.UC.exists_dynComposeReplyCaps`: explicit reply caps for `composeDyn` and
  `dynHybridSimWord`, the resulting real and ideal execution-boundary bounds, and polynomially
  bounded caps for globally reply-bounded components.
* `Cslib.Crypto.Protocols.UC.composeDyn_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.composeDyn_concreteEmulates`: machine-polymorphic concrete dynamic-SID
  composition using `dynHybridSimWord` and `dynUniformHopEnv`.
* `Cslib.Crypto.Protocols.UC.composeDyn_concreteWitness_runtime`,
  `Cslib.Crypto.Protocols.UC.composeDyn_concreteEmulates_runtime`,
  `Cslib.Crypto.Protocols.UC.composeDyn_concreteWitness_runtime_of_uniform`,
  `Cslib.Crypto.Protocols.UC.composeDyn_concreteEmulates_runtime_of_uniform`: `RuntimeBudget`
  concrete dynamic-SID composition from `ucWithinCalls` or uniform statistical single-session
  bounds, with strict-PPT `compSim (dynHybridSimWord S) A`.
* `Cslib.Crypto.Protocols.UC.composeDyn_dummyWitness`,
  `Cslib.Crypto.Protocols.UC.composeDyn_witness`,
  `Cslib.Crypto.Protocols.UC.composeDyn_emulatesOn`,
  `Cslib.Crypto.Protocols.UC.composeDyn_emulatesOn_of_uniform`: asymptotic strict-PPT dynamic-SID
  composition for `composeDyn` from computational or uniform statistical single-session security.
* `Cslib.Crypto.Protocols.UC.emulatesOn_composeDynWord_iff`,
  `Cslib.Crypto.Protocols.UC.composeDynWord_emulatesOn`,
  `Cslib.Crypto.Protocols.UC.composeDynWord_emulatesOn_of_uniform`: exact `EmulatesOn` transfer and
  composition theorems for the word-state protocol `composeDynWord`.
* `Cslib.Crypto.Protocols.UC.composeDynWord_emulatesOn_trans`,
  `Cslib.Crypto.Protocols.UC.composeDyn_emulatesOn_execCut`,
  `Cslib.Crypto.Protocols.UC.composeDynWord_emulatesOn_execCut`: transitive word-state hybrid
  replacement and `Computational.Profile.execCut` target refinement.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 6.1 (Theorem 22 and
  Corollaries 23–24): context for multi-session universal composition; the theorems here are
  original library infrastructure in the pull-based strict-PPT word model.
* [C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok, M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*][BrzuskaDFKK2018]: parallel-package hybrid argument.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Pointwise word-state corollary and sampled telescoping identity -/

section Telescoping

variable {SID : Type} [DecidableEq SID] {n : ℕ}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Type}

/-- Pointwise asymptotic computational dynamic-SID composition for `composeDynWord` and
`dynHybridSimWord`, transferred directly from `negligible_advantage_composeDyn_of_isPPT` via
`exec_composeDynWord` and `exec_dynHybridSimWord`. -/
theorem negligible_advantage_composeDynWord_of_isPPT
    {encSID : SID ↪ List Bool} (dSID : Decoder encSID) (C : Finset (Fin n))
    {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
    {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
    {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
    {z : ℕ → List Bool} {pρ pZ : Polynomial ℕ}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq₁ : WordPort NQ₁ NR₁}
    (hρ_q : ρ.PolyBounded pρ) (hZ_q : Z.PolyBounded pZ)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (dynOuterNetPort dSID party net subParty nq₁))
    (hρ : ρ.IsPPT dSID party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hπ : π.IsPPT subParty nq₁)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
    (hφS : SSP.Package.IsPPT (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hφSR : SSP.Package.IsReplyBounded (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hsingle : ∀ D : Environment n SubIn SubOut
        (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁),
      D.IsPPT subParty (WordPort.sum subParty nq₁) →
      Negligible (fun κ => advantage π φ (dummyAdversary n _ _) S C D κ (z κ))) :
    Negligible (fun κ =>
      advantage (composeDynWord ρ π) (composeDynWord ρ φ)
        (dummyAdversary n _ _) (dynHybridSimWord S) C Z κ (z κ)) := by
  simpa only [advantage, exec_composeDynWord, exec_dynHybridSimWord] using
    negligible_advantage_composeDyn_of_isPPT dSID C hρ_q hZ_q hparty hsubParty hZ hρ hρR
      hπ hπR hφS hφSR hsingle

/-- **Exact sampled telescoping identity for `dynUniformHopEnv`:** whenever
`absorbDynHybrid C ρ Z κ z` is `b κ`-query-bounded on every auxiliary word `z` in the support of
`(draw κ).eval`, the sampled distinguishing advantage between `composeDyn ρ π` (with
`dummyAdversary`) and `composeDyn ρ φ` (with `dynHybridSim S`) equals `dyadicSize (b κ + 1)` times
the sampled single-session advantage of `dynUniformHopEnv`. -/
theorem advantage_sampled_composeDyn_eq_dyadicSize_mul
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁) (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (b : ℕ → ℕ) (draw : Computational.Sampler) (κ : ℕ)
    (hb : ∀ z ∈ (draw κ).eval.support,
      OracleComp.IsQueryBounded (absorbDynHybrid C ρ Z κ z) (b κ)) :
    Game.advantage
        (Computational.sampled (exec (composeDyn ρ π) (dummyAdversary n _ _) C Z) draw κ)
        (Computational.sampled (exec (composeDyn ρ φ) (dynHybridSim S) C Z) draw κ) =
      (Probability.dyadicSize (b κ + 1) : ℝ≥0) *
        Game.advantage
          (Computational.sampled
            (exec π (dummyAdversary n _ _) C (dynUniformHopEnv C ρ π φ S Z b)) draw κ)
          (Computational.sampled
            (exec φ S C (dynUniformHopEnv C ρ π φ S Z b)) draw κ) := by
  let R := corruptRouter C (π κ C)
  let I := execMachine φ S κ C
  let D (z : List Bool) := (SSP.allocMachine SID (b κ) _).link (absorbDynHybrid C ρ Z κ z)
  let fam (k : ℕ) := Game.hybridFamily (fun _ : Fin (b κ + 1) => R) (fun _ => I) k
  let H (k : ℕ) : Game := (draw κ).eval.bind fun z => ((SSP.parFin (fam k)).run (D z)).eval
  have : NeZero (Probability.dyadicSize (b κ + 1)) := ⟨(Probability.dyadicSize_pos _).ne'⟩
  have hreal : Computational.sampled (exec (composeDyn ρ π) (dummyAdversary n _ _) C Z) draw κ =
      H 0 :=
    Probability.PMF.bind_congr_on_support _ _ _ fun z hz => by
      dsimp only [fam]
      rw [Game.hybridFamily_zero, exec_composeDyn_dummy, dynSessionRouter,
        SSP.eval_run_parFinLazy_eq_parFin_alloc _ (b κ) (hb z hz)]
  have hideal : Computational.sampled (exec (composeDyn ρ φ) (dynHybridSim S) C Z) draw κ =
      H (b κ + 1) :=
    Probability.PMF.bind_congr_on_support _ _ _ fun z hz => by
      dsimp only [fam]
      rw [Game.hybridFamily_self]
      exact eval_exec_composeDyn_dynHybridSim_eq_parFin ρ φ S C Z κ z (hb z hz)
  have hmix : ∀ (M : Machine OracleSpec.empty
        (protocolSpec n SubIn SubOut (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)))
      (shift : ℕ),
      (∀ j : Fin (b κ + 1), Function.update (fam j.val) j M = fam (j.val + shift)) →
      (draw κ).eval.bind (fun z => (M.run (dynUniformHopEnv C ρ π φ S Z b κ z)).eval) =
        (PMF.uniformOfFintype (Fin (Probability.dyadicSize (b κ + 1)))).bind
          (fun i => if i.val < b κ + 1 then H (i.val + shift) else PMF.pure false) := by
    intro M shift hupd
    simp only [eval_run_dynUniformHopEnv_eq, ProbComp.eval_sampleDyadicIndex, PMF.bind_map,
      Function.comp_def]
    pmf_swap with i
    by_cases hi : i.val < b κ + 1
    · simp only [dite_eq_left hi, ite_eq_left hi, H, dynSessionHopEnv, and_self, ite_true,
        SSP.hybridDistinguisher]
      refine congrArg (PMF.bind _) (funext fun z => ?_)
      rw [← Machine.run_comp, SSP.eval_run_hybridReduction_comp]
      exact congrArg (fun f => ((SSP.parFin f).run (D z)).eval) (hupd ⟨i.val, hi⟩)
    · simp only [dite_eq_right hi, ite_eq_right hi, PMF.bind_const]
  have hUR : Computational.sampled
      (exec π (dummyAdversary n _ _) C (dynUniformHopEnv C ρ π φ S Z b)) draw κ =
      (PMF.uniformOfFintype (Fin (Probability.dyadicSize (b κ + 1)))).bind
        (fun i => if i.val < b κ + 1 then H i.val else PMF.pure false) := by
    simp only [Computational.sampled, exec_dummyAdversary]
    simpa only [Nat.add_zero] using hmix R 0 (fun j => Game.update_hybridFamily_real _ _ j)
  have hUI : Computational.sampled
      (exec φ S C (dynUniformHopEnv C ρ π φ S Z b)) draw κ =
      (PMF.uniformOfFintype (Fin (Probability.dyadicSize (b κ + 1)))).bind
        (fun i => if i.val < b κ + 1 then H (i.val + 1) else PMF.pure false) :=
    hmix I 1 (fun j => Game.update_hybridFamily_ideal _ _ j)
  rw [hreal, hideal, hUR, hUI]
  exact Game.advantage_hybrid_average H (b κ + 1) (Probability.dyadicSize (b κ + 1))
    (Probability.lt_dyadicSize _).le

end Telescoping

/-! ### 2. Asymptotic and runtime-budget profiles -/

section Profiles

variable {SID : Type} {encSID : SID ↪ List Bool} {n : ℕ}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}

/-- Asymptotic source `Computational.Profile` for strict-PPT dynamic-SID composition: strict-PPT
adversaries satisfy `AdversaryRequestCostBounded` (on `dynOuterNetPort`, without requiring
`SteadyAdversaryAdmissible.steady`) and are polynomially call-bounded; testers carry
`Computational.AdversaryCap` and are polynomially call-bounded. -/
@[expose] noncomputable def dynComposeSource (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq₁ : WordPort NQ₁ NR₁)
    (control : WordPort AdvQ AdvR) :
    Computational.Profile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR where
  network := dynOuterNetPort dSID party net subParty nq₁
  adversary A :=
    AdversaryRequestCostBounded (dynOuterNetPort dSID party net subParty nq₁) control A ∧
      ∃ pA, A.PolyBounded pA
  tester A C Z :=
    Computational.AdversaryCap party (dynOuterNetPort dSID party net subParty nq₁) control A C Z ∧
      ∃ pZ, Z.PolyBounded pZ

/-- Asymptotic target `Computational.Profile` for strict-PPT dynamic-SID composition: strict-PPT
simulators on `dynOuterNetPort`, preserving `Computational.AdversaryCap` and tester `PolyBounded`
(without `Computational.ProtocolCap`; see `composeDyn_emulatesOn_execCut` for `Profile.execCut`
refinement when `ρ` and `φ` are globally reply-bounded). -/
@[expose] noncomputable def dynComposeTarget (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq₂ : WordPort NQ₂ NR₂)
    (control : WordPort AdvQ AdvR) :
    Computational.Profile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR :=
  ((Computational.Profile.all (dynOuterNetPort dSID party net subParty nq₂)).withAdversaryCap
    party control).andTester (fun _ _ Z => ∃ pZ, Z.PolyBounded pZ)

/-- `RuntimeBudget`-indexed concrete source profile for dynamic-SID composition at a fixed
adversary call-budget schedule `qA`, imported network-reply cap `netCap`, and execution reply-cap
floor `minCap`. It admits strict-PPT adversaries satisfying `AdversaryRequestCostBounded` (without
requiring `SteadyAdversaryAdmissible.steady`) whose `control` replies fit in `minCap κ` bits
whenever their network replies fit in `netCap κ` bits (`Machine.RepliesWithin`). The latter bound is
part of adversary eligibility because `RuntimeBudget` does not constrain the adversary. Without it,
no single `minCap` covers all adversaries over a `control` port with unbounded reply encodings. -/
@[expose] noncomputable def dynComposeRuntimeSource (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq₁ : WordPort NQ₁ NR₁)
    (control : WordPort AdvQ AdvR) (qA netCap minCap : ℕ → ℕ) :
    Computational.ConcreteProfile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime party control
    { network := dynOuterNetPort dSID party net subParty nq₁
      adversary := fun A =>
        AdversaryRequestCostBounded (dynOuterNetPort dSID party net subParty nq₁) control A ∧
          (∀ κ C, (A κ C).IsBounded (qA κ)) ∧
          Machine.RepliesWithin A
            (WordInterface.net (dynOuterNetPort dSID party net subParty nq₁))
            (WordInterface.net control) netCap minCap
      tester := fun _ _ _ => True }
    minCap

/-- `RuntimeBudget`-indexed concrete target profile for dynamic-SID composition admitting every
strict-PPT simulator on `dynOuterNetPort` above reply-cap floor `minCap`. -/
@[expose] noncomputable def dynComposeRuntimeTarget (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq₂ : WordPort NQ₂ NR₂)
    (control : WordPort AdvQ AdvR) (minCap : ℕ → ℕ) :
    Computational.ConcreteProfile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime party control
    (Computational.Profile.all (dynOuterNetPort dSID party net subParty nq₂)) minCap

/-- `dummyAdversary` is unconditionally eligible in `dynComposeSource` at control port
`dynOuterNetPort`. -/
theorem dynComposeSource_eligible_dummy (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq₁ : WordPort NQ₁ NR₁) :
    let outer := dynOuterNetPort dSID party net subParty nq₁
    (dynComposeSource dSID party net subParty nq₁ outer).Eligible outer (dummyAdversary n _ _) :=
  ⟨Adversary.isPPT_dummyAdversary n _, (steadyAdversaryAdmissible_dummy n _).requestCostBounded,
    1, dummyAdversary_polyBounded n _ _⟩

/-- Every strict-PPT, polynomially call-bounded environment is admitted by `dynComposeSource`
against `dummyAdversary` for every static corruption set `C`. -/
theorem dynComposeSource_tests_dummy (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (nq₁ : WordPort NQ₁ NR₁)
    (C : Finset (Fin n))
    {Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁))}
    {pZ : Polynomial ℕ}
    (hZ : Z.IsPPT party (dynOuterNetPort dSID party net subParty nq₁))
    (hZ_q : Z.PolyBounded pZ) :
    let outer := dynOuterNetPort dSID party net subParty nq₁
    (dynComposeSource dSID party net subParty nq₁ outer).Tests party outer
      (dummyAdversary n _ _) C Z :=
  ⟨hZ, Computational.ReplyCap.of_global Z C
      ((Machine.isReplyBounded_id
        (WordInterface.net (dynOuterNetPort dSID party net subParty nq₁))).liftRight
        (iL := WordInterface.net party)),
    pZ, hZ_q⟩

end Profiles

/-! ### 3. Explicit component reply caps -/

section ReplyCaps

variable {SID : Type} {encSID : SID ↪ List Bool} {n : ℕ}
  {In Out NetQ NetR SubIn SubOut NQ NR NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)} {nq : WordPort NQ NR}
  {nq₁ : WordPort NQ₁ NR₁} {nq₂ : WordPort NQ₂ NR₂}
  {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
  {σ : Protocol n SubIn SubOut NQ NR}
  {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
  {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
    (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}
  {ρCap subCap simCap inCap netCap minCap : ℕ → ℕ}

/-- Explicit reply cap of the corruption-routed composition `composeDyn ρ σ` on `dynOuterNetPort`,
when `ρ` replies within `ρCap κ` bits and `σ` within `subCap κ` bits: the constant `none` replies
and at most three sum bits are added. -/
@[expose] def dynComposeReplyCap (party : WordPort (Fin n × In) (Option Out))
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (ρCap subCap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  ρCap κ + subCap κ + (subParty.reply none).length + (party.reply none).length + 3

/-- Reply caps on the four input components `ρ`, `π`, `φ`, and `S` of dynamic-SID composition,
together with the two numeric inequalities placing the resulting composed network replies below
`netCap` and the composed party replies below `minCap`. No field mentions an adversary or the
composed simulator; `exists_dynComposeReplyCaps` provides polynomially bounded caps for globally
reply-bounded components. -/
structure DynComposeReplyCaps (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    (nq₁ : WordPort NQ₁ NR₁) (nq₂ : WordPort NQ₂ NR₂)
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁) (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    (ρCap subCap simCap netCap minCap : ℕ → ℕ) : Prop where
  /-- `ρ` replies within `ρCap` when its subroutine replies fit the routed subroutine cap. -/
  hybrid : Machine.RepliesWithin ρ (WordInterface.net (WordPort.dynParty dSID subParty))
    (WordInterface.protocol party net) (fun κ => subCap κ + (subParty.reply none).length + 1) ρCap
  /-- The real subroutine `π` replies within `subCap`. -/
  real : Machine.RepliesWithin π WordInterface.empty (WordInterface.protocol subParty nq₁)
    (fun _ => 0) subCap
  /-- The ideal subroutine `φ` replies within `subCap`. -/
  ideal : Machine.RepliesWithin φ WordInterface.empty (WordInterface.protocol subParty nq₂)
    (fun _ => 0) subCap
  /-- The single-session simulator `S` replies within `simCap` on composed ideal replies. -/
  sim : Machine.RepliesWithin S (WordInterface.net (WordPort.sum subParty nq₂))
    (WordInterface.net (WordPort.sum subParty nq₁))
    (dynComposeReplyCap party subParty ρCap subCap) simCap
  /-- Real and simulated network replies fit in `netCap`. -/
  net_le : ∀ κ, max (dynComposeReplyCap party subParty ρCap subCap κ) (simCap κ + 2) ≤ netCap κ
  /-- Party replies fit in `minCap`. -/
  exec_le : ∀ κ, dynComposeReplyCap party subParty ρCap subCap κ ≤ minCap κ

/-- Explicit composed reply cap: if `σ` replies within `subCap` and `ρ` replies within `ρCap` on
subroutine replies fitting the routed cap of `σ`, then the corruption-routed `composeDyn ρ σ`
replies within `dynComposeReplyCap party subParty ρCap subCap` on the outer party and network
ports. This is the numeric counterpart of `Machine.IsReplyBounded.composeDyn`. -/
theorem repliesWithin_corruptRouter_composeDyn [DecidableEq SID] (dSID : Decoder encSID)
    (hρ : Machine.RepliesWithin ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net) (fun κ => subCap κ + (subParty.reply none).length + 1)
      ρCap)
    (hσ : Machine.RepliesWithin σ WordInterface.empty (WordInterface.protocol subParty nq)
      (fun _ => 0) subCap) :
    Machine.RepliesWithin (fun κ C => corruptRouter C (composeDyn ρ σ κ C)) WordInterface.empty
      (WordInterface.protocol party (dynOuterNetPort dSID party net subParty nq)) (fun _ => 0)
      (dynComposeReplyCap party subParty ρCap subCap) := by
  let sess := WordInterface.dynSession dSID
    (WordInterface.protocol subParty (WordPort.sum subParty nq))
  have hsess : Machine.RepliesWithin (fun κ C => dynSessionRouter (SID := SID) C (σ κ C))
      WordInterface.empty sess (fun _ => 0)
      (fun κ => subCap κ + (subParty.reply none).length + 1) := fun κ C ⟨sid, e⟩ s x hx => by
    dsimp only [dynSessionRouter, SSP.parFinLazy, StateT.run] at hx
    split at hx
    · supp_cases hx with ⟨y, hy, rfl⟩
      exact hσ.routeCorrupt κ C e _ y hy
    · supp_cases hx with ⟨st, -, y, hy, rfl⟩
      exact hσ.routeCorrupt κ C e st y hy
  have hwrap : Machine.RepliesWithin (fun κ C => dynHybridWrap (NQ := RoutedNetQ n SubIn NQ)
      (NR := RoutedNetR SubOut NR) (ρ κ C)) sess
      (WordInterface.protocol party (WordPort.dynNet dSID net (WordPort.sum subParty nq)))
      (fun κ => subCap κ + (subParty.reply none).length + 1)
      (fun κ => ρCap κ + subCap κ + (subParty.reply none).length + 2) := fun κ C q => by
    have hlift : ∀ {α : Type} (prog : ProbOracleComp (dynPartySpec SID n SubIn SubOut) α) b,
        OracleComp.supportWith (sess.fittingReplies b) (liftDynParty prog) ⊆
          OracleComp.supportWith ((WordInterface.net
            (WordPort.dynParty dSID subParty)).fittingReplies b) prog := fun prog b x hx =>
      mem_supportWith_fittingReplies_of_interpret (fun c r hr => by
        rwa [ProbOracleComp.supportWith_query] at hr) hx
    rcases q with qp | nq | ⟨sid, sq⟩ <;> intro s x hx
    · refine (hρ κ C (.inl qp) s x (hlift _ _ hx)).trans ?_
      dsimp only
      omega
    · have hx := hlift ((Sum.inl <$> (ρ κ C).handle (.inr nq)).run s) _ hx
      have hrun := StateT.run_map (Sum.inl (β := RoutedNetR SubOut NR)) ((ρ κ C).handle (.inr nq)) s
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp (hrun ▸ hx)
      refine (Nat.succ_le_succ (hρ κ C (.inr nq) s y hy)).trans ?_
      dsimp only
      omega
    · obtain ⟨r, hr, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp (by exact hx)
      rw [OracleComp.eq_of_mem_supportWith_pure hy]
      obtain ⟨r, hr', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      rw [ProbOracleComp.supportWith_query] at hr'
      refine (Nat.succ_le_succ hr').trans ?_
      dsimp only
      omega
  exact fun κ C q s x hx => ((hwrap.comp hsess).routeCorrupt κ C q s x hx).trans (by
    dsimp only [dynComposeReplyCap]
    omega)

/-- Explicit reply cap for `dynHybridSimWord S`: forwarded replies stay within the imported cap
`inCap`, and per-session simulator replies gain two sum bits over the cap `simCap` of `S`. The
hypothesis `hin` covers the constant default replies for ill-typed answers. This is the numeric
counterpart of `Machine.IsReplyBounded.dynHybridSimWord`. -/
theorem repliesWithin_dynHybridSimWord [DecidableEq SID] (dSID : Decoder encSID)
    (hS : Machine.RepliesWithin S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)) inCap simCap)
    (hin : ∀ κ, (party.reply none).length + (subParty.reply none).length + 1 ≤ inCap κ) :
    Machine.RepliesWithin
      (dynHybridSimWord (SID := SID) (In := In) (Out := Out) (NetQ := NetQ) (NetR := NetR) S)
      (WordInterface.net (dynOuterNetPort dSID party net subParty nq₂))
      (WordInterface.net (dynOuterNetPort dSID party net subParty nq₁)) inCap
      (fun κ => max (inCap κ) (simCap κ + 2)) := fun κ C q s x hx => by
  have hle : ∀ {q : RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))}
      {y : RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁) × List (SID × (S κ C).State)},
      y ∈ OracleComp.supportWith ((WordInterface.net
        (dynOuterNetPort dSID party net subParty nq₂)).fittingReplies (inCap κ))
        (outerReply <$> ProbOracleComp.query (spec := netSpec
          (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)))
          (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₂))) q >>= fun r => pure (r, s)) →
      ((dynOuterNetPort dSID party net subParty nq₁).reply y.1).length ≤ inCap κ :=
    fun hy => by
      supp_cases hy [ProbOracleComp.supportWith_query] with ⟨_, ⟨r, hr', rfl⟩, rfl⟩
      rcases r with o | r | r
      · exact hr'
      · exact hr'
      · have hnone : (false :: party.reply none).length ≤
            (party.reply none).length + (subParty.reply none).length + 1 := by simp
        exact hnone.trans (hin κ)
  rcases q with p | oq | ⟨sid, sq⟩
  · exact (hle hx).trans (le_max_left _ _)
  · exact (hle hx).trans (le_max_left _ _)
  · have hnone : ((WordPort.sum subParty nq₂).reply (.inl none)).length ≤
        (party.reply none).length + (subParty.reply none).length + 1 := by
      change (false :: subParty.reply none).length ≤ _
      simp
    have hstep : ∀ st, x ∈ OracleComp.supportWith ((WordInterface.net
        (dynOuterNetPort dSID party net subParty nq₂)).fittingReplies (inCap κ))
        (liftDynSubNet sid ((fun x => (Sum.inr (Sum.inr x.1),
          Cslib.ForMathlib.List.upsertAssoc sid x.2 s)) <$> ((S κ C).handle sq).run st)) →
        ((dynOuterNetPort dSID party net subParty nq₁).reply x.1).length ≤ simCap κ + 2 :=
      fun st hy => by
        have hy := mem_supportWith_fittingReplies_of_interpret
          (iI := WordInterface.net (WordPort.sum subParty nq₂)) (b := inCap κ) (fun q r hr => by
            obtain ⟨r, hr', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
            rw [ProbOracleComp.supportWith_query] at hr'
            rcases r with o | r | r
            · exact le_trans hnone (hin κ)
            · exact le_trans hnone (hin κ)
            · exact (Nat.le_add_right _ 2).trans hr') hy
        obtain ⟨y, hy', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
        exact Nat.add_le_add_right (hS κ C sq st y hy') 2
    dsimp only [dynHybridSimWord, dynHybridSimWordMachine, StateT.run] at hx
    split at hx <;>
      obtain ⟨st, _, hy⟩ := OracleComp.mem_supportWith_bind_iff.mp hx <;>
      exact (hstep st hy).trans (le_max_right _ _)

/-- Execution-boundary reply bounds of both the real execution of `composeDyn ρ π` and the ideal
execution of `composeDyn ρ φ`, derived from the component caps `DynComposeReplyCaps` and the
exported-reply cap of the adversary `A` alone. -/
theorem DynComposeReplyCaps.execReplyBoundedOn [DecidableEq SID] {dSID : Decoder encSID}
    {control : WordPort AdvQ AdvR}
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    (h : DynComposeReplyCaps dSID party net subParty nq₁ nq₂ ρ π φ S ρCap subCap simCap netCap
      minCap)
    (hA : Machine.RepliesWithin A
      (WordInterface.net (dynOuterNetPort dSID party net subParty nq₁))
      (WordInterface.net control) netCap minCap) (κ : ℕ) (C : Finset (Fin n)) :
    Computational.ExecReplyBoundedOn party control (composeDyn ρ π) A κ C (minCap κ) ∧
      Computational.ExecReplyBoundedOn party control (composeDyn ρ φ)
        (compSim (dynHybridSimWord S) A) κ C (minCap κ) := by
  have hsim := (repliesWithin_dynHybridSimWord (party := party) (net := net) dSID h.sim
    (fun κ => by
      dsimp only [dynComposeReplyCap]
      omega)).mono h.net_le
  exact ⟨Computational.execReplyBoundedOn_of_repliesWithin
      ((repliesWithin_corruptRouter_composeDyn dSID h.hybrid h.real).mono fun κ =>
        le_min ((le_max_left _ _).trans (h.net_le κ)) (h.exec_le κ)) hA κ C,
    Computational.execReplyBoundedOn_of_repliesWithin
      ((repliesWithin_corruptRouter_composeDyn dSID h.hybrid h.ideal).mono fun κ =>
        le_min le_rfl (h.exec_le κ)) (hA.comp hsim) κ C⟩

/-- Globally reply-bounded components admit `DynComposeReplyCaps` at every pair of schedules
`netCap`, `minCap` above one polynomially bounded floor. -/
theorem exists_dynComposeReplyCaps (dSID : Decoder encSID)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
    (hφR : Machine.IsReplyBounded φ WordInterface.empty (WordInterface.protocol subParty nq₂))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁))) :
    ∃ ρCap subCap simCap floor : ℕ → ℕ, PolynomiallyBounded floor ∧
      ∀ netCap minCap : ℕ → ℕ, (∀ κ, floor κ ≤ netCap κ) → (∀ κ, floor κ ≤ minCap κ) →
        DynComposeReplyCaps dSID party net subParty nq₁ nq₂ ρ π φ S ρCap subCap simCap netCap
          minCap := by
  obtain ⟨f₁, hf₁, h₁⟩ := hπR.exists_repliesWithin (.const 0)
  obtain ⟨f₂, hf₂, h₂⟩ := hφR.exists_repliesWithin (.const 0)
  obtain ⟨g, hg, hρ⟩ := hρR.exists_repliesWithin
    (((hf₁.add hf₂).add (.const (subParty.reply none).length)).add (.const 1))
  have hcap : PolynomiallyBounded (dynComposeReplyCap party subParty g fun κ => f₁ κ + f₂ κ) := by
    unfold dynComposeReplyCap
    fun_prop
  obtain ⟨t, ht, hS⟩ := hSR.exists_repliesWithin hcap
  refine ⟨g, fun κ => f₁ κ + f₂ κ, t,
    fun κ => dynComposeReplyCap party subParty g (fun κ => f₁ κ + f₂ κ) κ + (t κ + 2),
    hcap.add (ht.add (.const 2)), fun netCap minCap hnet hmin => ⟨hρ,
      h₁.mono fun _ => Nat.le_add_right _ _, h₂.mono fun _ => Nat.le_add_left _ _, hS,
      fun κ => (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans (hnet κ),
      fun κ => (Nat.le_add_right _ _).trans (hmin κ)⟩⟩

end ReplyCaps

/-! ### 4. Concrete dynamic-SID composition (`ConcreteWitness` / `ConcreteEmulates`) -/

section Concrete

variable {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} {n : ℕ}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
  {nq₁ : WordPort NQ₁ NR₁} {nq₂ : WordPort NQ₂ NR₂} {control : WordPort AdvQ AdvR}
  {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
  {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
  {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
    (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}

/-- Machine-polymorphic concrete dynamic-SID composition witness (mirroring
`Computational.concreteOneChildWitness`): lifts a designated single-session dummy witness
`(S, Φ_child, ε_child)` to `composeDyn ρ π` vs `composeDyn ρ φ` with simulator
`compSim (dynHybridSimWord S) A` and error
`fun κ r => (dyadicSize (b κ r + 1) : ℝ≥0) * ε_child κ (Φ_absorb κ r)`. Four certificates are
supplied by the caller: `hsim` (target eligibility of the composed simulator), `hb` (query bound
`b κ r` on the absorbed hybrid environment), `habsorb` (child admission of `dynUniformHopEnv`), and
`hcarry` (target admission of the original test from child ideal admission). The `RuntimeBudget`
and asymptotic theorems below are stated from component hypotheses instead. -/
theorem composeDyn_concreteWitness {Res₁ Res₂ ResChild₁ ResChild₂ : Type*}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁) (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    {p : Computational.ConcreteProfile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR Res₁}
    {t : Computational.ConcreteProfile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR Res₂}
    {px : Computational.ConcreteProfile n SubIn SubOut NQ₁ NR₁
      (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) ResChild₁}
    {pf : Computational.ConcreteProfile n SubIn SubOut NQ₂ NR₂
      (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) ResChild₂}
    {Φ_child : ℕ → ResChild₁ → ResChild₂} {ε_child : ℕ → ResChild₁ → ℝ≥0}
    (child : Computational.ConcreteWitness px pf π φ (dummyAdversary n _ _) S Φ_child ε_child)
    (A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR)
    (b : ℕ → Res₁ → ℕ) (Φ_absorb : ℕ → Res₁ → ResChild₁) (Φ_out : ℕ → Res₁ → Res₂)
    (hsim : t.adversary (compSim (dynHybridSimWord S) A))
    (hb : ∀ κ r C Z draw, p.tester κ r A C Z draw →
      ∀ z ∈ (draw κ).eval.support,
        OracleComp.IsQueryBounded (absorbDynHybrid C ρ (absorbAdversary C A Z) κ z) (b κ r))
    (habsorb : ∀ κ r C Z draw, p.tester κ r A C Z draw →
      px.tester κ (Φ_absorb κ r) (dummyAdversary n _ _) C
        (dynUniformHopEnv C ρ π φ S (absorbAdversary C A Z) (fun κ' => b κ' r)) draw)
    (hcarry : ∀ κ r C Z draw, p.tester κ r A C Z draw →
      pf.tester κ (Φ_child κ (Φ_absorb κ r)) S C
        (dynUniformHopEnv C ρ π φ S (absorbAdversary C A Z) (fun κ' => b κ' r)) draw →
      t.tester κ (Φ_out κ r) (compSim (dynHybridSimWord S) A) C Z draw) :
    Computational.ConcreteWitness p t (composeDyn ρ π) (composeDyn ρ φ)
      A (compSim (dynHybridSimWord S) A) Φ_out
      (fun κ r => (Probability.dyadicSize (b κ r + 1) : ℝ≥0) * ε_child κ (Φ_absorb κ r)) := by
  refine ⟨hsim, fun κ r C Z draw h =>
      hcarry κ r C Z draw h (child.carry κ (Φ_absorb κ r) C _ draw (habsorb κ r C Z draw h)),
    fun κ r C Z draw h => ?_⟩
  have hL : Computational.sampled (exec (composeDyn ρ π) A C Z) draw κ =
      Computational.sampled
        (exec (composeDyn ρ π) (dummyAdversary n _ _) C (absorbAdversary C A Z)) draw κ :=
    congrArg (PMF.bind _) (funext fun z => by rw [exec_eq_exec_dummy])
  have hR : Computational.sampled (exec (composeDyn ρ φ) (compSim (dynHybridSimWord S) A) C Z)
      draw κ =
      Computational.sampled
        (exec (composeDyn ρ φ) (dynHybridSim S) C (absorbAdversary C A Z)) draw κ := by
    simp only [Computational.sampled, exec_compSim, exec_dynHybridSimWord]
  rw [hL, hR, advantage_sampled_composeDyn_eq_dyadicSize_mul ρ π φ S C (absorbAdversary C A Z)
    (fun κ' => b κ' r) draw κ (hb κ r C Z draw h)]
  exact mul_le_mul_of_nonneg_left
    (child.bound κ (Φ_absorb κ r) C _ draw (habsorb κ r C Z draw h)) zero_le

/-- Machine-polymorphic concrete dynamic-SID emulation lifting a single-session dummy witness
`(S, Φ_child, ε_child)` to `Computational.ConcreteEmulates` for `composeDyn ρ π` vs
`composeDyn ρ φ` across all `p`-admitted adversaries. As in `composeDyn_concreteWitness`, the
certificates `hsim`, `hb`, `habsorb`, and `hcarry` are supplied by the caller, here uniformly in
the `p`-admitted adversary. -/
theorem composeDyn_concreteEmulates {Res₁ Res₂ ResChild₁ ResChild₂ : Type*}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁) (φ : Protocol n SubIn SubOut NQ₂ NR₂)
    (S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
      (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂))
    {p : Computational.ConcreteProfile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR Res₁}
    {t : Computational.ConcreteProfile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR Res₂}
    {px : Computational.ConcreteProfile n SubIn SubOut NQ₁ NR₁
      (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) ResChild₁}
    {pf : Computational.ConcreteProfile n SubIn SubOut NQ₂ NR₂
      (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁) ResChild₂}
    {Φ_child : ℕ → ResChild₁ → ResChild₂} {ε_child : ℕ → ResChild₁ → ℝ≥0}
    (child : Computational.ConcreteWitness px pf π φ (dummyAdversary n _ _) S Φ_child ε_child)
    (b : ℕ → Res₁ → ℕ) (Φ_absorb : ℕ → Res₁ → ResChild₁) (Φ_out : ℕ → Res₁ → Res₂)
    (hsim : ∀ A, p.adversary A → t.adversary (compSim (dynHybridSimWord S) A))
    (hb : ∀ A, p.adversary A → ∀ κ r C Z draw, p.tester κ r A C Z draw →
      ∀ z ∈ (draw κ).eval.support,
        OracleComp.IsQueryBounded (absorbDynHybrid C ρ (absorbAdversary C A Z) κ z) (b κ r))
    (habsorb : ∀ A, p.adversary A → ∀ κ r C Z draw, p.tester κ r A C Z draw →
      px.tester κ (Φ_absorb κ r) (dummyAdversary n _ _) C
        (dynUniformHopEnv C ρ π φ S (absorbAdversary C A Z) (fun κ' => b κ' r)) draw)
    (hcarry : ∀ A, p.adversary A → ∀ κ r C Z draw, p.tester κ r A C Z draw →
      pf.tester κ (Φ_child κ (Φ_absorb κ r)) S C
        (dynUniformHopEnv C ρ π φ S (absorbAdversary C A Z) (fun κ' => b κ' r)) draw →
      t.tester κ (Φ_out κ r) (compSim (dynHybridSimWord S) A) C Z draw) :
    Computational.ConcreteEmulates p t (composeDyn ρ π) (composeDyn ρ φ) Φ_out
      (fun κ r => (Probability.dyadicSize (b κ r + 1) : ℝ≥0) * ε_child κ (Φ_absorb κ r)) :=
  fun A hA => ⟨compSim (dynHybridSimWord S) A,
    composeDyn_concreteWitness ρ π φ S child A b Φ_absorb Φ_out
      (hsim A hA) (hb A hA) (habsorb A hA) (hcarry A hA)⟩

private theorem advantage_composeDyn_le_of_uniform
    {ε : ℕ → ℝ≥0}
    (hstat : ∀ C D κ z, advantage π φ (dummyAdversary n _ _) S C D κ z ≤ ε κ)
    (C : Finset (Fin n))
    (Z : Environment n In Out
      (RoutedNetQ n In (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)))
      (RoutedNetR Out (NetR ⊕ RoutedNetR SubOut NR₁)))
    (κ b : ℕ) (z : List Bool)
    (hb : OracleComp.IsQueryBounded (absorbDynHybrid C ρ Z κ z) b) :
    advantage (composeDyn ρ π) (composeDyn ρ φ) (dummyAdversary n _ _) (dynHybridSim S) C Z κ z ≤
      ((b + 1 : ℕ) : ℝ≥0) * ε κ := by
  refine (advantage_composeDyn_le_sum ρ π φ S C Z κ z hb).trans ?_
  calc ∑ j : Fin (b + 1),
        advantage π φ (dummyAdversary n _ _) S C (dynSessionHopEnv C ρ π φ S Z κ z b j) κ z
      ≤ ∑ _j : Fin (b + 1), ε κ := Finset.sum_le_sum fun _ _ => hstat C _ κ z
    _ = ((b + 1 : ℕ) : ℝ≥0) * ε κ := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem concreteWitness_runtime_of_ind
    (dSID : Decoder encSID)
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    {qA ρCap subCap simCap netCap minCap₁ minCap₂ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hA : (dynComposeRuntimeSource dSID party net subParty nq₁ control qA netCap
      minCap₁).adversary A)
    (hcaps : DynComposeReplyCaps dSID party net subParty nq₁ nq₂ ρ π φ S ρCap subCap simCap netCap
      minCap₁)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (hInd : Game.IndistinguishableWithin (ucGame (composeDyn ρ π) A)
      (ucGame (composeDyn ρ φ) (compSim (dynHybridSim S) A)) ucWithinCalls ε) :
    Computational.ConcreteWitness
      (dynComposeRuntimeSource dSID party net subParty nq₁ control qA netCap minCap₁)
      (dynComposeRuntimeTarget dSID party net subParty nq₂ control minCap₂)
      (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSimWord S) A)
      (fun _ b => b) (fun κ b => ε κ (2 * b.env.steps)) := by
  have hIndW : Game.IndistinguishableWithin (ucGame (composeDyn ρ π) A)
      (ucGame (composeDyn ρ φ) (compSim (dynHybridSimWord S) A)) ucWithinCalls ε := by
    intro κ qZ test htest
    simpa only [ucGame, exec_compSim_dynHybridSimWord] using hInd κ qZ test htest
  exact Computational.ConcreteWitness.of_ucWithinCalls_runtime hIndW
    ⟨isPPT_compSim_dynHybridSimWord dSID party net hS hSR hA.1 hA.2.1, trivial⟩
    (fun κ _ _ _ _ _ hcap _ => ⟨trivial, (hmin κ).trans hcap⟩)
    (fun κ C _ _ => (hcaps.execReplyBoundedOn hA.2.2.2 κ C).1)
    (fun κ C _ _ => (hcaps.execReplyBoundedOn hA.2.2.2 κ C).2)

/-- `RuntimeBudget` concrete dynamic-SID composition witness from a call-bounded `ucWithinCalls`
single-session dummy bound, certifying strict PPT of `compSim (dynHybridSimWord S) A`. Both
execution reply bounds are derived from the component caps `hcaps` and the exported-reply cap of
`A` in `dynComposeRuntimeSource`. -/
theorem composeDyn_concreteWitness_runtime
    (dSID : Decoder encSID)
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    {qρ qπ qφ qS qA ρCap subCap simCap netCap minCap₁ minCap₂ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hπ : ∀ κ C, (π κ C).IsBounded (qπ κ))
    (hφ : ∀ κ C, (φ κ C).IsBounded (qφ κ)) (hS_q : ∀ κ C, (S κ C).IsBounded (qS κ))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hA : (dynComposeRuntimeSource dSID party net subParty nq₁ control qA netCap
      minCap₁).adversary A)
    (hcaps : DynComposeReplyCaps dSID party net subParty nq₁ nq₂ ρ π φ S ρCap subCap simCap netCap
      minCap₁)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (hsingle : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S) ucWithinCalls ε) :
    Computational.ConcreteWitness
      (dynComposeRuntimeSource dSID party net subParty nq₁ control qA netCap minCap₁)
      (dynComposeRuntimeTarget dSID party net subParty nq₂ control minCap₂)
      (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSimWord S) A)
      (fun _ b => b)
      (fun κ b =>
        let r := ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ)
        ((r + 1 : ℕ) : ℝ≥0) * ε κ (dynSessionHopBound r (qπ κ) (qφ κ) (qS κ))) :=
  concreteWitness_runtime_of_ind dSID hS hSR hA hcaps hmin
    (indistinguishableWithin_composeDyn A hρ hπ hφ hS_q hA.2.2.1 hsingle)

/-- `RuntimeBudget` concrete dynamic-SID emulation from a call-bounded `ucWithinCalls`
single-session dummy bound, with strict-PPT simulators `compSim (dynHybridSimWord S) A`. Reply
lengths are controlled by the component caps `hcaps` and by the adversary clause of
`dynComposeRuntimeSource`, so the statement covers `control` ports with infinite `AdvR`. -/
theorem composeDyn_concreteEmulates_runtime
    (dSID : Decoder encSID)
    {qρ qπ qφ qS qA ρCap subCap simCap netCap minCap₁ minCap₂ : ℕ → ℕ} {ε : ℕ → ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ)) (hπ : ∀ κ C, (π κ C).IsBounded (qπ κ))
    (hφ : ∀ κ C, (φ κ C).IsBounded (qφ κ)) (hS_q : ∀ κ C, (S κ C).IsBounded (qS κ))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hcaps : DynComposeReplyCaps dSID party net subParty nq₁ nq₂ ρ π φ S ρCap subCap simCap netCap
      minCap₁)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (hsingle : Game.IndistinguishableWithin (ucDummyGame π) (ucGame φ S) ucWithinCalls ε) :
    Computational.ConcreteEmulates
      (dynComposeRuntimeSource dSID party net subParty nq₁ control qA netCap minCap₁)
      (dynComposeRuntimeTarget dSID party net subParty nq₂ control minCap₂)
      (composeDyn ρ π) (composeDyn ρ φ) (fun _ b => b)
      (fun κ b =>
        let r := ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ)
        ((r + 1 : ℕ) : ℝ≥0) * ε κ (dynSessionHopBound r (qπ κ) (qφ κ) (qS κ))) :=
  fun A hA => ⟨compSim (dynHybridSimWord S) A,
    composeDyn_concreteWitness_runtime dSID hρ hπ hφ hS_q hS hSR hA hcaps hmin hsingle⟩

/-- `RuntimeBudget` concrete dynamic-SID composition witness from an unconditional (uniform
statistical) single-session advantage bound `ε κ`, needing no call-budget schedules on `π`, `φ`, or
`S`. Execution reply bounds are derived from `hcaps` and the exported-reply cap of `A`. -/
theorem composeDyn_concreteWitness_runtime_of_uniform
    (dSID : Decoder encSID)
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    {qρ qA ρCap subCap simCap netCap minCap₁ minCap₂ : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hA : (dynComposeRuntimeSource dSID party net subParty nq₁ control qA netCap
      minCap₁).adversary A)
    (hcaps : DynComposeReplyCaps dSID party net subParty nq₁ nq₂ ρ π φ S ρCap subCap simCap netCap
      minCap₁)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (hstat : ∀ C D κ z, advantage π φ (dummyAdversary n _ _) S C D κ z ≤ ε κ) :
    Computational.ConcreteWitness
      (dynComposeRuntimeSource dSID party net subParty nq₁ control qA netCap minCap₁)
      (dynComposeRuntimeTarget dSID party net subParty nq₂ control minCap₂)
      (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSimWord S) A)
      (fun _ b => b)
      (fun κ b =>
        ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ) + 1 : ℕ) : ℝ≥0) * ε κ) := by
  have hDum : Game.IndistinguishableWithin (ucDummyGame (composeDyn ρ π))
      (ucGame (composeDyn ρ φ) (dynHybridSim S)) ucWithinCalls
      (fun κ qZ => ((ucAbsorbBound qZ (qρ κ) + 1 : ℕ) : ℝ≥0) * ε κ) := fun κ qZ test hZ =>
    advantage_composeDyn_le_of_uniform hstat test.corrupted test.env κ
      (ucAbsorbBound qZ (qρ κ)) test.aux
      (isQueryBounded_absorbDynHybrid_concrete test.corrupted (hρ κ test.corrupted) hZ)
  exact concreteWitness_runtime_of_ind dSID hS hSR hA hcaps hmin
    (compSim_indistinguishableWithin_of_dummy hDum A hA.2.2.1)

/-- `RuntimeBudget` concrete dynamic-SID emulation from an unconditional (uniform statistical)
single-session advantage bound `ε κ`, needing no call-budget schedules on `π`, `φ`, or `S`.
Execution reply bounds are derived from `hcaps` and the adversary clause of
`dynComposeRuntimeSource`, so `AdvR` may be infinite. -/
theorem composeDyn_concreteEmulates_runtime_of_uniform
    (dSID : Decoder encSID)
    {qρ qA ρCap subCap simCap netCap minCap₁ minCap₂ : ℕ → ℕ} {ε : ℕ → ℝ≥0}
    (hρ : ∀ κ C, (ρ κ C).IsBounded (qρ κ))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hcaps : DynComposeReplyCaps dSID party net subParty nq₁ nq₂ ρ π φ S ρCap subCap simCap netCap
      minCap₁)
    (hmin : ∀ κ, minCap₂ κ ≤ minCap₁ κ)
    (hstat : ∀ C D κ z, advantage π φ (dummyAdversary n _ _) S C D κ z ≤ ε κ) :
    Computational.ConcreteEmulates
      (dynComposeRuntimeSource dSID party net subParty nq₁ control qA netCap minCap₁)
      (dynComposeRuntimeTarget dSID party net subParty nq₂ control minCap₂)
      (composeDyn ρ π) (composeDyn ρ φ) (fun _ b => b)
      (fun κ b =>
        ((ucAbsorbBound (ucAbsorbBound (2 * b.env.steps) (qA κ)) (qρ κ) + 1 : ℕ) : ℝ≥0) * ε κ) :=
  fun A hA => ⟨compSim (dynHybridSimWord S) A,
    composeDyn_concreteWitness_runtime_of_uniform dSID hρ hS hSR hA hcaps hmin hstat⟩

end Concrete

/-! ### 5. Asymptotic strict-PPT dynamic-SID composition (`Witness` / `EmulatesOn`) -/

section Asymptotic

variable {SID : Type} [DecidableEq SID] {encSID : SID ↪ List Bool} {n : ℕ}
  {In Out NetQ NetR SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ AdvQ AdvR : Type}
  {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
  {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
  {nq₁ : WordPort NQ₁ NR₁} {nq₂ : WordPort NQ₂ NR₂} {control : WordPort AdvQ AdvR}
  {ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut}
  {π : Protocol n SubIn SubOut NQ₁ NR₁} {φ : Protocol n SubIn SubOut NQ₂ NR₂}
  {S : Adversary n (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)
    (RoutedNetQ n SubIn NQ₂) (RoutedNetR SubOut NR₂)}

private theorem lift_dummyWitness_dyn
    (dSID : Decoder encSID)
    {X : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁)}
    {F : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂)}
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hdum : Computational.Witness party (dynOuterNetPort dSID party net subParty nq₁)
      (dynComposeSource dSID party net subParty nq₁
        (dynOuterNetPort dSID party net subParty nq₁))
      (dynComposeTarget dSID party net subParty nq₂
        (dynOuterNetPort dSID party net subParty nq₁))
      X F (dummyAdversary n _ _) (dynHybridSimWord S))
    (hA : (dynComposeSource dSID party net subParty nq₁ control).Eligible control A) :
    Computational.Witness party control
      (dynComposeSource dSID party net subParty nq₁ control)
      (dynComposeTarget dSID party net subParty nq₂ control)
      X F A (compSim (dynHybridSimWord S) A) := by
  rcases hA with ⟨hAppt, hAcost, pA, hAq⟩
  refine hdum.of_dummy
    ⟨isPPT_compSim_dynHybridSimWord dSID party net hS hSR hAppt hAcost, trivial⟩
    (fun C Z ⟨hZ, hcapA, pZ, hZq⟩ =>
      dynComposeSource_tests_dummy dSID party net subParty nq₁ C
        (hZ.absorbAdversary_of_reachable hAppt C hcapA)
        (absorbAdversary_polyBounded C hAq hZq))
    (fun C Z ⟨hZ, hcapA, hpZ⟩ _ =>
      ⟨hZ, ⟨trivial, Computational.adversaryCap_compSim (hSR.dynHybridSimWord dSID party net)
        hcapA⟩, hpZ⟩)

/-- Designated strict-PPT dummy-adversary `Computational.Witness` for `composeDyn ρ π` emulating
`composeDyn ρ φ` via `dynHybridSimWord S`, combining `Environment.IsPPT.dynUniformHopEnv`,
`advantage_sampled_composeDyn_eq_dyadicSize_mul`, `Adversary.IsPPT.dynHybridSimWord`, and
`Machine.IsReplyBounded.dynHybridSimWord`. -/
theorem composeDyn_dummyWitness (dSID : Decoder encSID)
    {pρ : Polynomial ℕ} (hρ_q : ρ.PolyBounded pρ)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT dSID party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hπ : π.IsPPT subParty nq₁)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hφS : ∀ C, SSP.Package.IsPPT (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hφSR : ∀ C, SSP.Package.IsReplyBounded (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hsingle : ∀ C (D : Environment n SubIn SubOut
        (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)),
      D.IsPPT subParty (WordPort.sum subParty nq₁) →
      Computational.Close (exec π (dummyAdversary n _ _) C D) (exec φ S C D)) :
    let outer₁ := dynOuterNetPort dSID party net subParty nq₁
    Computational.Witness party outer₁
      (dynComposeSource dSID party net subParty nq₁ outer₁)
      (dynComposeTarget dSID party net subParty nq₂ outer₁)
      (composeDyn ρ π) (composeDyn ρ φ) (dummyAdversary n _ _) (dynHybridSimWord S) := by
  refine ⟨⟨hS.dynHybridSimWord dSID party net, trivial⟩,
    fun C Z ⟨hZ, _, hpZ⟩ =>
      ⟨hZ, ⟨trivial, Computational.ReplyCap.of_global Z C
        ((hSR.dynHybridSimWord dSID party net).liftRight (iL := WordInterface.net party))⟩, hpZ⟩,
    fun C Z ⟨hZ, _, pZ, hZ_q⟩ draw hdraw => ?_⟩
  let b : ℕ → ℕ := fun κ => (absorbPoly pZ pρ).eval κ
  have hb : ComputableInPolyTime b encUnary encUnary :=
    ComputableInPolyTime.unary_eval (absorbPoly pZ pρ)
  have hneg := hsingle C _
    (hZ.dynUniformHopEnv dSID C hb hparty hsubParty hρ hρR hπ hπR (hφS C) (hφSR C)) draw hdraw
  negligible using fun κ => by
    simp only [Computational.sampled, exec_dynHybridSimWord]
    exact le_of_eq (advantage_sampled_composeDyn_eq_dyadicSize_mul ρ π φ S C Z b draw κ
      fun z _ => absorbDynHybrid_polyBounded C hρ_q hZ_q κ z)

/-- Designated strict-PPT general-adversary `Computational.Witness` for `composeDyn ρ π` emulating
`composeDyn ρ φ` via `compSim (dynHybridSimWord S) A`. -/
theorem composeDyn_witness (dSID : Decoder encSID)
    {A : ExecAdversary n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁))
      (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    {pρ : Polynomial ℕ} (hρ_q : ρ.PolyBounded pρ)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT dSID party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hπ : π.IsPPT subParty nq₁)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hφS : ∀ C, SSP.Package.IsPPT (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hφSR : ∀ C, SSP.Package.IsReplyBounded (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hsingle : ∀ C (D : Environment n SubIn SubOut
        (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)),
      D.IsPPT subParty (WordPort.sum subParty nq₁) →
      Computational.Close (exec π (dummyAdversary n _ _) C D) (exec φ S C D))
    (hA : (dynComposeSource dSID party net subParty nq₁ control).Eligible control A) :
    Computational.Witness party control
      (dynComposeSource dSID party net subParty nq₁ control)
      (dynComposeTarget dSID party net subParty nq₂ control)
      (composeDyn ρ π) (composeDyn ρ φ) A (compSim (dynHybridSimWord S) A) :=
  lift_dummyWitness_dyn dSID hS hSR
    (composeDyn_dummyWitness dSID hρ_q hparty hsubParty hρ hρR hπ hπR hS hSR hφS hφSR hsingle) hA

/-- **End-to-end strict-PPT dynamic-SID composition (`Computational.EmulatesOn`):** in the
pull-based, fixed-party, depth-1 dynamic-SID, static-corruption, uniform strict-PPT word model,
if `π` is computationally indistinguishable from `(φ, S)` against every strict-PPT single-session
environment (with `S` strict PPT and reply-bounded), then `composeDyn ρ π` emulates
`composeDyn ρ φ` from `dynComposeSource` to `dynComposeTarget`.

Further hypotheses: `ρ` is polynomially call-bounded (`hρ_q`), strict PPT (`hρ`), and reply-bounded
(`hρR`); `π` is strict PPT (`hπ`) and reply-bounded (`hπR`); every single-session ideal execution
`execMachine φ S · C` is strict PPT (`hφS`) and reply-bounded (`hφSR`); and party indices are
polynomial-time decodable on both party ports (`hparty`, `hsubParty`). Adversaries are restricted by
`dynComposeSource` to `AdversaryRequestCostBounded` ones with a polynomial call budget. -/
theorem composeDyn_emulatesOn (dSID : Decoder encSID)
    (control : WordPort AdvQ AdvR)
    {pρ : Polynomial ℕ} (hρ_q : ρ.PolyBounded pρ)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT dSID party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hπ : π.IsPPT subParty nq₁)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hφS : ∀ C, SSP.Package.IsPPT (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hφSR : ∀ C, SSP.Package.IsReplyBounded (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hsingle : ∀ C (D : Environment n SubIn SubOut
        (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)),
      D.IsPPT subParty (WordPort.sum subParty nq₁) →
      Computational.Close (exec π (dummyAdversary n _ _) C D) (exec φ S C D)) :
    Computational.EmulatesOn party control
      (dynComposeSource dSID party net subParty nq₁ control)
      (dynComposeTarget dSID party net subParty nq₂ control)
      (composeDyn ρ π) (composeDyn ρ φ) :=
  fun A hA => ⟨compSim (dynHybridSimWord S) A,
    composeDyn_witness dSID hρ_q hparty hsubParty hρ hρR hπ hπR hS hSR hφS hφSR hsingle hA⟩

/-- **Uniform-statistical strict-PPT dynamic-SID composition (`Computational.EmulatesOn`):** when
`(π, φ, S)` satisfies an unconditional negligible single-session advantage bound `ε κ` (with `S`
strict PPT and reply-bounded and `ρ` polynomially call-bounded), `composeDyn ρ π` emulates
`composeDyn ρ φ` from `dynComposeSource` to `dynComposeTarget` without requiring `π`/`φ`/`S` call
bounds or a global `IsReplyBounded` certificate on `execMachine φ S · C`. -/
theorem composeDyn_emulatesOn_of_uniform (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (control : WordPort AdvQ AdvR)
    {pρ : Polynomial ℕ} {ε : ℕ → ℝ≥0}
    (hρ_q : ρ.PolyBounded pρ) (hε : Negligible ε)
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hstat : ∀ C D κ z, advantage π φ (dummyAdversary n _ _) S C D κ z ≤ ε κ) :
    Computational.EmulatesOn party control
      (dynComposeSource dSID party net subParty nq₁ control)
      (dynComposeTarget dSID party net subParty nq₂ control)
      (composeDyn ρ π) (composeDyn ρ φ) := by
  let outer₁ := dynOuterNetPort dSID party net subParty nq₁
  have hdum : Computational.Witness party outer₁
      (dynComposeSource dSID party net subParty nq₁ outer₁)
      (dynComposeTarget dSID party net subParty nq₂ outer₁)
      (composeDyn ρ π) (composeDyn ρ φ) (dummyAdversary n _ _) (dynHybridSimWord S) := by
    refine ⟨⟨hS.dynHybridSimWord dSID party net, trivial⟩,
      fun C Z ⟨hZ, _, hpZ⟩ =>
        ⟨hZ, ⟨trivial, Computational.ReplyCap.of_global Z C
          ((hSR.dynHybridSimWord dSID party net).liftRight (iL := WordInterface.net party))⟩, hpZ⟩,
      fun C Z ⟨_, _, pZ, hZ_q⟩ draw _ => ?_⟩
    have hpoly : PolynomiallyBounded (fun κ => (absorbPoly pZ pρ).eval κ + 1) := by fun_prop
    have hneg : Negligible (fun κ => (((absorbPoly pZ pρ).eval κ + 1 : ℕ) : ℝ≥0) * ε κ) :=
      hε.polynomiallyBounded_mul hpoly
    negligible using fun κ => by
      refine Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ => ?_
      rw [exec_dynHybridSimWord]
      exact advantage_composeDyn_le_of_uniform hstat C Z κ ((absorbPoly pZ pρ).eval κ) z
        (absorbDynHybrid_polyBounded C hρ_q hZ_q κ z)
  exact fun A hA => ⟨compSim (dynHybridSimWord S) A, lift_dummyWitness_dyn dSID hS hSR hdum hA⟩

/-- Exact `Computational.EmulatesOn` equivalence between `composeDynWord` and `composeDyn` on any
fixed profile pair `(p, t)`. -/
theorem emulatesOn_composeDynWord_iff
    {p : Computational.Profile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)) (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    {t : Computational.Profile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)) (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR}
    (ρ : DynHybridProtocol SID n In Out NetQ NetR SubIn SubOut)
    (π : Protocol n SubIn SubOut NQ₁ NR₁) (φ : Protocol n SubIn SubOut NQ₂ NR₂) :
    Computational.EmulatesOn party control p t (composeDynWord ρ π) (composeDynWord ρ φ) ↔
      Computational.EmulatesOn party control p t (composeDyn ρ π) (composeDyn ρ φ) :=
  Computational.emulatesOn_congr_exec
    (fun A C Z κ z => congrArg ProbComp.eval (exec_composeDynWord ρ π A C Z κ z))
    (fun A C Z κ z => congrArg ProbComp.eval (exec_composeDynWord ρ φ A C Z κ z))

/-- Word-state strict-PPT dynamic-SID composition (`Computational.EmulatesOn`) for
`composeDynWord ρ π` emulating `composeDynWord ρ φ`. -/
theorem composeDynWord_emulatesOn (dSID : Decoder encSID)
    (control : WordPort AdvQ AdvR)
    {pρ : Polynomial ℕ} (hρ_q : ρ.PolyBounded pρ)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ComputableInPolyTime (fun w => (subParty.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hρ : ρ.IsPPT dSID party net subParty)
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hπ : π.IsPPT subParty nq₁)
    (hπR : Machine.IsReplyBounded π WordInterface.empty (WordInterface.protocol subParty nq₁))
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hφS : ∀ C, SSP.Package.IsPPT (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hφSR : ∀ C, SSP.Package.IsReplyBounded (fun κ => execMachine φ S κ C)
      WordInterface.empty (WordInterface.exec subParty (WordPort.sum subParty nq₁)))
    (hsingle : ∀ C (D : Environment n SubIn SubOut
        (RoutedNetQ n SubIn NQ₁) (RoutedNetR SubOut NR₁)),
      D.IsPPT subParty (WordPort.sum subParty nq₁) →
      Computational.Close (exec π (dummyAdversary n _ _) C D) (exec φ S C D)) :
    Computational.EmulatesOn party control
      (dynComposeSource dSID party net subParty nq₁ control)
      (dynComposeTarget dSID party net subParty nq₂ control)
      (composeDynWord ρ π) (composeDynWord ρ φ) :=
  (emulatesOn_composeDynWord_iff ρ π φ).mpr
    (composeDyn_emulatesOn dSID control hρ_q hparty hsubParty hρ hρR hπ hπR hS hSR hφS hφSR
      hsingle)

/-- Word-state uniform-statistical strict-PPT dynamic-SID composition (`Computational.EmulatesOn`)
for `composeDynWord ρ π` emulating `composeDynWord ρ φ`. -/
theorem composeDynWord_emulatesOn_of_uniform (dSID : Decoder encSID)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (control : WordPort AdvQ AdvR)
    {pρ : Polynomial ℕ} {ε : ℕ → ℝ≥0}
    (hρ_q : ρ.PolyBounded pρ) (hε : Negligible ε)
    (hS : S.IsPPT (WordPort.sum subParty nq₂) (WordPort.sum subParty nq₁))
    (hSR : Machine.IsReplyBounded S (WordInterface.net (WordPort.sum subParty nq₂))
      (WordInterface.net (WordPort.sum subParty nq₁)))
    (hstat : ∀ C D κ z, advantage π φ (dummyAdversary n _ _) S C D κ z ≤ ε κ) :
    Computational.EmulatesOn party control
      (dynComposeSource dSID party net subParty nq₁ control)
      (dynComposeTarget dSID party net subParty nq₂ control)
      (composeDynWord ρ π) (composeDynWord ρ φ) :=
  (emulatesOn_composeDynWord_iff ρ π φ).mpr
    (composeDyn_emulatesOn_of_uniform dSID party net control hρ_q hε hS hSR hstat)

/-- Transitive dynamic-SID hybrid replacement for the word-state protocol `composeDynWord ρ π`
against any target protocol `G` (including `F.toProtocol`), chaining any emulation into
`composeDyn ρ φ` (computational or uniform-statistical) with `composeDyn ρ φ` → `G`. -/
theorem composeDynWord_emulatesOn_trans {GQ GR : Type}
    {p : Computational.Profile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₁)) (NetR ⊕ RoutedNetR SubOut NR₁) AdvQ AdvR}
    {t : Computational.Profile n In Out
      (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂)) (NetR ⊕ RoutedNetR SubOut NR₂) AdvQ AdvR}
    {u : Computational.Profile n In Out GQ GR AdvQ AdvR}
    {G : Protocol n In Out GQ GR}
    (hstep : Computational.EmulatesOn party control p t (composeDyn ρ π) (composeDyn ρ φ))
    (hρG : Computational.EmulatesOn party control t u (composeDyn ρ φ) G) :
    Computational.EmulatesOn party control p u (composeDynWord ρ π) G :=
  (Computational.emulatesOn_congr_exec
    (fun A C Z κ z => congrArg ProbComp.eval (exec_composeDynWord ρ π A C Z κ z))
    (fun _ _ _ _ _ => rfl)).mpr (hstep.trans hρG)

omit [DecidableEq SID] in
private theorem emulatesOn_to_execCut {N₁ R₁ : Type} (dSID : Decoder encSID)
    {p : Computational.Profile n In Out N₁ R₁ AdvQ AdvR}
    {X : Protocol n In Out N₁ R₁}
    {F : Protocol n In Out (DynNetQ SID NetQ (RoutedNetQ n SubIn NQ₂))
      (NetR ⊕ RoutedNetR SubOut NR₂)}
    (hFR : Machine.IsReplyBounded F WordInterface.empty
      (WordInterface.protocol party (WordPort.dynNet dSID net (WordPort.sum subParty nq₂))))
    (h : Computational.EmulatesOn party control p
      (dynComposeTarget dSID party net subParty nq₂ control) X F) :
    Computational.EmulatesOn party control p
      (Computational.Profile.execCut party
        (WordPort.dynNet dSID net (WordPort.sum subParty nq₂)) control F) X F :=
  h.mono (fun _ hA => hA) (fun _ hS => ⟨hS.1, trivial⟩) (fun _ _ _ _ hz => hz)
    (fun _ S _ _ C Z _ ⟨hZ, ⟨_, hcapS⟩, _⟩ =>
      ⟨hZ, hcapS, Computational.ReplyCap.of_global (absorbAdversary C S Z) C hFR.routeCorrupt⟩)

/-- Refine a `dynComposeTarget` emulation into `composeDyn ρ φ` to the execution-capped target
`Computational.Profile.execCut` (`#10521`) when both `ρ` and `φ` are globally reply-bounded. -/
theorem composeDyn_emulatesOn_execCut {N₁ R₁ : Type} (dSID : Decoder encSID)
    {p : Computational.Profile n In Out N₁ R₁ AdvQ AdvR}
    {X : Protocol n In Out N₁ R₁}
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hφR : Machine.IsReplyBounded φ WordInterface.empty (WordInterface.protocol subParty nq₂))
    (h : Computational.EmulatesOn party control p
      (dynComposeTarget dSID party net subParty nq₂ control) X (composeDyn ρ φ)) :
    Computational.EmulatesOn party control p
      (Computational.Profile.execCut party
        (WordPort.dynNet dSID net (WordPort.sum subParty nq₂)) control (composeDyn ρ φ))
      X (composeDyn ρ φ) :=
  emulatesOn_to_execCut dSID (hρR.composeDyn dSID hφR) h

/-- Refine a `dynComposeTarget` emulation into `composeDynWord ρ φ` to the execution-capped target
`Computational.Profile.execCut` (`#10521`) when both `ρ` and `φ` are globally reply-bounded. -/
theorem composeDynWord_emulatesOn_execCut {N₁ R₁ : Type} (dSID : Decoder encSID)
    {p : Computational.Profile n In Out N₁ R₁ AdvQ AdvR}
    {X : Protocol n In Out N₁ R₁}
    (hρR : Machine.IsReplyBounded ρ (WordInterface.net (WordPort.dynParty dSID subParty))
      (WordInterface.protocol party net))
    (hφR : Machine.IsReplyBounded φ WordInterface.empty (WordInterface.protocol subParty nq₂))
    (h : Computational.EmulatesOn party control p
      (dynComposeTarget dSID party net subParty nq₂ control) X (composeDynWord ρ φ)) :
    Computational.EmulatesOn party control p
      (Computational.Profile.execCut party
        (WordPort.dynNet dSID net (WordPort.sum subParty nq₂)) control (composeDynWord ρ φ))
      X (composeDynWord ρ φ) :=
  emulatesOn_to_execCut dSID (hρR.composeDynWord dSID hφR) h

end Asymptotic

end Cslib.Crypto.Protocols.UC
