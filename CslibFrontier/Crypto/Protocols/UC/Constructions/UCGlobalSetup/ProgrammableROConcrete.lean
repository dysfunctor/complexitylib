/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableROExecution
public import CslibFrontier.Crypto.Protocols.UC.ConcreteSecurity
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetupConcrete
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.LinkingConcrete
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete Call Budgets, Local Realization, and Authenticated Separations for `ProgrammableRO`

Concrete call-budget bounds, plain-UC local realization and sharp `< 1` programming-drift
separations, and authenticated `GlobalPort.AuthEmulatesWithin` realizations and `1`-vs-`2`
programming-observability separations for the authenticated batch-programmable shared random oracle
(`ProgrammableRO` in `CslibFrontier.Crypto.Protocols.UC.Constructions.UCGlobalSetup.ProgrammableRO`
and `ProgrammableROExecution`).

## Model and scope

* **Originality:** All definitions and theorems in this module are **original library
  infrastructure** (not a formalization of a cited theorem from [CanettiDPW2007] or
  [Canetti2020], which are cited for model context only).
* **Statistical, call-bounded authenticated global-setup port model (#6043, #11047, #16500):**
  Participants have unbounded local computation, fixed party count `n`, static corruptions
  `C : Finset (Fin n)`, and pull-only communication sharing `ProgrammableRO.resource n Sid V`. Both
  `Machine.IsBounded` and `gWithinCalls` (`OracleComp.IsQueryBounded`) charge `1` per external
  oracle query and private random sample on every path, whereas `progROReadCost` charges `1` only
  on `.read` queries (`0` on arbitrary-length `.program` batches).
* **Tight factor-`1` execution bounds:** Because `(resource n Sid V κ).init` makes `0` calls
  and `.program` writes make `0` coin calls (`resource_handle_isCostBounded_program`),
  `resource_runFrom_isQueryBounded_of_readCost`, `globalExec_programmableRO_isQueryBounded`, and
  `globalExec_programmableRO_auth_isQueryBounded` avoid the factor-`2` overhead of generic
  `Machine.isQueryBounded_runFrom` / `IsBounded.comp`.
* **Plain-UC realization and `< 1` drift sharpness:** Closing a local single-session
  `ProgrammableRO.read` setup realizes `indepTypedROFunc` with `0` error
  (`eval_exec_localProgROProto`, `localProgROProto_concreteEmulates_indepTypedROFunc`, and
  `localProgROProto_emulatesOn_indepTypedROFunc`). Introducing a single-miss programming drift at
  `(x₀, v₀ ↦ v₁)` yields an unconditional `≤ (Fintype.card Val : ℝ≥0)⁻¹` bound across arbitrary
  environments and adversaries (strictly `< 1` whenever `2 ≤ Fintype.card Val`, proved via
  `Machine.closeTo_eval_run`), `0` advantage on `localProgROSetup` vs. `localProgRODriftSetup`
  at `1` query (`localProgROProto_drift_ssp_within_one_eq_zero`), and exact
  `(Fintype.card Val : ℝ≥0)⁻¹` advantage at `2` queries (`localProgROProto_drift_advantage_eq`),
  refuting any tighter concrete `ConcreteWitness` (`not_concreteWitness_localProgRO_drift_of_lt`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROReadCost`: query cost charging `1` on `.read`
  and `0` on `.program`.
* `Cslib.Crypto.Protocols.UC.ProgrammableRO.indepTypedROFunc`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgROSetup`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgROProto`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgRODriftSetup`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgRODriftProto`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgRODriftCheckEnv`: closed local typed
  programmable-RO protocols (exact vs. single-miss drift) and `2`-query equality distinguisher.
* `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROReaderProto`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROReinstallProto`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROFreshProgProto`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.progRODerangeProgProto`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROMismatchEnv`: authenticated `Inside D` setup
  protocols (pure reader, self-consistent reinstall, fresh uniform overwrite, fixed-point-free
  overwrite) and `2`-query mismatch distinguisher.

## Main results

* `Cslib.Crypto.Protocols.UC.ProgrammableRO.resource_runFrom_isQueryBounded_of_readCost`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.resource_run_isQueryBounded_of_readCost`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.resource_runFrom_isCostBounded_zero_of_programOnly`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.globalExec_programmableRO_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.globalExec_programmableRO_auth_isQueryBounded`: tight
  factor-`1` call budgets for `ProgrammableRO.resource`.
* `Cslib.Crypto.Protocols.UC.ProgrammableRO.eval_exec_localProgROProto`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgROProto_concreteEmulates_indepTypedROFunc`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgROProto_emulatesOn_indepTypedROFunc`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgROProto_drift_advantage_le`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgROProto_concreteEmulates_drift`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgROProto_drift_ssp_within_one_eq_zero`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.localProgROProto_drift_advantage_eq`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.not_concreteWitness_localProgRO_drift_of_lt`:
  plain-UC realization and exact `< 1` drift sharpness.
* `Cslib.Crypto.Protocols.UC.ProgrammableRO.globalExec_progROReinstall_eq_reader`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROReinstall_authEmulatesWithin`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.progROReinstall_compose`: exact authenticated
  emulation (`0` error, overhead `Polynomial.X`) for idempotent reinstall and composition.
* `Cslib.Crypto.Protocols.UC.ProgrammableRO.progRO_auth_indep_within_one_eq_zero`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.progRO_auth_freshProg_within_one_eq_zero`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.progRO_auth_derangeProg_within_one_eq_zero`: `1`-query
  indistinguishability (`0` advantage against `gDummyAdversary`).
* `Cslib.Crypto.Protocols.UC.ProgrammableRO.gAdvantage_progROReader_indepTypedRO_eq`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.gAdvantage_progROReader_freshProg_eq`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.gAdvantage_progROReader_derangeProg_eq`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.not_authEmulatesWithin_progROReader_indepTypedRO`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.not_gIndistinguishableWithin_progROReader_indepTypedRO`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.not_authEmulatesWithin_progROReader_freshProg`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.not_authEmulatesWithin_freshProg_progROReader`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.not_authEmulatesWithin_progROReader_derangeProg`,
  `Cslib.Crypto.Protocols.UC.ProgrammableRO.not_authEmulatesWithin_derangeProg_progROReader`:
  exact `2`-query programming-observability separations (`1 - |Val|⁻¹` and `1`) and concrete
  `AuthEmulatesWithin` / `Game.IndistinguishableWithin` refutations.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020] (ePrint 2000/067, rev. Feb 2020).
* [R. Canetti, Y. Dodis, R. Pass, S. Walfish, *Universally Composable Security with Global
  Setup*][CanettiDPW2007], TCC 2007.
-/

public section

namespace Cslib.Crypto.Protocols.UC.ProgrammableRO

open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.Computational
open Cslib.Probability
open Turing.MultiTapeTM
open scoped ENNReal NNReal

attribute [local uc_norm]
  Cslib.ProbOracleComp.simulate_pure Cslib.ProbOracleComp.simulate_bind
  Cslib.ProbOracleComp.simulate_map Cslib.ProbOracleComp.simulate_query
  Cslib.ProbOracleComp.simulate_sample

/-! ### Part 1: Tight Call Budgets for `ProgrammableRO.resource` -/

section ResourceBudgets

variable {n : ℕ} {Sid X : Type} [DecidableEq Sid] [DecidableEq X]
  (V : X → Type) [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]

/-- Cost charging `1` per `.read` query to `ProgrammableRO.resource` and `0` per `.program` batch
write (since `.program` draws no private coins). -/
@[expose] def progROReadCost :
    Caller (Position Sid n) × Request Sid V → ℕ
  | (_, .read _ _) => 1
  | (_, .program _) => 0

omit [DecidableEq Sid] [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] in
/-- `.read` requests have read-cost `1`. -/
@[simp, scoped grind =]
theorem progROReadCost_read (c : Caller (Position Sid n)) (i : Sid) (x : X) :
    progROReadCost V (c, .read i x) = 1 := rfl

omit [DecidableEq Sid] [DecidableEq X] [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] in
/-- `.program` requests have read-cost `0`. -/
@[simp, scoped grind =]
theorem progROReadCost_program (c : Caller (Position Sid n)) (w : Writes V) :
    progROReadCost V (c, .program w) = 0 := rfl

/-- Any `.program` batch write on `ProgrammableRO.resource` incurs `0` calls for an arbitrary
coin-cost function `cost : ℕ ⊕ Empty → ℕ`, regardless of batch size `w.length`. -/
theorem resource_handle_isCostBounded_program
    (cost : ℕ ⊕ Empty → ℕ) (κ : ℕ)
    (c : Caller (Position Sid n)) (w : Writes V) (s : State Sid V) :
    OracleComp.IsCostBounded cost
      (((resource n Sid V κ).handle (c, .program w)).run s) 0 := by
  rw [resource_handle_program]
  exact OracleComp.IsCostBounded.pure _ 0

/-- Tight factor-`1` coin-call bound under `Machine.runFrom` for programs bounded by `m` `.read`
calls (and arbitrary `.program` batches). -/
theorem resource_runFrom_isQueryBounded_of_readCost (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (Reply Sid V)) α) {m : ℕ}
    (hm : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (progROReadCost V)) prog m)
    (s : State Sid V) :
    OracleComp.IsQueryBounded ((resource n Sid V κ).runFrom prog s) m := by
  refine OracleComp.IsCostBounded.run_interpret (fun q st => ?_) hm s
  rcases q with k | ⟨c, ⟨sid, x⟩ | w⟩
  · change OracleComp.IsQueryBounded
      ((StateT.lift (OracleComp.query (spec := probOracleSpec OracleSpec.empty) (.inl k))).run st) 1
    rw [StateT.run_lift, bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
  · exact (resource_isBounded (n := n) (Sid := Sid) (V := V) κ).2 (c, .read sid x) st
  · exact resource_handle_isCostBounded_program V (fun _ => 1) κ c w st

/-- Tight factor-`1` coin-call bound under `Machine.run` for programs bounded by `m` `.read` calls
(and arbitrary `.program` batches). -/
theorem resource_run_isQueryBounded_of_readCost (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (Reply Sid V)) α) {m : ℕ}
    (hm : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (progROReadCost V)) prog m) :
    OracleComp.IsQueryBounded ((resource n Sid V κ).run prog) m := by
  refine Machine.isQueryBounded_closeProgram ?_
  uc_norm [Machine.link]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (resource_runFrom_isQueryBounded_of_readCost V κ prog hm empty)

/-- Tight factor-`1` coin-call bound under `Machine.run` for any `IsQueryBounded` program on
`ProgrammableRO.resource`. -/
theorem resource_run_isQueryBounded (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (Reply Sid V)) α) {m : ℕ}
    (hm : OracleComp.IsQueryBounded prog m) :
    OracleComp.IsQueryBounded ((resource n Sid V κ).run prog) m :=
  resource_run_isQueryBounded_of_readCost V κ prog
    (hm.of_le fun q => by rcases q with _ | ⟨_, _ | _⟩ <;> simp)

/-- Programs making zero private samples and zero `.read` queries incur `0` cost under
`ProgrammableRO.resource` for an arbitrary coin-cost function `cost : ℕ ⊕ Empty → ℕ`, even across
arbitrary `.program` batch writes. -/
theorem resource_runFrom_isCostBounded_zero_of_programOnly
    (cost : ℕ ⊕ Empty → ℕ) (κ : ℕ) {α : Type}
    (prog : ProbOracleComp (Stamped (Position Sid n) (Reply Sid V)) α)
    (h0 : OracleComp.IsCostBounded (Sum.elim (fun _ => 1) (progROReadCost V)) prog 0)
    (s : State Sid V) :
    OracleComp.IsCostBounded cost ((resource n Sid V κ).runFrom prog s) 0 := by
  have h1 := resource_runFrom_isQueryBounded_of_readCost V κ prog h0 s
  generalize (resource n Sid V κ).runFrom prog s = p at h1
  cases h1 with
  | pure a => exact .pure a 0

/-- Tight factor-`1` global execution bound for `ProgrammableRO.resource`: avoids the factor-`2`
overhead of generic `IsBounded.comp`. -/
theorem globalExec_programmableRO_isQueryBounded {In Out NetQ NetR AdvQ AdvR : Type}
    (π : GlobalProtocol n In Out NetQ NetR (Stamped (Position Sid n) (Reply Sid V)))
    (A : GlobalExecAdversary n In Out NetQ NetR AdvQ AdvR
      (Stamped (Position Sid n) (Reply Sid V)))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out AdvQ AdvR (Stamped (Position Sid n) (Reply Sid V)))
    {κ qπ qA qZ : ℕ} {z : List Bool}
    (hπ : (π κ C).IsBounded qπ) (hA : (A κ C).IsBounded qA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded (GlobalExec (resource n Sid V) π A C Z κ z)
      (ucAbsorbBound (ucAbsorbBound qZ qA) qπ) :=
  globalExec_isQueryBounded_of_run (resource n Sid V) π A C Z
    (fun p _ hp => resource_run_isQueryBounded V κ p hp) hπ hA hZ

/-- Tight factor-`1` authenticated global execution bound for `ProgrammableRO.resource` with a
scoped adversary `routeAccess A` and installed outside environment `bindEnv (install ...) Z`. -/
theorem globalExec_programmableRO_auth_isQueryBounded
    {D : Set (Position Sid n)} {In Out Aq Ar NetQ NetR : Type}
    (π : GlobalProtocol n In Out NetQ NetR (Inside D (Reply Sid V)))
    (A : ScopedAdv D Position.party Aq Ar (RoutedNetQ n In NetQ)
      (RoutedNetR Out NetR) (Reply Sid V))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n In Out Aq Ar (Inside (outside D Position.party C) (Reply Sid V)))
    {κ qπ qA qZ : ℕ} {z : List Bool}
    (hπ : (π κ C).IsBounded qπ) (hA : (A κ C).IsBounded qA)
    (hZ : OracleComp.IsQueryBounded (Z κ z) qZ) :
    OracleComp.IsQueryBounded
      (GlobalExec (resource n Sid V) (bindTarget (inside D) π) (routeAccess A) C
        (bindEnv (install (outside D Position.party C)) Z) κ z)
      (ucAbsorbBound (ucAbsorbBound qZ qA) qπ) :=
  globalExec_programmableRO_isQueryBounded V (bindTarget (inside D) π) (routeAccess A) C
    (bindEnv (install (outside D Position.party C)) Z)
    (bindTarget_isBounded (inside D) hπ)
    (bindAdv_isBounded (install (access D Position.party C)) hA)
    (bindEnv_isQueryBounded (install (outside D Position.party C)) hZ)

end ResourceBudgets

/-! ### Part 2: Plain-UC Local Realization and Sharp `< 1` Drift Separation -/

section LocalPlainUC

variable (X Val : Type) [DecidableEq X] [Fintype Val] [Nonempty Val]

/-- Typed local private random oracle ideal functionality over query domain `X` and digest space
`Val`. -/
noncomputable def indepTypedROFunc : IdealFunctionality 1 X Val Unit Unit where
  State := State (X := X) Unit (fun _ => Val)
  init := fun _ _ => pure empty
  onInput := fun _ x s =>
    (fun res => (some res.1, res.2)) <$>
      read (X := X) (V := fun _ : X => Val) () x s
  onBackdoor := fun _ s => pure ((), s)

private def localProgROFront : HybridFunctionality 1 X Val Unit Unit (fun _ : X => Val) where
  State := Unit
  init := fun _ _ => pure ()
  onInput := fun _ x => StateT.lift (some <$> ProbOracleComp.query (spec := fun _ : X => Val) x)
  onBackdoor := fun _ s => pure ((), s)

/-- Closed local single-session `ProgrammableRO.read` oracle machine on `X → Val`. -/
noncomputable def localProgROSetup :
    ℕ → Finset (Fin 1) → Machine OracleSpec.empty (fun _ : X => Val) :=
  fun _ _ => {
    State := State (X := X) Unit (fun _ => Val)
    init := pure empty
    handle := fun x s =>
      ProbOracleComp.sample (read (X := X) (V := fun _ : X => Val) () x s)
  }

/-- Closed local programmable random-oracle protocol `(localProgROFront).close (localProgROSetup)`.
-/
noncomputable def localProgROProto : Protocol 1 X Val Unit Unit :=
  (localProgROFront X Val).close (localProgROSetup X Val)

/-- Exact execution-distribution equality between `localProgROProto` and `indepTypedROFunc`
for every adversary `A`, corruption set `C`, environment `Z`, security parameter `κ`, and
auxiliary input `z`. -/
theorem eval_exec_localProgROProto {AdvQ AdvR : Type}
    (A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 X Val AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    (exec (localProgROProto X Val) A C Z κ z).eval =
      (exec (indepTypedROFunc X Val).toProtocol A C Z κ z).eval := by
  refine eval_exec_eq_of_protocol_represent (localProgROProto X Val)
    (indepTypedROFunc X Val).toProtocol A C Z κ z Prod.snd
    (by uc_norm [localProgROProto, HybridFunctionality.close, HybridFunctionality.toMachine,
      Machine.comp, localProgROFront, localProgROSetup, indepTypedROFunc,
      IdealFunctionality.toProtocol]) fun q s => ?_
  rcases q with ⟨i, x⟩ | _
  · uc_norm [localProgROProto, HybridFunctionality.close, HybridFunctionality.toMachine,
      Machine.comp, localProgROFront, localProgROSetup, indepTypedROFunc,
      IdealFunctionality.toProtocol, protocolSpec, StateT.run, StateT.lift, StateT.map,
      Equiv.prodAssoc_apply]
  · uc_norm [localProgROProto, HybridFunctionality.close, HybridFunctionality.toMachine,
      Machine.comp, localProgROFront, indepTypedROFunc, IdealFunctionality.toProtocol,
      Equiv.prodAssoc_apply]
    uc_norm [StateT.run]

/-- Premise-free `0`-error concrete emulation of `indepTypedROFunc` by `localProgROProto` on any
concrete profile `p`. -/
theorem localProgROProto_concreteEmulates_indepTypedROFunc {AdvQ AdvR : Type} {Res : Type*}
    (p : ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Res) :
    ConcreteEmulates p p (localProgROProto X Val) (indepTypedROFunc X Val).toProtocol
      (fun _ r => r) (fun _ _ => 0) :=
  fun A hA => ⟨A, ConcreteWitness.of_eval_eq hA (fun _ _ _ _ _ ht => ht)
    (eval_exec_localProgROProto X Val A)⟩

/-- Asymptotic `UC.Computational.EmulatesOn` lifted cleanly from
`localProgROProto_concreteEmulates_indepTypedROFunc` via `ConcreteEmulates.toEmulatesOn`. -/
theorem localProgROProto_emulatesOn_indepTypedROFunc {AdvQ AdvR : Type}
    {party : WordPort (Fin 1 × X) (Option Val)} {control : WordPort AdvQ AdvR}
    (pAsym : Profile 1 X Val Unit Unit AdvQ AdvR) :
    EmulatesOn party control pAsym pAsym
      (localProgROProto X Val) (indepTypedROFunc X Val).toProtocol := by
  let p : ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Unit :=
    { adversary := fun A => pAsym.Eligible control A
      tester := fun _ _ A C Z draw =>
        pAsym.Tests party control A C Z ∧ IsPPTOn encUnary encBits draw }
  exact ConcreteEmulates.toEmulatesOn (fun _ => True)
    (localProgROProto_concreteEmulates_indepTypedROFunc X Val p)
    (fun _ h => h) (fun _ h => h)
    (fun _ _ _ _ _ _ _ ⟨_, _, _, ht⟩ => ht.1)
    (fun _ _ C Z hZ draw hdraw => ⟨fun _ => (), trivial,
      Filter.Eventually.of_forall fun _ => ⟨hZ, hdraw⟩⟩)
    (fun _ _ => negligible_zero)

/-! #### Sharp `< 1` Programming-Drift Separation on Closed `ProgrammableRO` -/

/-- Closed local setup identical to `localProgROSetup` except that on the initial cache miss at
`x₀` when sampling `v₀`, it returns `v₀` while silently programming `v₁` into `cells () x₀`. -/
noncomputable def localProgRODriftSetup [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val) :
    ℕ → Finset (Fin 1) → Machine OracleSpec.empty (fun _ : X => Val) :=
  fun _ _ => {
    State := State (X := X) Unit (fun _ => Val)
    init := pure empty
    handle := fun x s =>
      ProbOracleComp.sample do
        let (v, s') ← read (X := X) (V := fun _ : X => Val) () x s
        if s.cells () x = none ∧ x = x₀ ∧ v = v₀ then
          return (v, commit (X := X) () [⟨x₀, v₁⟩] s')
        else
          return (v, s')
  }

/-- Closed local programmable random-oracle protocol with single-miss silent programming drift
`(x₀, v₀ ↦ v₁)`. -/
noncomputable def localProgRODriftProto [DecidableEq Val] (x₀ : X) (v₀ v₁ : Val) :
    Protocol 1 X Val Unit Unit :=
  (localProgROFront X Val).close (localProgRODriftSetup X Val x₀ v₀ v₁)

/-- Unconditional drift bound (`< 1` whenever `2 ≤ Fintype.card Val`): across all environments `Z`,
adversaries `A`, corruption sets `C`, security parameters `κ`, and auxiliary words `z`,
`localProgROProto` and `localProgRODriftProto x₀ v₀ v₁` have distinguishing advantage at most
`(Fintype.card Val : ℝ≥0)⁻¹`. -/
theorem localProgROProto_drift_advantage_le [DecidableEq Val] {AdvQ AdvR : Type}
    (x₀ : X) (v₀ v₁ : Val) (A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR)
    (C : Finset (Fin 1)) (Z : Environment 1 X Val AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    advantage (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ v₁) A A C Z κ z ≤
      (Fintype.card Val : ℝ≥0)⁻¹ := by
  let prog := (routeCorrupt C ((localProgROFront X Val).toMachine κ C)).link
    (absorbAdversary C A Z κ z)
  let budget : State (X := X) Unit (fun _ => Val) → ℝ≥0∞ :=
    fun s => if s.cells () x₀ = none then (Fintype.card Val : ℝ≥0∞)⁻¹ else 0
  have hclose : CloseTo ((localProgROSetup X Val κ C).run prog).eval
      ((localProgRODriftSetup X Val x₀ v₀ v₁ κ C).run prog).eval (Fintype.card Val : ℝ≥0∞)⁻¹ := by
    refine Machine.closeTo_eval_run (localProgROSetup X Val κ C)
      (localProgRODriftSetup X Val x₀ v₀ v₁ κ C) Eq budget (Fintype.card Val : ℝ≥0∞)⁻¹ prog
      (fun k₁ k₂ hk => by
        uc_norm [localProgROSetup, localProgRODriftSetup]
        simpa [budget] using hk empty empty rfl)
      (fun q s₁ s₂ k₁ k₂ hEq hk => ?_)
    subst hEq
    change State (X := X) Unit (fun _ => Val) at s₁
    cases hcx : s₁.cells () q with
    | some v =>
      uc_norm [localProgROSetup, localProgRODriftSetup, StateT.run, read_hit () q s₁ v hcx, hcx,
        Option.some_ne_none, false_and, ↓reduceIte]
      exact hk v s₁ s₁ rfl
    | none =>
      uc_norm [localProgROSetup, localProgRODriftSetup, StateT.run, read_miss () q s₁ hcx,
        ProbComp.eval_uniform]
      by_cases hqx : q = x₀
      · subst hqx
        have hsum : (∑' v : Val, (PMF.uniformOfFintype Val) v *
            if v = v₀ then (1 : ℝ≥0∞) else 0) = budget s₁ := by
          rw [tsum_eq_single v₀ (fun v hv => by simp [hv])]
          simp [budget, hcx, Probability.PMF.uniformOfFintype_apply]
        rw [← hsum]
        refine CloseTo.bind_right_tsum (PMF.uniformOfFintype Val) fun v _ => ?_
        by_cases hv : v = v₀
        · simp only [hv, ↓reduceIte]
          exact Game.closeTo_iff_advantage_le.mpr (Game.advantage_le_one _ _)
        · uc_norm [hv, and_false, ↓reduceIte]
          change CloseTo (k₁ (v, _)) (k₂ (v, _)) 0
          exact (hk v (commit (X := X) (V := fun _ => Val) () [⟨q, v⟩] s₁) _ rfl).mono
            (le_of_eq (by simp [budget]))
      · refine CloseTo.bind_right (PMF.uniformOfFintype Val) fun v _ => ?_
        uc_norm [hqx, false_and, and_false, ↓reduceIte]
        change CloseTo (k₁ (v, _)) (k₂ (v, _)) (budget s₁)
        exact (hk v (commit (X := X) (V := fun _ => Val) () [⟨q, v⟩] s₁) _ rfl).mono
          (le_of_eq (by simp [budget, List.dlookup_cons_ne []
            (⟨q, v⟩ : Sigma fun _ : X => Val) (Ne.symm hqx)]))
  rw [localProgROProto, localProgRODriftProto,
    HybridFunctionality.advantage_close (localProgROFront X Val)
      (localProgROSetup X Val) (localProgRODriftSetup X Val x₀ v₀ v₁) A C Z κ z,
    SSP.advantage, Experiment.advantage, ← ENNReal.coe_le_coe]
  exact (Game.closeTo_iff_coe_advantage_le.mp hclose).trans_eq
    (by rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), ENNReal.coe_natCast])

/-- Premise-free concrete emulation for `localProgROProto` vs. `localProgRODriftProto` with sharp
unconditional error `(Fintype.card Val : ℝ≥0)⁻¹` (`< 1` whenever `2 ≤ Fintype.card Val`). -/
theorem localProgROProto_concreteEmulates_drift [DecidableEq Val] {AdvQ AdvR : Type} {Res : Type*}
    (x₀ : X) (v₀ v₁ : Val) (p : ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Res) :
    ConcreteEmulates p p (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ v₁)
      (fun _ r => r) (fun _ _ => (Fintype.card Val : ℝ≥0)⁻¹) :=
  fun A hA => ⟨A, hA, fun _ _ _ _ _ ht => ht, fun κ _ C Z draw _ =>
    Game.advantage_bind_le_of_support (draw κ).eval _ _ fun z _ =>
      localProgROProto_drift_advantage_le X Val x₀ v₀ v₁ A C Z κ z⟩

/-- Query minimality (`q = 1`, including private coins): every `1`-query program
(`ProbOracleComp.IsQueryBounded prog 1`) has exact advantage `0` between `localProgROSetup` and
`localProgRODriftSetup`. -/
theorem localProgROProto_drift_ssp_within_one_eq_zero [DecidableEq Val]
    (x₀ : X) (v₀ v₁ : Val) (κ : ℕ) (C : Finset (Fin 1))
    (prog : ProbOracleComp (fun _ : X => Val) Bool)
    (hprog : ProbOracleComp.IsQueryBounded prog 1) :
    Game.advantage ((localProgROSetup X Val κ C).run prog).eval
      ((localProgRODriftSetup X Val x₀ v₀ v₁ κ C).run prog).eval = 0 := by
  have heq := Machine.eval_run_eq_of_probQueryBounded_one
    (localProgROSetup X Val κ C) (localProgRODriftSetup X Val x₀ v₀ v₁ κ C)
    empty empty rfl rfl (fun x => ?_) hprog
  · rw [heq, Game.advantage_self]
  · uc_norm [localProgROSetup, localProgRODriftSetup, StateT.run, read_miss () x empty rfl,
      ProbComp.eval_uniform]
    refine (PMF.map_id _).trans (Eq.symm ?_)
    refine (congrArg (PMF.bind _) (funext fun v => ?_)).trans (PMF.bind_pure _)
    by_cases hv : x = x₀ ∧ v = v₀ <;>
      uc_norm [hv, empty_cells, and_self, and_false, ↓reduceIte]

/-- Minimal `2`-query distinguisher on `1`-party plain UC querying party `(0, x₀)` twice and
checking whether both digests agree. -/
def localProgRODriftCheckEnv [DecidableEq Val] {AdvQ AdvR : Type} (x₀ : X) :
    Environment 1 X Val AdvQ AdvR := fun _ _ => do
  let r₁ ← ProbOracleComp.query (spec := execSpec 1 X Val AdvQ AdvR) (.inl ((0 : Fin 1), x₀))
  let r₂ ← ProbOracleComp.query (spec := execSpec 1 X Val AdvQ AdvR) (.inl ((0 : Fin 1), x₀))
  return decide (r₁ = r₂)

omit [DecidableEq X] [Fintype Val] [Nonempty Val] in
/-- `localProgRODriftCheckEnv` makes at most `2` total calls on every execution. -/
theorem localProgRODriftCheckEnv_isQueryBounded [DecidableEq Val] {AdvQ AdvR : Type}
    (x₀ : X) (κ : ℕ) (z : List Bool) :
    OracleComp.IsQueryBounded
      (localProgRODriftCheckEnv X Val (AdvQ := AdvQ) (AdvR := AdvR) x₀ κ z) 2 :=
  ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)

omit [DecidableEq X] [Fintype Val] [Nonempty Val] in
private theorem eval_exec_localProgROFront_close_check [DecidableEq Val] {AdvQ AdvR : Type}
    (R : ℕ → Finset (Fin 1) → Machine OracleSpec.empty (fun _ : X => Val))
    (κ : ℕ) {s₀ : (R κ ∅).State} (hinitR : (R κ ∅).init = pure s₀)
    (x₀ : X) (A : ExecAdversary 1 X Val Unit Unit AdvQ AdvR) (z : List Bool) :
    (exec ((localProgROFront X Val).close R) A ∅ (localProgRODriftCheckEnv X Val x₀) κ z).eval =
      (Machine.closeEval (((R κ ∅).handle x₀).run s₀)).bind fun y =>
        (Machine.closeEval (((R κ ∅).handle x₀).run y.2)).map fun y' =>
          decide (y.1 = y'.1) := by
  have hhandle (sA : (liftAdversary (A κ ∅)).State) (st : (R κ ∅).State) :
      Machine.closeEval (((execMachine ((localProgROFront X Val).close R) A κ ∅).handle
          (.inl ((0 : Fin 1), x₀))).run (sA, (PUnit.unit, st))) =
        (Machine.closeEval (((R κ ∅).handle x₀).run st)).map
          fun y => (some y.1, (sA, (PUnit.unit, y.2))) := by
    uc_norm [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      HybridFunctionality.close, HybridFunctionality.toMachine, localProgROFront, protocolSpec,
      Finset.notMem_empty, ↓reduceIte, Equiv.prodAssoc_apply]
    uc_norm [StateT.run, Equiv.prodAssoc_apply]
  have hinit : (execMachine ((localProgROFront X Val).close R) A κ ∅).init.eval =
      (liftAdversary (A κ ∅)).init.eval.bind fun sA =>
        PMF.pure ((sA, (PUnit.unit, s₀)) :
          (execMachine ((localProgROFront X Val).close R) A κ ∅).State) := by
    uc_norm [execMachine, Machine.comp, corruptRouter, HybridFunctionality.close,
      HybridFunctionality.toMachine, localProgROFront, hinitR]
  rw [exec, Machine.eval_run_eq_bind_closeEval]
  uc_norm [hinit]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun sA _ => ?_).trans (PMF.bind_const _ _)
  uc_norm [localProgRODriftCheckEnv, hhandle]
  refine congrArg (PMF.bind _) (funext fun y => ?_)
  refine (congrArg (fun p => p.bind fun a => PMF.pure (decide (some y.1 = a.1)))
    (hhandle sA y.2)).trans ?_
  uc_norm [Option.some.injEq]

/-- Exact sharpness witness at `2` queries: `localProgRODriftCheckEnv x₀` achieves exact advantage
`(Fintype.card Val : ℝ≥0)⁻¹` separating `localProgROProto` from `localProgRODriftProto x₀ v₀ v₁`
at `C = ∅` against every simulator `S` whenever `v₁ ≠ v₀`. -/
theorem localProgROProto_drift_advantage_eq [DecidableEq Val] {AdvQ AdvR : Type}
    (x₀ : X) (v₀ v₁ : Val) (hv : v₁ ≠ v₀)
    (A S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    advantage (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ v₁) A S ∅
        (localProgRODriftCheckEnv X Val x₀) κ z =
      (Fintype.card Val : ℝ≥0)⁻¹ := by
  have heq1 : (exec (localProgROProto X Val) A ∅ (localProgRODriftCheckEnv X Val x₀) κ z).eval =
      PMF.pure true := by
    rw [localProgROProto,
      eval_exec_localProgROFront_close_check X Val (localProgROSetup X Val) κ rfl]
    uc_norm [localProgROSetup, StateT.run, read_miss () x₀ empty rfl, ProbComp.eval_uniform]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun v _ => ?_).trans (PMF.bind_const _ _)
    have hhit : (commit (X := X) (V := fun _ => Val) () [⟨x₀, v⟩] empty).cells () x₀ = some v := by
      simp
    uc_norm [read_hit (V := fun _ => Val) () x₀ _ v hhit]
  have heq2 : (exec (localProgRODriftProto X Val x₀ v₀ v₁) S ∅
        (localProgRODriftCheckEnv X Val x₀) κ z).eval =
      (Probability.PMF.uniformOfFintype Val).map fun v => !decide (v = v₀) := by
    rw [localProgRODriftProto,
      eval_exec_localProgROFront_close_check X Val (localProgRODriftSetup X Val x₀ v₀ v₁) κ rfl]
    uc_norm [localProgRODriftSetup, StateT.run, read_miss () x₀ empty rfl, ProbComp.eval_uniform]
    congr 1 with v : 1
    by_cases hvv : v = v₀
    · subst hvv
      have hhit : (commit (X := X) (V := fun _ => Val) () [⟨x₀, v₁⟩]
          (commit () [⟨x₀, v⟩] empty)).cells () x₀ = some v₁ := by simp
      uc_norm [empty_cells, and_self, ↓reduceIte, read_hit (V := fun _ => Val) () x₀ _ v₁ hhit,
        hhit, Option.some_ne_none, false_and, hv.symm]
      simp
    · have hhit : (commit (X := X) (V := fun _ => Val) () [⟨x₀, v⟩] empty).cells () x₀ = some v :=
        by simp
      uc_norm [hvv, empty_cells, and_self, and_false, false_and, ↓reduceIte,
        read_hit (V := fun _ => Val) () x₀ _ v hhit, hhit, Option.some_ne_none]
      simp [hvv]
  rw [advantage, heq1, heq2, Game.advantage_pure_true_left, Game.failProbability]
  have hfalse :
      ((Probability.PMF.uniformOfFintype Val).map fun v => !decide (v = v₀)) false =
        (Fintype.card Val : ℝ≥0∞)⁻¹ := by
    have hnot : (fun v : Val => !decide (v = v₀)) = Bool.not ∘ (fun v => decide (v = v₀)) := rfl
    have hnot_inj : Function.Injective Bool.not := fun a b h => by cases a <;> cases b <;> simp_all
    rw [show false = !true from rfl, hnot, ← PMF.map_comp,
      Probability.PMF.map_apply_of_injective _ hnot_inj true,
      Probability.PMF.map_decide_eq_apply_true, Probability.PMF.uniformOfFintype_apply]
  rw [hfalse, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- Refutes any `ConcreteWitness` between `localProgROProto` and `localProgRODriftProto` with
error strictly below `(Fintype.card Val : ℝ≥0)⁻¹` whenever the empty-aux sampler test is
admitted. -/
theorem not_concreteWitness_localProgRO_drift_of_lt [DecidableEq Val]
    {AdvQ AdvR : Type} {Res₁ Res₂ : Type*}
    {p : ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Res₁}
    {t : ConcreteProfile 1 X Val Unit Unit AdvQ AdvR Res₂}
    (x₀ : X) (v₀ v₁ : Val) (hv : v₁ ≠ v₀)
    (A S : ExecAdversary 1 X Val Unit Unit AdvQ AdvR)
    {Φ : ℕ → Res₁ → Res₂} {ε : ℕ → Res₁ → ℝ≥0} (κ : ℕ) (r : Res₁)
    (ht : p.tester κ r A ∅ (localProgRODriftCheckEnv X Val x₀) (fun _ => pure []))
    (hlt : ε κ r < (Fintype.card Val : ℝ≥0)⁻¹) :
    ¬ ConcreteWitness p t (localProgROProto X Val) (localProgRODriftProto X Val x₀ v₀ v₁)
      A S Φ ε := by
  refine ConcreteWitness.not_of_lt κ r ∅ (localProgRODriftCheckEnv X Val x₀)
    (fun _ => pure []) ht ?_
  have hadv := localProgROProto_drift_advantage_eq X Val x₀ v₀ v₁ hv A S κ []
  dsimp only [advantage] at hadv
  simpa only [sampled, ProbComp.eval_pure, PMF.pure_bind, hadv] using hlt

end LocalPlainUC

/-! ### Part 3: Authenticated `ProgrammableRO` Reinstall Emulation and Tight Composition -/

section AuthGlobalSetup

section AuthProtocols

variable {n : ℕ} {Sid X Val : Type}

/-- Authenticated `ProgrammableRO` reader protocol over reserved domain `D`, forwarding each party
`i`'s queries `(i, x)` to `(.component ⟨t, some i⟩, .read t x)`. -/
def progROReaderProto (X Val : Type) (t : Sid) (D : Set (Position Sid n))
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    GlobalProtocol n X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val))) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (i, x) => fun s => do
          let v ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
            (⟨⟨t, some i⟩, ht_party i⟩, .read t x)
          return (some (v : Val), s)
      | .inr _ => fun s => pure ((), s) }

/-- Authenticated `ProgrammableRO` controller-reinstall protocol over `D`: reads `(t, x)` using
party position `⟨t, some i⟩` and batch-reinstalls `[⟨x, v⟩]` using controller position
`⟨t, none⟩` (succeeding with `some v` iff authorized). -/
def progROReinstallProto (X Val : Type) (t : Sid) (D : Set (Position Sid n))
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    GlobalProtocol n X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val))) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (i, x) => fun s => do
          let v ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
            (⟨⟨t, some i⟩, ht_party i⟩, .read t x)
          let ok ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
            (⟨⟨t, none⟩, ht_ctrl⟩, .program [⟨x, (v : Val)⟩])
          return (cond (ok : Bool) (some (v : Val)) none, s)
      | .inr _ => fun s => pure ((), s) }

private theorem closeEval_reinstall_comp_handle [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid n))
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D)
    (κ : ℕ) (C : Finset (Fin n)) (q : (Fin n × X ⊕ RoutedNetQ n X Unit) ⊕
      Caller (Position Sid n) × Request Sid (fun _ : X => Val))
    (st : Unit × State (X := X) Sid (fun _ => Val)) :
    Machine.closeEval
        ((((shareRight (routeCorrupt C (bindTarget
          (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))) (inside D)
          (progROReinstallProto X Val t D ht_ctrl ht_party) κ C))).comp
          (resource n Sid (fun _ => Val) κ)).handle q).run st) =
      Machine.closeEval
        ((((shareRight (routeCorrupt C (bindTarget
          (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))) (inside D)
          (progROReaderProto X Val t D ht_party) κ C))).comp
          (resource n Sid (fun _ => Val) κ)).handle q).run st) := by
  rcases st with ⟨⟨⟩, s⟩
  have hpair (i : Fin n) (x : X) :
      Machine.closeEval ((resource n Sid (fun _ => Val) κ).runFrom
        ((bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))) (inside D)
          (progROReinstallProto X Val t D ht_ctrl ht_party) κ C).handle (.inl (i, x)) ()) s) =
      Machine.closeEval ((resource n Sid (fun _ => Val) κ).runFrom
        ((bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))) (inside D)
          (progROReaderProto X Val t D ht_party) κ C).handle (.inl (i, x)) ()) s) := by
    have hmap := congrArg (fun p => p.eval.map fun r => ((some r.1, ()), r.2))
      (read_bind_commit_self (X := X) (V := fun _ => Val) t x s)
    uc_norm at hmap
    uc_norm [bindTarget, progROReinstallProto, progROReaderProto, inside, StateT.run,
      Bool.cond_true]
    exact hmap
  rcases q with ⟨⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨⟩⟩⟩ | g
  · by_cases hi : i ∈ C
    · uc_norm [Machine.comp, shareRight, routeCorrupt, StateT.run, hi]
    · uc_norm [Machine.comp, shareRight, routeCorrupt, hi, ↓reduceIte, Equiv.prodAssoc_apply]
      uc_norm [StateT.run, Equiv.prodAssoc_apply]
      exact congrArg (PMF.map _) (hpair i x)
  · by_cases hi : i ∈ C
    · uc_norm [Machine.comp, shareRight, routeCorrupt, routeNet, hi, ↓reduceIte,
        Equiv.prodAssoc_apply]
      uc_norm [StateT.run, Equiv.prodAssoc_apply]
      exact congrArg (PMF.map _) (hpair i x)
    · uc_norm [Machine.comp, shareRight, routeCorrupt, routeNet, StateT.run, hi]
  · rfl
  · rfl

/-- Executing `progROReinstallProto` produces the exact same joint `GlobalExec` distribution as
`progROReaderProto` for every adversary `A`, corruption set `C`, and environment `Z`. -/
theorem globalExec_progROReinstall_eq_reader [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid n))
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D)
    {AdvQ AdvR : Type}
    (A : GlobalExecAdversary n X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))))
    (C : Finset (Fin n))
    (Z : GlobalEnvironment n X Val AdvQ AdvR
      (Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    (GlobalExec (resource n Sid (fun _ => Val))
      (bindTarget (inside D) (progROReinstallProto X Val t D ht_ctrl ht_party)) A C Z κ z).eval =
    (GlobalExec (resource n Sid (fun _ => Val))
      (bindTarget (inside D) (progROReaderProto X Val t D ht_party)) A C Z κ z).eval := by
  rw [gExec_eq_gExec_dummy, gExec_dummyAdversary, ← Machine.run_comp,
    gExec_eq_gExec_dummy, gExec_dummyAdversary, ← Machine.run_comp]
  let wrap (P : GlobalProtocol n X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val)))) :=
    (shareRight (routeCorrupt C (bindTarget (inside D) P κ C))).comp
      (resource n Sid (fun _ => Val) κ)
  refine SSP.eval_run_eq_of_represent (wrap (progROReinstallProto X Val t D ht_ctrl ht_party))
    (wrap (progROReaderProto X Val t D ht_party)) _root_.id (PMF.map_id _) (fun q s => ?_) _
  have hrepr := closeEval_reinstall_comp_handle t D ht_ctrl ht_party κ C q s
  dsimp only [wrap, Machine.closeEval, id] at hrepr ⊢
  rw [← hrepr]
  dsimp only [Machine.comp, shareRight, routeCorrupt, bindTarget, progROReinstallProto,
    progROReaderProto]
  exact PMF.map_id _

/-- Concrete black-box authenticated emulation (`AuthEmulatesWithin`) of `progROReaderProto` by
`progROReinstallProto` with simulator call overhead `Polynomial.X` and error `0`. -/
theorem progROReinstall_authEmulatesWithin [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid n))
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D) :
    AuthEmulatesWithin (resource n Sid (fun _ => Val)) Position.party
      (progROReinstallProto X Val t D ht_ctrl ht_party)
      (progROReaderProto X Val t D ht_party) Polynomial.X (fun _ _ _ => 0) := by
  intro Aq Ar A pA hA
  refine ⟨A, pA, hA, SimPolyBound.refl pA, fun C Z _ _ κ z => ?_⟩
  rw [gAdvantage, globalExec_progROReinstall_eq_reader t D ht_ctrl ht_party, Game.advantage_self]

/-- Unconditional tight authenticated composition for `progROReinstallProto`: under any outer
hybrid protocol `ρ` (without requiring disjointness or polynomial call bounds on `ρ`), replacing
`progROReinstallProto` with `progROReaderProto` incurs `0` error and exact simulator call overhead
`Polynomial.X`. -/
theorem progROReinstall_compose [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] {In Out NQ NR : Type}
    (t : Sid) (D E : Set (Position Sid n))
    (ht_ctrl : (⟨t, none⟩ : Position Sid n) ∈ D)
    (ht_party : ∀ i : Fin n, (⟨t, some i⟩ : Position Sid n) ∈ D)
    (ρ : GlobalHybridProtocol n In Out NQ NR X Val (Inside E (Reply Sid (fun _ : X => Val)))) :
    AuthEmulatesWithin (resource n Sid (fun _ => Val)) Position.party
      (GlobalPort.compose ρ (progROReinstallProto X Val t D ht_ctrl ht_party))
      (GlobalPort.compose ρ (progROReaderProto X Val t D ht_party))
      Polynomial.X (fun _ _ _ => 0) := by
  intro Aq Ar A pA hA
  refine ⟨A, pA, hA, SimPolyBound.refl pA, fun C Z _ _ κ z => ?_⟩
  rw [gAdvantage]
  have hbind (π : GlobalProtocol n X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val)))) :
      bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
        (inside (D ∪ E)) (GlobalPort.compose ρ π) =
      gCompose (bindOuter (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
          (inside E) ρ)
        (bindTarget (B := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val)))
          (inside D) π) := by
    let R := Stamped (Position Sid n) (Reply Sid (fun _ : X => Val))
    refine (bindTarget_gCompose (B := R) (inside (D ∪ E)) _ _).trans ?_
    exact congrArg₂ gCompose
      (bindOuter_comp (D := R) (inside (D ∪ E)) (Prod.map (Set.inclusion Set.subset_union_right) id)
        ρ)
      (bindTarget_comp (B := R) (inside (D ∪ E))
        (Prod.map (Set.inclusion Set.subset_union_left) id) π)
  have heval (π : GlobalProtocol n X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val)))) :
      (GlobalExec (resource n Sid (fun _ => Val))
        (bindTarget (inside (D ∪ E)) (GlobalPort.compose ρ π)) (routeAccess A) C
        (bindEnv (install (outside (D ∪ E) Position.party C)) Z) κ z).eval =
      (GlobalExec (resource n Sid (fun _ => Val))
        (bindTarget (inside D) π) (gDummyAdversary n _ _ _) C
        (gAbsorbHybrid C (bindOuter (inside E) ρ)
          (gAbsorbAdversary C (routeAccess A)
            (bindEnv (install (outside (D ∪ E) Position.party C)) Z))) κ z).eval := by
    rw [hbind, gExec_eq_gExec_dummy, gExec_gCompose_dummy]
  rw [heval, heval, globalExec_progROReinstall_eq_reader t D ht_ctrl ht_party, Game.advantage_self]

end AuthProtocols

/-! ### Part 4: `1`-vs-`2` Authenticated Non-Programmability & Overwrite Separations (`n = 1`) -/

section AuthSeparations

variable {Sid : Type}

private def progROOverwriteProto (X Val : Type) (t : Sid) (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (next : Val → ProbComp Val) :
    GlobalProtocol 1 X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val))) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle
      | .inl (_, x) => fun s => do
          let v ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
            (⟨⟨t, some 0⟩, ht_party⟩, .read t x)
          let v' ← ProbOracleComp.sample (next (v : Val))
          let _ ← ProbOracleComp.query (spec := Inside D (Reply Sid (fun _ : X => Val)))
            (⟨⟨t, none⟩, ht_ctrl⟩, .program [⟨x, v'⟩])
          return (some (v : Val), s)
      | .inr _ => fun s => pure ((), s) }

/-- Authenticated `ProgrammableRO` protocol that answers party `(0, x)` from session `(t, x)`
and immediately reprograms `[⟨x, v'⟩]` with a fresh independent uniform sample `v'`. -/
noncomputable def progROFreshProgProto (X Val : Type) [Fintype Val] [Nonempty Val]
    (t : Sid) (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D) :
    GlobalProtocol 1 X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val))) :=
  progROOverwriteProto X Val t D ht_ctrl ht_party (fun _ => ProbComp.uniform Val)

/-- Authenticated `ProgrammableRO` protocol that answers party `(0, x)` with the initial read `v`
while reprogramming `[⟨x, f v⟩]` under controller position `⟨t, none⟩`. -/
def progRODerangeProgProto (X Val : Type) (t : Sid) (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D) (f : Val → Val) :
    GlobalProtocol 1 X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val))) :=
  progROOverwriteProto X Val t D ht_ctrl ht_party (fun v => pure (f v))

private theorem reader_handle_fst {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid 1))
    (ht_party : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    (C : Finset (Fin 1)) (κ : ℕ) (i : Fin 1) (x : X) :
    (Machine.closeEval ((resource 1 Sid (fun _ => Val) κ).runFrom
      (((bindTarget (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
        (inside D) (progROReaderProto X Val t D ht_party) κ C).handle (.inl (i, x))).run ())
      empty)).map (Prod.fst ∘ Prod.fst) =
      (Probability.PMF.uniformOfFintype Val).map some := by
  uc_norm [bindTarget, progROReaderProto, inside, StateT.run, read_miss t x empty rfl,
    ProbComp.eval_uniform]

private theorem bindTarget_pure_net_fst {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (D : Set (Position Sid 1))
    (π₁ π₂ : GlobalProtocol 1 X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val))))
    (C : Finset (Fin 1)) (κ : ℕ) (s₁₀ : (π₁ κ C).State) (s₂₀ : (π₂ κ C).State)
    (hnet₁ : ∀ u, ((π₁ κ C).handle (.inr u)).run s₁₀ = pure ((), s₁₀))
    (hnet₂ : ∀ u, ((π₂ κ C).handle (.inr u)).run s₂₀ = pure ((), s₂₀)) (u : Unit) :
    (Machine.closeEval ((resource 1 Sid (fun _ => Val) κ).runFrom
      (((bindTarget (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
        (inside D) π₁ κ C).handle (.inr u)).run s₁₀) empty)).map (Prod.fst ∘ Prod.fst) =
    (Machine.closeEval ((resource 1 Sid (fun _ => Val) κ).runFrom
      (((bindTarget (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
        (inside D) π₂ κ C).handle (.inr u)).run s₂₀) empty)).map (Prod.fst ∘ Prod.fst) := by
  have hsim {π : GlobalProtocol 1 X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val)))}
      {s₀ : (π κ C).State} (hnet : ((π κ C).handle (.inr u)).run s₀ = pure ((), s₀)) :
      (((bindTarget (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
        (inside D) π κ C).handle (.inr u)).run s₀) = pure ((), s₀) :=
    (congrArg (ProbOracleComp.simulate (fun x =>
      ProbOracleComp.query (spec := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
        (inside D x))) hnet).trans (ProbOracleComp.simulate_pure _ _)
  rw [hsim (hnet₁ u), hsim (hnet₂ u)]
  uc_norm

/-- Query minimality (`q = 1`, including private coins): against `gDummyAdversary` and `resource`,
every `1`-query environment gets `0` advantage between `progROReaderProto` and
`indepTypedROFunc.toGlobalProtocol` at every static corruption set `C`. -/
theorem progRO_auth_indep_within_one_eq_zero {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid 1))
    (ht_party : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    (C : Finset (Fin 1))
    (Z : GlobalEnvironment 1 X Val (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    gAdvantage (resource 1 Sid (fun _ => Val))
      (bindTarget (inside D) (progROReaderProto X Val t D ht_party))
      (bindTarget (inside D)
        ((indepTypedROFunc X Val).toGlobalProtocol
          (GSpec := Inside D (Reply Sid (fun _ : X => Val)))))
      (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) C Z κ z = 0 := by
  refine gAdvantage_within_one_eq_zero_of_handle_fst (resource 1 Sid (fun _ => Val)) _ _ C κ
    () empty empty rfl rfl rfl (fun i x => ?_)
    (fun u => bindTarget_pure_net_fst (X := X) (Val := Val) D
      (progROReaderProto X Val t D ht_party)
      ((indepTypedROFunc X Val).toGlobalProtocol
        (GSpec := Inside D (Reply Sid (fun _ : X => Val))))
      C κ () empty (fun _ => rfl) (fun _ => rfl) u) Z z hZ
  rw [reader_handle_fst]
  uc_norm [bindTarget, IdealFunctionality.toGlobalProtocol, indepTypedROFunc, StateT.run,
    read_miss () x empty rfl, ProbComp.eval_uniform]

private theorem progRO_auth_overwrite_within_one_eq_zero {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (next : Val → ProbComp Val) (C : Finset (Fin 1))
    (Z : GlobalEnvironment 1 X Val (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    gAdvantage (resource 1 Sid (fun _ => Val))
      (bindTarget (inside D) (progROReaderProto X Val t D fun i => Fin.eq_zero i ▸ ht_party))
      (bindTarget (inside D) (progROOverwriteProto X Val t D ht_ctrl ht_party next))
      (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) C Z κ z = 0 := by
  refine gAdvantage_within_one_eq_zero_of_handle_fst (resource 1 Sid (fun _ => Val)) _ _ C κ
    () () empty rfl rfl rfl (fun i x => ?_)
    (fun u => bindTarget_pure_net_fst (X := X) (Val := Val) D
      (progROReaderProto X Val t D fun i => Fin.eq_zero i ▸ ht_party)
      (progROOverwriteProto X Val t D ht_ctrl ht_party next)
      C κ () () (fun _ => rfl) (fun _ => rfl) u) Z z hZ
  rw [reader_handle_fst]
  uc_norm [bindTarget, progROOverwriteProto, inside, StateT.run, read_miss t x empty rfl,
    ProbComp.eval_uniform, PMF.bind_const]

/-- Query minimality (`q = 1`, including private coins): every `1`-query environment gets `0`
advantage between `progROReaderProto` and `progROFreshProgProto` against `gDummyAdversary` at
every static corruption set `C`. -/
theorem progRO_auth_freshProg_within_one_eq_zero {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (C : Finset (Fin 1))
    (Z : GlobalEnvironment 1 X Val (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    gAdvantage (resource 1 Sid (fun _ => Val))
      (bindTarget (inside D) (progROReaderProto X Val t D fun i => Fin.eq_zero i ▸ ht_party))
      (bindTarget (inside D) (progROFreshProgProto X Val t D ht_ctrl ht_party))
      (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) C Z κ z = 0 :=
  progRO_auth_overwrite_within_one_eq_zero t D ht_ctrl ht_party (fun _ => ProbComp.uniform Val)
    C Z κ z hZ

/-- Query minimality (`q = 1`, including private coins): every `1`-query environment gets `0`
advantage between `progROReaderProto` and `progRODerangeProgProto f` against `gDummyAdversary` at
every static corruption set `C`. -/
theorem progRO_auth_derangeProg_within_one_eq_zero {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (f : Val → Val) (C : Finset (Fin 1))
    (Z : GlobalEnvironment 1 X Val (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) (hZ : ProbOracleComp.IsQueryBounded (Z κ z) 1) :
    gAdvantage (resource 1 Sid (fun _ => Val))
      (bindTarget (inside D) (progROReaderProto X Val t D fun i => Fin.eq_zero i ▸ ht_party))
      (bindTarget (inside D) (progRODerangeProgProto X Val t D ht_ctrl ht_party f))
      (gDummyAdversary 1 _ _ _) (gDummyAdversary 1 _ _ _) C Z κ z = 0 :=
  progRO_auth_overwrite_within_one_eq_zero t D ht_ctrl ht_party (fun v => pure (f v)) C Z κ z hZ

/-! ##### Exact `2`-query authenticated separations and `AuthEmulatesWithin` refutations -/

private def progROMismatchAuthEnv (X Val : Type) [DecidableEq Val] (t : Sid) (x₀ : X)
    {AdvQ AdvR : Type} :
    GlobalEnvironment 1 X Val AdvQ AdvR (Reply Sid (fun _ : X => Val)) :=
  fun _ _ => do
    let r₁ ← ProbOracleComp.query
      (spec := execSpec 1 X Val AdvQ AdvR ⊕ₒ Reply Sid (fun _ : X => Val))
      (.inl (.inl ((0 : Fin 1), x₀)))
    let r₂ ← ProbOracleComp.query
      (spec := execSpec 1 X Val AdvQ AdvR ⊕ₒ Reply Sid (fun _ : X => Val))
      (.inr (.read t x₀))
    return decide (@Eq (Option Val) r₁ (some r₂))

private theorem progROMismatchAuthEnv_polyBounded {X Val : Type} [DecidableEq Val]
    (t : Sid) (x₀ : X) {AdvQ AdvR : Type} :
    (progROMismatchAuthEnv X Val t x₀ (AdvQ := AdvQ) (AdvR := AdvR)).PolyBounded
      (Polynomial.C 2) := by
  intro κ z
  rw [Polynomial.eval_C]
  exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)

/-- Canonical `2`-query global-setup distinguisher (stamped caller interface): queries honest
party `(0, x₀)`, then reads `(t, x₀)` via `.environment`, and compares the outputs. -/
def progROMismatchEnv (X Val : Type) [DecidableEq Val] (t : Sid) (x₀ : X)
    {AdvQ AdvR : Type} :
    GlobalEnvironment 1 X Val AdvQ AdvR (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))) :=
  bindEnv (Prod.mk (.environment : Caller (Position Sid 1))) (progROMismatchAuthEnv X Val t x₀)

private def progROMismatchTest (X Val : Type) [DecidableEq Val] (t : Sid) (x₀ : X)
    {AdvQ AdvR : Type} :
    GlobalTest 1 X Val AdvQ AdvR (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))) :=
  ⟨∅, progROMismatchEnv X Val t x₀, []⟩

private theorem progROMismatchTest_withinCalls {X Val : Type} [DecidableEq Val]
    (t : Sid) (x₀ : X) {AdvQ AdvR : Type} (κ : ℕ) :
    gWithinCalls κ 2 (progROMismatchTest X Val t x₀ (AdvQ := AdvQ) (AdvR := AdvR)) := by
  have h := progROMismatchAuthEnv_polyBounded (X := X) (Val := Val)
    (AdvQ := AdvQ) (AdvR := AdvR) t x₀ κ []
  rw [Polynomial.eval_C] at h
  exact bindEnv_isQueryBounded (Prod.mk (.environment : Caller (Position Sid 1))) h

private theorem progROMismatchEnv_eq {X Val : Type} [DecidableEq Val] (t : Sid) (x₀ : X)
    {AdvQ AdvR : Type} (κ : ℕ) (z : List Bool) :
    progROMismatchEnv X Val t x₀ (AdvQ := AdvQ) (AdvR := AdvR) κ z = do
      let r₁ ← ProbOracleComp.query
        (spec := execSpec 1 X Val AdvQ AdvR ⊕ₒ
          Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
        (.inl (.inl ((0 : Fin 1), x₀)))
      let r₂ ← ProbOracleComp.query
        (spec := execSpec 1 X Val AdvQ AdvR ⊕ₒ
          Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
        (.inr (.environment, .read t x₀))
      return decide (@Eq (Option Val) r₁ (some r₂)) := by
  uc_norm [progROMismatchEnv, bindEnv, progROMismatchAuthEnv, rename, onRight]

private theorem link_gLiftAdversary_mismatch_env {X Val : Type} [DecidableEq Val] (t : Sid) (x₀ : X)
    {AdvQ AdvR : Type}
    (A : GlobalAdversary 1 AdvQ AdvR (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    (gLiftAdversary (In := X) (Out := Val) (A κ ∅)).link (progROMismatchEnv X Val t x₀ κ z) =
      (ProbOracleComp.sample (A κ ∅).init >>= fun _ => progROMismatchEnv X Val t x₀ κ z) := by
  rw [progROMismatchEnv_eq]
  dsimp only [Machine.link]
  refine congrArg (Bind.bind _) (funext fun sA => ?_)
  uc_norm [gLiftAdversary, Machine.liftRight, Machine.liftLeft]

private theorem eval_gExec_mismatch_env {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] [DecidableEq Val] (t : Sid) (x₀ : X) {AdvQ AdvR : Type}
    (π : GlobalProtocol 1 X Val Unit Unit (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (A : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) (sπ₀ : (π κ ∅).State) (hi : (π κ ∅).init = pure sπ₀) :
    (GlobalExec (resource 1 Sid (fun _ => Val)) π A ∅
        (progROMismatchEnv X Val t x₀) κ z).eval =
      (Machine.closeEval ((resource 1 Sid (fun _ => Val) κ).runFrom
        ((π κ ∅).handle (.inl ((0 : Fin 1), x₀)) sπ₀) empty)).bind fun y =>
          (read (X := X) (V := fun _ : X => Val) t x₀ y.2).eval.map
            fun r => decide (y.1.1 = some r.1) := by
  let M := (shareRight (routeCorrupt ∅ (π κ ∅))).comp (resource 1 Sid (fun _ => Val) κ)
  have hinit : M.init.eval = PMF.pure (sπ₀, empty) := by
    uc_norm [M, Machine.comp, shareRight, routeCorrupt, hi]
  rw [gExec_eq_gExec_dummy, gExec_dummyAdversary, ← Machine.run_comp]
  change (M.run (gAbsorbAdversary ∅ A (progROMismatchEnv X Val t x₀) κ z)).eval = _
  rw [gAbsorbAdversary, link_gLiftAdversary_mismatch_env]
  uc_norm [PMF.bind_const]
  rw [Machine.eval_run_of_init_pure M _ hinit, progROMismatchEnv_eq]
  uc_norm [M, Machine.comp, shareRight, routeCorrupt, Finset.notMem_empty, ↓reduceIte,
    Equiv.prodAssoc_apply]
  uc_norm [StateT.run, Equiv.prodAssoc_apply]

private theorem eval_gExec_reader_mismatch {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] [DecidableEq Val] (t : Sid) (x₀ : X)
    (D : Set (Position Sid 1)) (ht_party : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    {AdvQ AdvR : Type}
    (A : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    (GlobalExec (resource 1 Sid (fun _ => Val))
        (bindTarget (inside D) (progROReaderProto X Val t D ht_party)) A ∅
        (progROMismatchEnv X Val t x₀) κ z).eval =
      PMF.pure true := by
  rw [eval_gExec_mismatch_env t x₀ _ A κ z () rfl]
  uc_norm [bindTarget, progROReaderProto, inside, StateT.run]
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun (v, s') hh => ?_).trans
    (PMF.bind_const _ _)
  uc_norm [read_hit t x₀ s' v (cells_self_of_mem_support_read_eval hh)]

private noncomputable def coinEqPMF (Val : Type) [Fintype Val] [Nonempty Val] [DecidableEq Val] :
    PMF Bool :=
  (Probability.PMF.uniformOfFintype Val).bind fun v₁ =>
    (Probability.PMF.uniformOfFintype Val).map fun v₂ => decide (v₁ = v₂)

private theorem advantage_pure_true_coinEq (Val : Type) [Fintype Val] [Nonempty Val]
    [DecidableEq Val] :
    Game.advantage (PMF.pure true) (coinEqPMF Val) = 1 - (Fintype.card Val : ℝ≥0)⁻¹ := by
  have htrue : coinEqPMF Val true = (Fintype.card Val : ℝ≥0∞)⁻¹ :=
    Probability.PMF.bind_apply_of_forall _ fun v₁ =>
      Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true v₁
  rw [Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability, htrue,
    ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- Exact `2`-query authenticated non-programmability separation (`= 1 - |Val|⁻¹`): against any
`A` and any `S` (even unbounded), `progROMismatchEnv` achieves exact advantage
`1 - (Fintype.card Val : ℝ≥0)⁻¹` separating `progROReaderProto` from `indepTypedROFunc`. -/
theorem gAdvantage_progROReader_indepTypedRO_eq {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] [DecidableEq Val] (t : Sid) (x₀ : X)
    (D : Set (Position Sid 1)) (ht_party : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    {AdvQ AdvR : Type}
    (A : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (S : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    gAdvantage (resource 1 Sid (fun _ => Val))
        (bindTarget (inside D) (progROReaderProto X Val t D ht_party))
        (bindTarget (inside D) ((indepTypedROFunc X Val).toGlobalProtocol
          (GSpec := Inside D (Reply Sid (fun _ : X => Val)))))
        A S ∅ (progROMismatchEnv X Val t x₀) κ z =
      1 - (Fintype.card Val : ℝ≥0)⁻¹ := by
  rw [gAdvantage, eval_gExec_reader_mismatch, eval_gExec_mismatch_env t x₀ _ S κ z empty rfl,
    ← advantage_pure_true_coinEq Val]
  congr 1
  uc_norm [bindTarget, IdealFunctionality.toGlobalProtocol, indepTypedROFunc, StateT.run,
    read_miss () x₀ empty rfl, read_miss t x₀ empty rfl, ProbComp.eval_uniform,
    Option.some.injEq, coinEqPMF]

private theorem eval_gExec_overwrite_mismatch {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] [DecidableEq Val] (t : Sid) (x₀ : X)
    (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (next : Val → ProbComp Val)
    {AdvQ AdvR : Type}
    (S : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    (GlobalExec (resource 1 Sid (fun _ => Val))
        (bindTarget (inside D) (progROOverwriteProto X Val t D ht_ctrl ht_party next)) S ∅
        (progROMismatchEnv X Val t x₀) κ z).eval =
      (Probability.PMF.uniformOfFintype Val).bind fun v₁ =>
        (next v₁).eval.map fun v₂ => decide (v₁ = v₂) := by
  rw [eval_gExec_mismatch_env t x₀ _ S κ z () rfl]
  uc_norm [bindTarget, progROOverwriteProto, inside, StateT.run, read_miss t x₀ empty rfl,
    ProbComp.eval_uniform]
  congr 1 with v₁ : 1
  congr 1 with v₂ : 1
  have hhit : (commit (X := X) (V := fun _ => Val) t [⟨x₀, v₂⟩]
      (commit t [⟨x₀, v₁⟩] empty)).cells t x₀ = some v₂ := by simp
  uc_norm [read_hit (V := fun _ => Val) t x₀ _ v₂ hhit, Option.some.injEq]

/-- Exact `2`-query active-programming separation (`= 1 - |Val|⁻¹`): `progROMismatchEnv`
achieves exact advantage `1 - (Fintype.card Val : ℝ≥0)⁻¹` between `progROReaderProto` and
`progROFreshProgProto` for every `A` and every `S`. -/
theorem gAdvantage_progROReader_freshProg_eq {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] [DecidableEq Val] (t : Sid) (x₀ : X)
    (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    {AdvQ AdvR : Type}
    (A : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (S : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    gAdvantage (resource 1 Sid (fun _ => Val))
        (bindTarget (inside D) (progROReaderProto X Val t D fun i => Fin.eq_zero i ▸ ht_party))
        (bindTarget (inside D) (progROFreshProgProto X Val t D ht_ctrl ht_party))
        A S ∅ (progROMismatchEnv X Val t x₀) κ z =
      1 - (Fintype.card Val : ℝ≥0)⁻¹ := by
  rw [gAdvantage, eval_gExec_reader_mismatch, progROFreshProgProto, eval_gExec_overwrite_mismatch]
  simpa only [ProbComp.eval_uniform, coinEqPMF] using advantage_pure_true_coinEq Val

/-- Exact `2`-query deterministic-overwrite separation (`= 1`): whenever `∀ v, f v ≠ v`,
`progROMismatchEnv` achieves exact advantage `1` separating `progROReaderProto` from
`progRODerangeProgProto f` for every `A` and every `S`. -/
theorem gAdvantage_progROReader_derangeProg_eq {X Val : Type} [DecidableEq Sid] [DecidableEq X]
    [Fintype Val] [Nonempty Val] [DecidableEq Val] (t : Sid) (x₀ : X)
    (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (f : Val → Val) (hf : ∀ v, f v ≠ v)
    {AdvQ AdvR : Type}
    (A : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (S : GlobalExecAdversary 1 X Val Unit Unit AdvQ AdvR
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    (κ : ℕ) (z : List Bool) :
    gAdvantage (resource 1 Sid (fun _ => Val))
        (bindTarget (inside D) (progROReaderProto X Val t D fun i => Fin.eq_zero i ▸ ht_party))
        (bindTarget (inside D) (progRODerangeProgProto X Val t D ht_ctrl ht_party f))
        A S ∅ (progROMismatchEnv X Val t x₀) κ z = 1 := by
  rw [gAdvantage, eval_gExec_reader_mismatch, progRODerangeProgProto, eval_gExec_overwrite_mismatch]
  have hfalse : ((Probability.PMF.uniformOfFintype Val).bind fun v₁ =>
      (pure (f v₁) : ProbComp Val).eval.map fun v₂ => decide (v₁ = v₂)) = PMF.pure false := by
    simp [ProbComp.eval_pure, fun v₁ => (hf v₁).symm, PMF.bind_const]
  rw [hfalse, Game.advantage_pure_true_left, Game.failProbability]
  simp

private theorem not_authEmulatesWithin_of_mismatch {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Fintype Val] [Nonempty Val] [DecidableEq Val]
    (t : Sid) (x₀ : X) (D : Set (Position Sid 1))
    {π φ : GlobalProtocol 1 X Val Unit Unit (Inside D (Reply Sid (fun _ : X => Val)))}
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} {κ : ℕ} {bound : ℝ≥0}
    (hadv : ∀ S : GlobalExecAdversary 1 X Val Unit Unit (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)
        (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))),
      gAdvantage (resource 1 Sid (fun _ => Val))
        (bindTarget (inside D) π) (bindTarget (inside D) φ)
        (gDummyAdversary 1 _ _ _) S ∅ (progROMismatchEnv X Val t x₀) κ [] = bound)
    (hlt : ε 1 (Polynomial.C 2) κ < bound) :
    ¬ AuthEmulatesWithin (resource 1 Sid (fun _ : X => Val)) Position.party π φ g ε := by
  intro h
  obtain ⟨_, _, S, _, ha⟩ := h.dummy
  have hZ := bindEnv_polyBounded
    (B := Inside (outside D Position.party ∅) (Reply Sid (fun _ : X => Val)))
    (Prod.mk ⟨.environment, trivial⟩)
    (progROMismatchAuthEnv_polyBounded (X := X) (Val := Val)
      (AdvQ := RoutedNetQ 1 X Unit) (AdvR := RoutedNetR Val Unit) t x₀)
  have hle := ha ∅ _ (Polynomial.C 2) hZ κ []
  have hZeq : bindEnv (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
      (install (outside D Position.party ∅))
      (bindEnv (B := Inside (outside D Position.party ∅) (Reply Sid (fun _ : X => Val)))
        (Prod.mk ⟨.environment, trivial⟩)
        (progROMismatchAuthEnv X Val t x₀
          (AdvQ := RoutedNetQ 1 X Unit) (AdvR := RoutedNetR Val Unit))) =
      progROMismatchEnv X Val t x₀ :=
    bindEnv_comp (B := Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val)))
      (install (outside D Position.party ∅)) (Prod.mk ⟨.environment, trivial⟩) _
  rw [hZeq, hadv (routeAccess S)] at hle
  exact not_lt_of_ge hle hlt

/-- Refutes `AuthEmulatesWithin` between `progROReaderProto` and `indepTypedROFunc` whenever
`ε 1 (Polynomial.C 2) κ < 1 - (Fintype.card Val : ℝ≥0)⁻¹`. -/
theorem not_authEmulatesWithin_progROReader_indepTypedRO {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Nonempty X] [Fintype Val] [Nonempty Val] (t : Sid)
    (D : Set (Position Sid 1)) (ht_party : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hlt : ε 1 (Polynomial.C 2) κ < 1 - (Fintype.card Val : ℝ≥0)⁻¹) :
    ¬ AuthEmulatesWithin (resource 1 Sid (fun _ : X => Val)) Position.party
        (progROReaderProto X Val t D ht_party)
        ((indepTypedROFunc X Val).toGlobalProtocol
          (GSpec := Inside D (Reply Sid (fun _ : X => Val))))
        g ε := by
  let : DecidableEq Val := Classical.decEq Val
  exact not_authEmulatesWithin_of_mismatch t (Classical.arbitrary X) D
    (fun S => gAdvantage_progROReader_indepTypedRO_eq t (Classical.arbitrary X) D ht_party _ S κ [])
    hlt

/-- Refutes `Game.IndistinguishableWithin` on `gDummyGame`/`gGame` between `progROReaderProto`
and `indepTypedROFunc` for every simulator `S` whenever `ε κ 2 < 1 - (Fintype.card Val : ℝ≥0)⁻¹`.
-/
theorem not_gIndistinguishableWithin_progROReader_indepTypedRO {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Nonempty X] [Fintype Val] [Nonempty Val] (t : Sid) (D : Set (Position Sid 1))
    (ht_party : ∀ i : Fin 1, (⟨t, some i⟩ : Position Sid 1) ∈ D)
    (S : GlobalExecAdversary 1 X Val Unit Unit (RoutedNetQ 1 X Unit) (RoutedNetR Val Unit)
      (Stamped (Position Sid 1) (Reply Sid (fun _ : X => Val))))
    {ε : ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hlt : ε κ 2 < 1 - (Fintype.card Val : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (gDummyGame (resource 1 Sid (fun _ : X => Val))
          (bindTarget (inside D) (progROReaderProto X Val t D ht_party)))
        (gGame (resource 1 Sid (fun _ : X => Val))
          (bindTarget (inside D) ((indepTypedROFunc X Val).toGlobalProtocol
            (GSpec := Inside D (Reply Sid (fun _ : X => Val))))) S)
        gWithinCalls ε := by
  let : DecidableEq Val := Classical.decEq Val
  let x₀ : X := Classical.arbitrary X
  intro hInd
  have hle := hInd κ 2 (progROMismatchTest X Val t x₀) (progROMismatchTest_withinCalls t x₀ κ)
  dsimp only [gDummyGame, gGame, progROMismatchTest] at hle
  change gAdvantage (resource 1 Sid (fun _ => Val))
    (bindTarget (inside D) (progROReaderProto X Val t D ht_party))
    (bindTarget (inside D) ((indepTypedROFunc X Val).toGlobalProtocol
      (GSpec := Inside D (Reply Sid (fun _ : X => Val)))))
    (gDummyAdversary 1 _ _ _) S ∅ (progROMismatchEnv X Val t x₀) κ [] ≤ _ at hle
  rw [gAdvantage_progROReader_indepTypedRO_eq] at hle
  exact not_lt_of_ge hle hlt

/-- Refutes `AuthEmulatesWithin` (`progROReaderProto` realizing `progROFreshProgProto`) whenever
`ε 1 (Polynomial.C 2) κ < 1 - (Fintype.card Val : ℝ≥0)⁻¹`. -/
theorem not_authEmulatesWithin_progROReader_freshProg {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Nonempty X] [Fintype Val] [Nonempty Val] (t : Sid)
    (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hlt : ε 1 (Polynomial.C 2) κ < 1 - (Fintype.card Val : ℝ≥0)⁻¹) :
    ¬ AuthEmulatesWithin (resource 1 Sid (fun _ : X => Val)) Position.party
        (progROReaderProto X Val t D fun i => Fin.eq_zero i ▸ ht_party)
        (progROFreshProgProto X Val t D ht_ctrl ht_party) g ε := by
  let : DecidableEq Val := Classical.decEq Val
  exact not_authEmulatesWithin_of_mismatch t (Classical.arbitrary X) D
    (fun S => gAdvantage_progROReader_freshProg_eq t (Classical.arbitrary X) D ht_ctrl ht_party
      _ S κ []) hlt

/-- Refutes `AuthEmulatesWithin` (`progROFreshProgProto` realizing `progROReaderProto`) whenever
`ε 1 (Polynomial.C 2) κ < 1 - (Fintype.card Val : ℝ≥0)⁻¹`. -/
theorem not_authEmulatesWithin_freshProg_progROReader {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Nonempty X] [Fintype Val] [Nonempty Val] (t : Sid)
    (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hlt : ε 1 (Polynomial.C 2) κ < 1 - (Fintype.card Val : ℝ≥0)⁻¹) :
    ¬ AuthEmulatesWithin (resource 1 Sid (fun _ : X => Val)) Position.party
        (progROFreshProgProto X Val t D ht_ctrl ht_party)
        (progROReaderProto X Val t D fun i => Fin.eq_zero i ▸ ht_party) g ε := by
  let : DecidableEq Val := Classical.decEq Val
  exact not_authEmulatesWithin_of_mismatch t (Classical.arbitrary X) D (fun S => by
    rw [gAdvantage_comm,
      gAdvantage_progROReader_freshProg_eq t (Classical.arbitrary X) D ht_ctrl ht_party S _ κ []])
    hlt

/-- Refutes `AuthEmulatesWithin` (`progROReaderProto` realizing `progRODerangeProgProto f`)
whenever `∀ v, f v ≠ v` and `ε 1 (Polynomial.C 2) κ < 1`. -/
theorem not_authEmulatesWithin_progROReader_derangeProg {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Nonempty X] [Fintype Val] [Nonempty Val] (t : Sid)
    (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (f : Val → Val) (hf : ∀ v, f v ≠ v)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hlt : ε 1 (Polynomial.C 2) κ < 1) :
    ¬ AuthEmulatesWithin (resource 1 Sid (fun _ : X => Val)) Position.party
        (progROReaderProto X Val t D fun i => Fin.eq_zero i ▸ ht_party)
        (progRODerangeProgProto X Val t D ht_ctrl ht_party f) g ε := by
  let : DecidableEq Val := Classical.decEq Val
  exact not_authEmulatesWithin_of_mismatch t (Classical.arbitrary X) D
    (fun S => gAdvantage_progROReader_derangeProg_eq t (Classical.arbitrary X) D ht_ctrl ht_party
      f hf _ S κ []) hlt

/-- Refutes `AuthEmulatesWithin` (`progRODerangeProgProto f` realizing `progROReaderProto`)
whenever `∀ v, f v ≠ v` and `ε 1 (Polynomial.C 2) κ < 1`. -/
theorem not_authEmulatesWithin_derangeProg_progROReader {X Val : Type} [DecidableEq Sid]
    [DecidableEq X] [Nonempty X] [Fintype Val] [Nonempty Val] (t : Sid)
    (D : Set (Position Sid 1))
    (ht_ctrl : (⟨t, none⟩ : Position Sid 1) ∈ D)
    (ht_party : (⟨t, some 0⟩ : Position Sid 1) ∈ D)
    (f : Val → Val) (hf : ∀ v, f v ≠ v)
    {g : Polynomial ℕ} {ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0} (κ : ℕ)
    (hlt : ε 1 (Polynomial.C 2) κ < 1) :
    ¬ AuthEmulatesWithin (resource 1 Sid (fun _ : X => Val)) Position.party
        (progRODerangeProgProto X Val t D ht_ctrl ht_party f)
        (progROReaderProto X Val t D fun i => Fin.eq_zero i ▸ ht_party) g ε := by
  let : DecidableEq Val := Classical.decEq Val
  exact not_authEmulatesWithin_of_mismatch t (Classical.arbitrary X) D (fun S => by
    rw [gAdvantage_comm,
      gAdvantage_progROReader_derangeProg_eq t (Classical.arbitrary X) D ht_ctrl ht_party
        f hf S _ κ []]) hlt

end AuthSeparations

end AuthGlobalSetup

end Cslib.Crypto.Protocols.UC.ProgrammableRO
