/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger, Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.StateTransition
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Basic.ENNReal.Basic
import CslibFrontier.DataStructure.StateTransition.ExpectedAmortized
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Marginal

/-!
# Generic Seed-Coupled Randomized State-Transition Certificates

Model-independent core shared by seed-coupled randomized data-structure certificates (Cell-Probe,
fixed-capacity Word-RAM, and address-space Word-RAM), mirroring the deterministic
`Cslib.DataStructure.StateTransitionImpl` and `Cslib.DataStructure.Amortized` hierarchy.

## Main definitions

* `CoupledState`, `CoupledState.proj`, `CoupledState.lift`: shared `(seed, state, data)` record and
  its projection/lift to `Seed × Machine`.
* `SeedConstraint`, `SingleStateSupport`, `ValidStepSeq`, `AmortizedSeq`:
  unconditional/state-conditional seed-marginal bounds, single-state concentration guards,
  trajectory admissibility, and amortized-sequence bounds.
* `ExecSteps`, `ExecStepsOfFn`: generic relational and functional multi-operation distributional
  execution relations parameterized by the model's step execution and postcondition predicates.

## Main results

* `map_bind_map_eq`, `tsum_bind_map_amortized`: kernel-transport laws.
* `step_ofFn`, `step_ofDet`: functional-specification lifting and deterministic step embedding.
* `ExecSteps.toOfFn`: relational-to-functional execution-trace projection under `HasStepFn`.
* `steps_expected_amortized`, `steps_expected_amortized_of_single`,
  `steps_expected_amortized_ofFn`, `init_amortized_le`: expected-amortized sequence telescopes
  and initialization composition.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapter 17][CLRS2009]
* [M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomization and Probabilistic
  Techniques in Algorithms and Data Analysis*, Sections 2.1 and 2.3][MitzenmacherUpfal2017]
-/

public section

namespace Cslib.DataStructure.SeedCoupled

open Cslib.Probability
open scoped ENNReal

universe u v z s w o_u

/-! ### Coupled state, seed constraints, and single-state concentration -/

/-- Coupled latent seed, abstract specification state, and concrete machine state for relational
seed-coupled randomized data-structure analysis. -/
structure CoupledState (Seed : Type s) (State : Type u) (Machine : Type w) :
    Type (max s u w) where
  /-- Latent random seed. -/
  seed : Seed
  /-- Abstract specification state. -/
  state : State
  /-- Concrete machine state (such as cell-probe memory, `Data r`, or `WordRAM.AddressSpace`). -/
  data : Machine

namespace CoupledState

variable {Seed : Type s} {State : Type u} {Machine : Type w}

/-- Project a coupled state to `(seed, data)`, forgetting the abstract state. -/
@[expose] def proj (t : CoupledState Seed State Machine) : Seed × Machine := (t.seed, t.data)

/-- Lift `(seed, data)` into `CoupledState` at a fixed abstract state `st`. -/
@[expose] def lift (st : State) (p : Seed × Machine) : CoupledState Seed State Machine :=
  ⟨p.1, st, p.2⟩

end CoupledState

/-- Seed-marginal density discipline for coupled distributions: `unconditional` bounds every `ν`;
`stateConditional` bounds `ν` whenever its support lies on a single abstract state `st`. -/
inductive SeedConstraint (Seed : Type s) (State : Type u) : Type (max s u) where
  /-- State-independent seed law enforced unconditionally on every coupled distribution. -/
  | unconditional (law : PMF Seed) (slack : ℝ≥0∞)
  /-- State-indexed seed law enforced on distributions supported on a single abstract state. -/
  | stateConditional (law : State → PMF Seed) (slack : ℝ≥0∞)

namespace SeedConstraint

variable {Seed : Type s} {State : Type u}

/-- Reference seed law at abstract state `st`. -/
@[expose] def lawAt : SeedConstraint Seed State → State → PMF Seed
  | .unconditional law _, _ => law
  | .stateConditional law _, st => law st

/-- Pointwise multiplicative density slack factor. -/
@[expose] def slack : SeedConstraint Seed State → ℝ≥0∞
  | .unconditional _ slack => slack
  | .stateConditional _ slack => slack

/-- The seed-marginal invariant imposed by `sc` on a distribution `ν : PMF α`. -/
@[expose] def Holds {α : Type*} (sc : SeedConstraint Seed State)
    (seedOf : α → Seed) (stateOf : α → State) (ν : PMF α) : Prop :=
  match sc with
  | .unconditional law slack => ∀ θ, (ν.map seedOf) θ ≤ slack * law θ
  | .stateConditional law slack =>
      ∀ st, (∀ t ∈ ν.support, stateOf t = st) → ∀ θ, (ν.map seedOf) θ ≤ slack * law st θ

/-- Push `SeedConstraint.Holds` forward along a map `g` that preserves both the seed and abstract
state projections. -/
theorem Holds.map {α β : Type*} {sc : SeedConstraint Seed State}
    {seedA : α → Seed} {stateA : α → State} {seedB : β → Seed} {stateB : β → State}
    {ν : PMF α} (g : α → β) (hseed_g : ∀ a, seedB (g a) = seedA a)
    (hstate_g : ∀ a, stateB (g a) = stateA a)
    (h : sc.Holds seedA stateA ν) : sc.Holds seedB stateB (ν.map g) := by
  have hmap : (ν.map g).map seedB = ν.map seedA :=
    PMF.map_map_eq_map ν hseed_g
  cases sc with
  | unconditional _ _ =>
    intro θ
    rw [hmap]
    exact h θ
  | stateConditional _ _ =>
    intro st hst θ
    rw [hmap]
    refine h st (fun a ha => ?_) θ
    rw [← hstate_g a]
    exact hst (g a) ((PMF.mem_support_map_iff _ _ _).mpr ⟨a, ha, rfl⟩)

/-- When `ν` is concentrated on a single abstract state `st`, `sc.Holds` reduces to the pointwise
marginal bound against `sc.slack * sc.lawAt st`. -/
theorem holds_iff_of_single {α : Type*} (sc : SeedConstraint Seed State)
    {seedOf : α → Seed} {stateOf : α → State} {ν : PMF α} {st : State}
    (hst : ∀ t ∈ ν.support, stateOf t = st) :
    sc.Holds seedOf stateOf ν ↔ ∀ θ, (ν.map seedOf) θ ≤ sc.slack * sc.lawAt st θ := by
  cases sc with
  | unconditional _ _ => exact Iff.rfl
  | stateConditional _ _ =>
    refine ⟨fun h => h st hst, fun h st' hst' θ => ?_⟩
    obtain ⟨t₀, ht₀⟩ := ν.support_nonempty
    obtain rfl : st' = st := (hst' t₀ ht₀).symm.trans (hst t₀ ht₀)
    exact h θ

private theorem holds_unit {α : Type*} {sc : SeedConstraint Unit State} (hs : 1 ≤ sc.slack)
    (seedOf : α → Unit) (stateOf : α → State) (ν : PMF α) : sc.Holds seedOf stateOf ν := by
  have hone (p : PMF Unit) : p () = 1 := by
    simpa only [tsum_eq_single () fun u hu => absurd (Subsingleton.elim u ()) hu] using p.tsum_coe
  cases sc with
  | unconditional law slack =>
    intro ⟨⟩
    rw [hone law, mul_one]
    exact ((ν.map seedOf).coe_le_one ()).trans hs
  | stateConditional law slack =>
    intro st _ ⟨⟩
    rw [hone (law st), mul_one]
    exact ((ν.map seedOf).coe_le_one ()).trans hs

end SeedConstraint

/-- Single-state concentration guard: whenever `singleState` holds, `ν` is supported on a single
abstract state. -/
@[expose] def SingleStateSupport {α : Type*} {State : Type u}
    (stateOf : α → State) (singleState : Prop) (ν : PMF α) : Prop :=
  singleState → ∃ st, ∀ t ∈ ν.support, stateOf t = st

theorem SingleStateSupport.map {α β : Type*} {State : Type u}
    {stateA : α → State} {stateB : β → State} {singleState : Prop} {ν : PMF α}
    (g : α → β) (hg : ∀ a, stateB (g a) = stateA a)
    (h : SingleStateSupport stateA singleState ν) :
    SingleStateSupport stateB singleState (ν.map g) := fun hs =>
  let ⟨st, hst⟩ := h hs
  ⟨st, fun _ hb =>
    let ⟨a, ha, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
    heq ▸ (hg a).trans (hst a ha)⟩

/-! ### Kernel transport lemmas -/

/-- Pushing a lifted kernel `a ↦ (μ (proj a)).map (lift a)` forward along `f` equals pushing
`(ν.map proj).bind μ` forward along `g`, whenever `f (lift a c) = g c`. -/
theorem map_bind_map_eq {α β γ δ ε : Type*} (ν : PMF α) (proj : α → β)
    (μ : β → PMF γ) (lift : α → γ → δ) (f : δ → ε) (g : γ → ε)
    (hfg : ∀ a c, f (lift a c) = g c) :
    (ν.bind fun a => (μ (proj a)).map (lift a)).map f = ((ν.map proj).bind μ).map g := by
  rw [PMF.map_bind, PMF.map_bind, PMF.bind_map]
  exact congrArg (ν.bind ·) (funext fun a => PMF.map_map_eq_map (μ (proj a)) (hfg a))

/-- Expected-amortized left-hand side transports identically across a projected-and-lifted
kernel. -/
theorem tsum_bind_map_amortized {α β γ δ : Type*} (ν : PMF α) (proj : α → β)
    (μ : β → PMF γ) (lift : α → γ → δ)
    (T : β → ℝ≥0∞) (T' : α → ℝ≥0∞) (Φ : γ → ℝ≥0∞) (Φ' : δ → ℝ≥0∞)
    (hT : ∀ a ∈ ν.support, T' a = T (proj a))
    (hΦ : ∀ a ∈ ν.support, ∀ c ∈ (μ (proj a)).support, Φ' (lift a c) = Φ c) :
    (∑' a, ν a * (T' a + ∑' d, ((μ (proj a)).map (lift a)) d * Φ' d)) =
      ∑' b, (ν.map proj) b * (T b + ∑' c, μ b c * Φ c) := by
  rw [Probability.PMF.tsum_map_mul]
  refine Probability.PMF.tsum_mul_congr_support ν fun a ha => ?_
  rw [hT a ha, Probability.PMF.tsum_map_mul]
  exact congrArg (T (proj a) + ·) (Probability.PMF.tsum_mul_congr_support _ (hΦ a ha))

/-! ### Functional step lifting (`step_ofFn`) and deterministic step embedding (`step_ofDet`) -/

section StepLifting

variable {D : StateTransitionSpec.{u, v, z}}
  {Seed : Type s} {Machine : Type w} {Out : Type o_u}

/-- Lift a single-state functional `step_exec` proof on `PMF (Seed × Machine)` (under
`[D.HasStepFn stepFn]`) to the relational coupled `step_exec` obligation with `singleState := True`.
-/
theorem step_ofFn {stepFn : (st : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    (sc : SeedConstraint Seed D.State)
    (potential : Seed → Machine → ℕ) (charge : D.State → D.Op → ℕ) (o : D.Op)
    (outSeed : Out → Seed) (outState : Out → D.State) (outMachine : Out → Machine)
    (liftOut : D.State → Seed × Machine → Out)
    (Pre : D.State → Seed × Machine → Prop)
    (DetStep : D.State → Seed × Machine → PMF (Seed × Machine) → ℝ≥0∞ → Prop)
    (RelStep : CoupledState Seed D.State Machine → PMF Out → ℝ≥0∞ → Prop)
    (hlift_step : ∀ {st : D.State} {t : CoupledState Seed D.State Machine}
      {μ_p : PMF (Seed × Machine)} {T_p : ℝ≥0∞},
      t.state = st → DetStep st t.proj μ_p T_p → RelStep t (μ_p.map (liftOut st)) T_p)
    (ν : PMF (CoupledState Seed D.State Machine))
    (hsingle : SingleStateSupport CoupledState.state True ν)
    (hseed : sc.Holds CoupledState.seed CoupledState.state ν)
    (hsupp : ∀ t ∈ ν.support, D.valid t.state o ∧ Pre t.state t.proj)
    (hf_step : ∀ (st : D.State) (ν_det : PMF (Seed × Machine)),
      D.valid st o →
      (∀ θ, (ν_det.map Prod.fst) θ ≤ sc.slack * sc.lawAt st θ) →
      (∀ p ∈ ν_det.support, Pre st p) →
      ∃ (μ_det : Seed × Machine → PMF (Seed × Machine)) (T_det : Seed × Machine → ℝ≥0∞),
        (∀ p ∈ ν_det.support, DetStep st p (μ_det p) (T_det p)) ∧
        (∀ θ', ((ν_det.bind μ_det).map Prod.fst) θ' ≤ sc.slack * sc.lawAt (D.stepFn st o).1 θ') ∧
        (∑' p, ν_det p * (T_det p + ∑' q, μ_det p q * (potential q.1 q.2 : ℝ≥0∞))) ≤
          (charge st o : ℝ≥0∞) + ∑' p, ν_det p * (potential p.1 p.2 : ℝ≥0∞))
    (hseed_out : ∀ st q, outSeed (liftOut st q) = q.1 := by intros; rfl)
    (hstate_out : ∀ st q, outState (liftOut st q) = (D.stepFn st o).1 := by intros; rfl)
    (hmachine_out : ∀ st q, outMachine (liftOut st q) = q.2 := by intros; rfl) :
    ∃ (μ_step : CoupledState Seed D.State Machine → PMF Out)
      (T_step : CoupledState Seed D.State Machine → ℝ≥0∞),
      (∀ t ∈ ν.support, RelStep t (μ_step t) (T_step t)) ∧
      sc.Holds outSeed outState (ν.bind μ_step) ∧
      SingleStateSupport outState True (ν.bind μ_step) ∧
      (∑' t, ν t * (T_step t +
          ∑' q, μ_step t q * (potential (outSeed q) (outMachine q) : ℝ≥0∞))) ≤
        ∑' t, ν t * ((charge t.state o : ℝ≥0∞) + (potential t.seed t.data : ℝ≥0∞)) := by
  obtain ⟨st, hst⟩ := hsingle trivial
  obtain ⟨t₀, ht₀⟩ := ν.support_nonempty
  let ν_det : PMF (Seed × Machine) := ν.map CoupledState.proj
  have hseed_det : ∀ θ, (ν_det.map Prod.fst) θ ≤ sc.slack * sc.lawAt st θ := fun θ => by
    rw [PMF.map_comp]
    exact (sc.holds_iff_of_single hst).mp hseed θ
  have hsupp_det : ∀ p ∈ ν_det.support, Pre st p := fun _ hp =>
    let ⟨t, ht, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    heq ▸ hst t ht ▸ (hsupp t ht).2
  obtain ⟨μ_det, T_det, hstep_det, hseed_det', hamort_det⟩ :=
    hf_step st ν_det (hst t₀ ht₀ ▸ (hsupp t₀ ht₀).1) hseed_det hsupp_det
  let μ_step : CoupledState Seed D.State Machine → PMF Out :=
    fun t => (μ_det t.proj).map (liftOut st)
  have hstate_post : ∀ q ∈ (ν.bind μ_step).support, outState q = (D.stepFn st o).1 :=
    Cslib.Probability.PMF.forall_mem_support_bind.mpr fun _ _ _ hq =>
      let ⟨p, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
      heq ▸ hstate_out st p
  refine ⟨μ_step, fun t => T_det t.proj,
    fun t ht => hlift_step (hst t ht)
      (hstep_det t.proj ((PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩)),
    (sc.holds_iff_of_single hstate_post).mpr fun θ' => by
      rw [map_bind_map_eq ν CoupledState.proj μ_det (fun _ => liftOut st) outSeed Prod.fst
        (fun _ => hseed_out st)]
      exact hseed_det' θ',
    (fun _ => ⟨_, hstate_post⟩), ?_⟩
  rw [tsum_bind_map_amortized ν CoupledState.proj μ_det (fun _ => liftOut st) T_det
    (fun t => T_det t.proj) (fun q => (potential q.1 q.2 : ℝ≥0∞))
    (fun q => (potential (outSeed q) (outMachine q) : ℝ≥0∞))
    (fun _ _ => rfl) (fun _ _ q _ => by rw [hseed_out, hmachine_out])]
  refine hamort_det.trans_eq ?_
  rw [Probability.PMF.tsum_map_mul]
  exact (Probability.PMF.tsum_mul_add_of_support ν fun t ht => by rw [hst t ht]).symm

/-- Embed a deterministic amortized single-step proof into the seed-coupled randomized step
obligation with `Seed := Unit`, `seedLaw := PMF.pure ()`, and `1 ≤ sc.slack`. -/
theorem step_ofDet (sc : SeedConstraint Unit D.State) (hs : 1 ≤ sc.slack)
    (outSeed : Out → Unit) (outState : Out → D.State) (outMachine : Out → Machine)
    (potential : Machine → ℕ) (charge : D.State → D.Op → ℕ) (o : D.Op)
    (mkOut : D.State → Machine → D.Result o → Out)
    (Pre : D.State → Machine → Prop)
    (DetCond : D.State → Machine → Machine → D.State → D.Result o → ℕ → Prop)
    (ν : PMF (CoupledState Unit D.State Machine))
    (hsupp : ∀ t ∈ ν.support, Pre t.state t.data)
    (hdet : ∀ {st : D.State} {m : Machine}, Pre st m →
      ∃ (y : Machine) (st' : D.State) (a : D.Result o) (n : ℕ),
        DetCond st m y st' a n ∧ n + potential y ≤ charge st o + potential m)
    (hmachine_out : ∀ st' y a, outMachine (mkOut st' y a) = y := by intros; rfl) :
    ∃ (μ_step : CoupledState Unit D.State Machine → PMF Out)
      (T_step : CoupledState Unit D.State Machine → ℝ≥0∞),
      (∀ t ∈ ν.support, ∃ (y : Machine) (st' : D.State) (a : D.Result o) (n : ℕ),
        μ_step t = PMF.pure (mkOut st' y a) ∧ T_step t = (n : ℝ≥0∞) ∧
        DetCond t.state t.data y st' a n) ∧
      sc.Holds outSeed outState (ν.bind μ_step) ∧
      SingleStateSupport outState False (ν.bind μ_step) ∧
      (∑' t, ν t * (T_step t +
          ∑' q, μ_step t q * (potential (outMachine q) : ℝ≥0∞))) ≤
        ∑' t, ν t * ((charge t.state o : ℝ≥0∞) + (potential t.data : ℝ≥0∞)) := by
  classical
  obtain ⟨t₀, ht₀⟩ := ν.support_nonempty
  obtain ⟨y₀, st'₀, a₀, _, _, _⟩ := hdet (hsupp t₀ ht₀)
  have hwit : ∀ t : CoupledState Unit D.State Machine,
      ∃ (out : Out) (n : ℕ),
        t ∈ ν.support → ∃ y st' a,
          out = mkOut st' y a ∧ DetCond t.state t.data y st' a n ∧
          n + potential y ≤ charge t.state o + potential t.data := fun t => by
    by_cases ht : t ∈ ν.support
    · obtain ⟨y, st', a, n, hcond, hpot⟩ := hdet (hsupp t ht)
      exact ⟨mkOut st' y a, n, fun _ => ⟨y, st', a, rfl, hcond, hpot⟩⟩
    · exact ⟨mkOut st'₀ y₀ a₀, 0, fun h => absurd h ht⟩
  choose out n hspec using hwit
  refine ⟨fun t => PMF.pure (out t), fun t => (n t : ℝ≥0∞), fun t ht => ?_,
    SeedConstraint.holds_unit hs _ _ _, nofun,
    Probability.PMF.tsum_mul_mono_support ν fun t ht => ?_⟩
  · obtain ⟨y, st', a, hout, hcond, _⟩ := hspec t ht
    exact ⟨y, st', a, n t, hout ▸ rfl, rfl, hcond⟩
  · obtain ⟨y, st', a, hout, _, hpot⟩ := hspec t ht
    simp only [Probability.PMF.tsum_pure_mul, hout, hmachine_out]
    exact_mod_cast hpot

end StepLifting

/-! ### Generic multi-operation distributional execution relations -/

/-- Demonic trajectory admissibility along `ops`: at every reachable state, both `D.valid` and
`stepPre` hold. -/
@[expose] def ValidStepSeq (D : StateTransitionSpec.{u, v, z})
    (stepPre : D.State → D.Op → Prop) : D.State → List D.Op → Prop
  | _, [] => True
  | st, o :: os =>
    D.valid st o ∧ stepPre st o ∧ ∀ st' a, D.step st o st' a → ValidStepSeq D stepPre st' os

theorem validStepSeq_iff_validOpSeq (D : StateTransitionSpec.{u, v, z})
    {stepPre : D.State → D.Op → Prop} (hpre : ∀ st o, stepPre st o)
    (st : D.State) (ops : List D.Op) :
    ValidStepSeq D stepPre st ops ↔ D.ValidOpSeq st ops := by
  induction ops generalizing st with
  | nil => exact Iff.rfl
  | cons o os ih =>
    simp only [ValidStepSeq, StateTransitionSpec.ValidOpSeq, hpre, true_and]
    exact and_congr_right fun _ => forall₃_congr fun st' _ _ => ih st'

/-- Generic relational multi-operation distributional execution relation over
`CoupledState Seed D.State Machine`. At each operation `o`, `stepExec` certifies the machine step
from `t.data` to the `data` marginal of `μ_step t` with expected cost `T_step t`, and every
supported outcome `q` witnesses some `a : D.Result o` satisfying `D.step t.state o q.state a` and
`post o t.data q.seed q.state q.data a`. -/
inductive ExecSteps {D : StateTransitionSpec.{u, v, z}} {Seed : Type s} {Machine : Type w}
    (charge : D.State → D.Op → ℕ)
    (stepExec : D.State → D.Op → Machine → PMF Machine → ℝ≥0∞ → Prop)
    (post : (o : D.Op) → Machine → Seed → D.State → Machine → D.Result o → Prop) :
    List D.Op → PMF (CoupledState Seed D.State Machine) →
      PMF (CoupledState Seed D.State Machine) → ℝ≥0∞ → ℝ≥0∞ → Prop where
  | nil (ν : PMF (CoupledState Seed D.State Machine)) :
      ExecSteps charge stepExec post [] ν ν 0 0
  | cons {o : D.Op} {ops : List D.Op}
      {ν ν_final : PMF (CoupledState Seed D.State Machine)}
      {μ_step : CoupledState Seed D.State Machine → PMF (CoupledState Seed D.State Machine)}
      {T_step : CoupledState Seed D.State Machine → ℝ≥0∞} {T_rest C_rest : ℝ≥0∞} :
      (∀ t ∈ ν.support,
        stepExec t.state o t.data ((μ_step t).map CoupledState.data) (T_step t) ∧
        ∀ q ∈ (μ_step t).support, ∃ a : D.Result o,
          D.step t.state o q.state a ∧ post o t.data q.seed q.state q.data a) →
      ExecSteps charge stepExec post ops (ν.bind μ_step) ν_final T_rest C_rest →
      ExecSteps charge stepExec post (o :: ops) ν ν_final
        ((∑' t, ν t * T_step t) + T_rest)
        ((∑' t, ν t * (charge t.state o : ℝ≥0∞)) + C_rest)

/-- Generic functional multi-operation distributional execution relation over `Seed × Machine` for
a deterministic specification `[D.HasStepFn stepFn]`. -/
inductive ExecStepsOfFn {D : StateTransitionSpec.{u, v, z}} {Seed : Type s} {Machine : Type w}
    {stepFn : (st : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    (stepExec : D.State → D.Op → Machine → PMF Machine → ℝ≥0∞ → Prop)
    (post : (o : D.Op) → Machine → Seed → D.State → Machine → D.Result o → Prop) :
    D.State → List D.Op → PMF (Seed × Machine) → PMF (Seed × Machine) → ℝ≥0∞ → Prop where
  | nil (st : D.State) (ν : PMF (Seed × Machine)) :
      ExecStepsOfFn stepExec post st [] ν ν 0
  | cons {st : D.State} {o : D.Op} {ops : List D.Op}
      {ν ν_final : PMF (Seed × Machine)}
      {μ_step : Seed × Machine → PMF (Seed × Machine)}
      {T_step : Seed × Machine → ℝ≥0∞} {T_rest : ℝ≥0∞} :
      (∀ p ∈ ν.support,
        stepExec st o p.2 ((μ_step p).map Prod.snd) (T_step p) ∧
        ∀ q ∈ (μ_step p).support,
          post o p.2 q.1 (D.stepFn st o).1 q.2 (D.stepFn st o).2) →
      ExecStepsOfFn stepExec post (D.stepFn st o).1 ops (ν.bind μ_step) ν_final T_rest →
      ExecStepsOfFn stepExec post st (o :: ops) ν ν_final ((∑' p, ν p * T_step p) + T_rest)

/-- Project a relational `ExecSteps` derivation to `ExecStepsOfFn` when `[D.HasStepFn stepFn]` and
the initial coupled distribution is concentrated on a single abstract state `st`. -/
theorem ExecSteps.toOfFn {D : StateTransitionSpec.{u, v, z}}
    {stepFn : (st : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    {Seed : Type s} {Machine : Type w}
    {charge : D.State → D.Op → ℕ}
    {stepExec : D.State → D.Op → Machine → PMF Machine → ℝ≥0∞ → Prop}
    {post : (o : D.Op) → Machine → Seed → D.State → Machine → D.Result o → Prop}
    {st : D.State} {ops : List D.Op}
    {ν_rel ν_final : PMF (CoupledState Seed D.State Machine)} {T_ops C_ops : ℝ≥0∞}
    (hex : ExecSteps charge stepExec post ops ν_rel ν_final T_ops C_ops)
    (hs : ∀ t ∈ ν_rel.support, t.state = st) :
    ExecStepsOfFn stepExec post st ops
      (ν_rel.map CoupledState.proj) (ν_final.map CoupledState.proj) T_ops ∧
    C_ops = (D.totalCost charge st ops : ℝ≥0∞) ∧
    ∀ q ∈ ν_final.support, q.state = (D.run st ops).1 := by
  induction hex generalizing st with
  | nil _ => exact ⟨.nil st _, by simp, hs⟩
  | @cons o ops ν_rel ν_final μ_step T_step T_rest C_rest hstep _ ih =>
    let μ_det : Seed × Machine → PMF (Seed × Machine) :=
      fun p => (μ_step (CoupledState.lift st p)).map CoupledState.proj
    let T_det : Seed × Machine → ℝ≥0∞ := fun p => T_step (CoupledState.lift st p)
    have hlift_proj : ∀ t ∈ ν_rel.support, CoupledState.lift st t.proj = t := by
      rintro ⟨θ, s', m⟩ ht
      exact congrArg (CoupledState.mk θ · m) (hs _ ht).symm
    have hs₁ : ∀ q ∈ (ν_rel.bind μ_step).support, q.state = (D.stepFn st o).1 :=
      Probability.PMF.forall_mem_support_bind.mpr fun t ht q hq => by
        obtain ⟨a, hstep_a, _⟩ := (hstep t ht).2 q hq
        rw [hs t ht] at hstep_a
        exact congrArg Prod.fst ((D.step_iff_stepFn st o q.state a).mp hstep_a)
    have hbind : (ν_rel.map CoupledState.proj).bind μ_det =
        (ν_rel.bind μ_step).map CoupledState.proj := by
      rw [PMF.bind_map, PMF.map_bind]
      exact Probability.PMF.bind_congr_on_support ν_rel _ _ fun t ht =>
        congrArg (fun x => (μ_step x).map CoupledState.proj) (hlift_proj t ht)
    have hT : (∑' p, (ν_rel.map CoupledState.proj) p * T_det p) =
        ∑' t, ν_rel t * T_step t := by
      rw [Probability.PMF.tsum_map_mul]
      exact Probability.PMF.tsum_mul_congr_support ν_rel fun t ht =>
        congrArg T_step (hlift_proj t ht)
    have hC : (∑' t, ν_rel t * (charge t.state o : ℝ≥0∞)) = (charge st o : ℝ≥0∞) :=
      Probability.PMF.tsum_mul_eq_const_of_support ν_rel fun t ht => by rw [hs t ht]
    have hstep_det : ∀ p ∈ (ν_rel.map CoupledState.proj).support,
        stepExec st o p.2 ((μ_det p).map Prod.snd) (T_det p) ∧
        ∀ q ∈ (μ_det p).support,
          post o p.2 q.1 (D.stepFn st o).1 q.2 (D.stepFn st o).2 := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
      obtain ⟨he_rel, hq_rel⟩ := hstep t ht
      have hlift_eq := hlift_proj t ht
      refine ⟨?_, fun q hq => ?_⟩
      · dsimp only [μ_det, T_det]
        rw [hlift_eq, PMF.map_comp, ← hs t ht]
        exact he_rel
      · dsimp only [μ_det] at hq
        rw [hlift_eq] at hq
        obtain ⟨q_rel, hq_mem, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
        obtain ⟨a, hstep_a, hpost⟩ := hq_rel q_rel hq_mem
        rw [hs t ht] at hstep_a
        obtain ⟨hs', ha⟩ :=
          Prod.ext_iff.mp ((D.step_iff_stepFn st o q_rel.state a).mp hstep_a)
        exact hs' ▸ ha ▸ hpost
    obtain ⟨hex_rest, hC_rest, hs_final⟩ := ih hs₁
    exact ⟨hT ▸ .cons hstep_det (hbind ▸ hex_rest),
      by simp only [hC, hC_rest, StateTransitionSpec.totalCost_cons, Nat.cast_add],
      fun q hq => by simpa only [StateTransitionSpec.run_cons] using hs_final q hq⟩

/-! ### Generic expected-amortized sequence telescopes -/

section SequenceTelescope

variable {D : StateTransitionSpec.{u, v, z}} {Seed : Type s} {Machine : Type w}
  (sc : SeedConstraint Seed D.State)
  (rep : Seed → D.State → Machine → Prop) (potential : Seed → Machine → ℕ)
  (exec : List D.Op → PMF (CoupledState Seed D.State Machine) →
    PMF (CoupledState Seed D.State Machine) → ℝ≥0∞ → ℝ≥0∞ → Prop)

/-- Expected-amortized sequence telescope conclusion on `ops` starting from `ν` with initial
expected potential `Φ₀`. -/
abbrev AmortizedSeq (ops : List D.Op) (ν : PMF (CoupledState Seed D.State Machine))
    (Φ₀ : ℝ≥0∞) : Prop :=
  ∃ (ν_final : PMF (CoupledState Seed D.State Machine)) (T_ops C_ops : ℝ≥0∞),
    exec ops ν ν_final T_ops C_ops ∧
    sc.Holds CoupledState.seed CoupledState.state ν_final ∧
    (∀ q ∈ ν_final.support, rep q.seed q.state q.data) ∧
    T_ops + (∑' q, ν_final q * (potential q.seed q.data : ℝ≥0∞)) ≤ C_ops + Φ₀

/-- **Generic multi-operation expected-amortized telescope (`steps_expected_amortized`).**
Telescopes a seed-coupled single-step certificate along any trajectory-admissible operation list
`ops` via `expectedAmortizedSequence`, directly constructing the model's `exec`. -/
theorem steps_expected_amortized (singleState : Prop) (charge : D.State → D.Op → ℕ)
    (prepare : D.Op → Machine → Machine) (stepPre : D.State → D.Op → Prop)
    (argPre : D.Op → Machine → Prop)
    (StepCond : (o : D.Op) → CoupledState Seed D.State Machine →
      PMF (CoupledState Seed D.State Machine) → ℝ≥0∞ → Prop)
    (hstep_post : ∀ {o t μ_t T_t}, StepCond o t μ_t T_t →
      ∀ q ∈ μ_t.support, ∃ a : D.Result o,
        D.step t.state o q.state a ∧ rep q.seed q.state q.data)
    (hprep_rep : ∀ {θ st o x}, rep θ st x → D.valid st o → rep θ st (prepare o x))
    (hprep_pot : ∀ {θ st o x}, rep θ st x → potential θ (prepare o x) = potential θ x)
    (hprep_arg : ∀ o x, argPre o (prepare o x))
    (hstep_exec : ∀ (o : D.Op) (ν : PMF (CoupledState Seed D.State Machine)),
      SingleStateSupport CoupledState.state singleState ν →
      sc.Holds CoupledState.seed CoupledState.state ν →
      (∀ t ∈ ν.support,
        D.valid t.state o ∧ rep t.seed t.state t.data ∧
        argPre o t.data ∧ stepPre t.state o) →
      ∃ (μ_step : CoupledState Seed D.State Machine → PMF (CoupledState Seed D.State Machine))
        (T_step : CoupledState Seed D.State Machine → ℝ≥0∞),
        (∀ t ∈ ν.support, StepCond o t (μ_step t) (T_step t)) ∧
        sc.Holds CoupledState.seed CoupledState.state (ν.bind μ_step) ∧
        SingleStateSupport CoupledState.state singleState (ν.bind μ_step) ∧
        (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (potential q.seed q.data : ℝ≥0∞))) ≤
          ∑' t, ν t * ((charge t.state o : ℝ≥0∞) + (potential t.seed t.data : ℝ≥0∞)))
    (empty : ∀ ν, exec [] ν ν 0 0)
    (extend : ∀ {o os ν ν_final}
      {μ_op : CoupledState Seed D.State Machine → PMF (CoupledState Seed D.State Machine)}
      {T_op : CoupledState Seed D.State Machine → ℝ≥0∞} {T_rest C_rest : ℝ≥0∞},
      (∀ t ∈ ν.support, StepCond o ⟨t.seed, t.state, prepare o t.data⟩ (μ_op t) (T_op t)) →
      exec os (ν.bind μ_op) ν_final T_rest C_rest →
      exec (o :: os) ν ν_final
        ((∑' t, ν t * T_op t) + T_rest)
        ((∑' t, ν t * (charge t.state o : ℝ≥0∞)) + C_rest))
    (ops : List D.Op) (ν : PMF (CoupledState Seed D.State Machine))
    (hv : ∀ t ∈ ν.support, ValidStepSeq D stepPre t.state ops)
    (hseed : sc.Holds CoupledState.seed CoupledState.state ν)
    (hrep : ∀ t ∈ ν.support, rep t.seed t.state t.data)
    (hsingle : SingleStateSupport CoupledState.state singleState ν) :
    AmortizedSeq sc rep potential exec ops ν
      (∑' t, ν t * (potential t.seed t.data : ℝ≥0∞)) := by
  let inv (rem : List D.Op) (μ : PMF (CoupledState Seed D.State Machine)) : Prop :=
    (∀ t ∈ μ.support, ValidStepSeq D stepPre t.state rem) ∧
    sc.Holds CoupledState.seed CoupledState.state μ ∧
    (∀ t ∈ μ.support, rep t.seed t.state t.data) ∧
    SingleStateSupport CoupledState.state singleState μ
  have advance : ∀ o os μ, inv (o :: os) μ →
      ∃ ν₁ T₁ C₁, inv os ν₁ ∧
        T₁ + (∑' q, ν₁ q * (potential q.seed q.data : ℝ≥0∞)) ≤
          C₁ + ∑' t, μ t * (potential t.seed t.data : ℝ≥0∞) ∧
        ∀ ν_final T_rest C_rest, exec os ν₁ ν_final T_rest C_rest →
          exec (o :: os) μ ν_final (T₁ + T_rest) (C₁ + C_rest) := by
    rintro o os μ ⟨hv_μ, hseed_μ, hrep_μ, hsingle_μ⟩
    let prepMap (t : CoupledState Seed D.State Machine) : CoupledState Seed D.State Machine :=
      ⟨t.seed, t.state, prepare o t.data⟩
    let μ_prep : PMF (CoupledState Seed D.State Machine) := μ.map prepMap
    have hsupp_prep : ∀ t' ∈ μ_prep.support,
        D.valid t'.state o ∧ rep t'.seed t'.state t'.data ∧
        argPre o t'.data ∧ stepPre t'.state o := fun _ ht' => by
      obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht'
      obtain ⟨hvo, hpre_o, _⟩ := hv_μ t ht
      exact ⟨hvo, hprep_rep (hrep_μ t ht) hvo, hprep_arg o _, hpre_o⟩
    obtain ⟨μ_step, T_step, hstep, hseed₁, hsingle₁, hamort₁⟩ :=
      hstep_exec o μ_prep (hsingle_μ.map prepMap fun _ => rfl)
        (hseed_μ.map prepMap (fun _ => rfl) (fun _ => rfl)) hsupp_prep
    let μ_op (t : CoupledState Seed D.State Machine) := μ_step (prepMap t)
    let T_op (t : CoupledState Seed D.State Machine) := T_step (prepMap t)
    let ν₁ : PMF (CoupledState Seed D.State Machine) := μ.bind μ_op
    have hν₁_eq : ν₁ = μ_prep.bind μ_step := (PMF.bind_map μ prepMap μ_step).symm
    have hmem_prep {t} (ht : t ∈ μ.support) : prepMap t ∈ μ_prep.support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩
    have hnext₁ : ∀ q ∈ ν₁.support,
        ValidStepSeq D stepPre q.state os ∧ rep q.seed q.state q.data :=
      Cslib.Probability.PMF.forall_mem_support_bind.mpr fun t ht q hq => by
        obtain ⟨a, hstep_a, hrep_q⟩ := hstep_post (hstep (prepMap t) (hmem_prep ht)) q hq
        obtain ⟨_, _, hv_rest⟩ := hv_μ t ht
        exact ⟨hv_rest _ a hstep_a, hrep_q⟩
    refine ⟨ν₁, ∑' t, μ t * T_op t, ∑' t, μ t * (charge t.state o : ℝ≥0∞),
      ⟨fun q hq => (hnext₁ q hq).1, hν₁_eq ▸ hseed₁, fun q hq => (hnext₁ q hq).2,
        hν₁_eq ▸ hsingle₁⟩, ?_,
      fun _ _ _ hrest => extend (fun t ht => hstep (prepMap t) (hmem_prep ht)) hrest⟩
    exact Cslib.DataStructure.expectedAmortizedStep_precompose μ prepMap μ_step T_step
      (fun t => (charge t.state o : ℝ≥0∞))
      (fun t => (potential t.seed t.data : ℝ≥0∞))
      (fun t ht => by dsimp only [prepMap]; rw [hprep_pot (hrep_μ t ht)]) hamort₁
  obtain ⟨ν_final, T_ops, C_ops, hex, ⟨_, hseed_f, hrep_f, _⟩, hamort⟩ :=
    Cslib.DataStructure.expectedAmortizedSequence
      (fun μ => ∑' q, μ q * (potential q.seed q.data : ℝ≥0∞))
      inv exec empty advance ops ν ⟨hv, hseed, hrep, hsingle⟩
  exact ⟨ν_final, T_ops, C_ops, hex, hseed_f, hrep_f, hamort⟩

/-- Lift a single-state distribution `ν : PMF (Seed × Machine)` at abstract state `st` to
`ν.map (CoupledState.lift st)` and apply a relational sequence telescope `hsteps`. -/
theorem steps_expected_amortized_of_single (singleState : Prop) {st : D.State} (ops : List D.Op)
    (ν : PMF (Seed × Machine))
    (hseed : ∀ θ, (ν.map Prod.fst) θ ≤ sc.slack * sc.lawAt st θ)
    (hrep : ∀ p ∈ ν.support, rep p.1 st p.2)
    (hsteps : ∀ (ν_rel : PMF (CoupledState Seed D.State Machine)),
      (∀ t ∈ ν_rel.support, t.state = st) →
      sc.Holds CoupledState.seed CoupledState.state ν_rel →
      (∀ t ∈ ν_rel.support, rep t.seed t.state t.data) →
      SingleStateSupport CoupledState.state singleState ν_rel →
      AmortizedSeq sc rep potential exec ops ν_rel
        (∑' t, ν_rel t * (potential t.seed t.data : ℝ≥0∞))) :
    let ν_rel : PMF (CoupledState Seed D.State Machine) := ν.map (CoupledState.lift st)
    (∀ t ∈ ν_rel.support, t.state = st) ∧
    AmortizedSeq sc rep potential exec ops ν_rel (∑' p, ν p * (potential p.1 p.2 : ℝ≥0∞)) := by
  let ν_rel : PMF (CoupledState Seed D.State Machine) := ν.map (CoupledState.lift st)
  have hst : ∀ t ∈ ν_rel.support, t.state = st := fun _ ht =>
    let ⟨_, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    heq ▸ rfl
  have hseed_rel : sc.Holds CoupledState.seed CoupledState.state ν_rel :=
    (sc.holds_iff_of_single hst).mpr fun θ => by
      dsimp only [ν_rel]
      rw [PMF.map_comp]
      exact hseed θ
  have hrep_rel : ∀ t ∈ ν_rel.support, rep t.seed t.state t.data := fun _ ht =>
    let ⟨p, hp, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    heq ▸ hrep p hp
  obtain ⟨ν_final, T_ops, C_ops, hex, hseed_f, hrep_f, hamort⟩ :=
    hsteps ν_rel hst hseed_rel hrep_rel (fun _ => ⟨st, hst⟩)
  rw [Probability.PMF.tsum_map_mul] at hamort
  exact ⟨hst, ν_final, T_ops, C_ops, hex, hseed_f, hrep_f, hamort⟩

end SequenceTelescope

/-- Specialize a relational `ExecSteps` sequence telescope `hsteps` to a functional specification
`[D.HasStepFn stepFn]` over `PMF (Seed × Machine)` via `ExecSteps.toOfFn`. -/
theorem steps_expected_amortized_ofFn {D : StateTransitionSpec.{u, v, z}}
    {Seed : Type s} {Machine : Type w}
    {stepFn : (st : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn stepFn]
    (sc : SeedConstraint Seed D.State)
    (rep : Seed → D.State → Machine → Prop) (potential : Seed → Machine → ℕ)
    {charge : D.State → D.Op → ℕ}
    {stepExec : D.State → D.Op → Machine → PMF Machine → ℝ≥0∞ → Prop}
    {post : (o : D.Op) → Machine → Seed → D.State → Machine → D.Result o → Prop}
    (singleState : Prop) {st : D.State} (ops : List D.Op) (ν : PMF (Seed × Machine))
    (hseed : ∀ θ, (ν.map Prod.fst) θ ≤ sc.slack * sc.lawAt st θ)
    (hrep : ∀ p ∈ ν.support, rep p.1 st p.2)
    (hsteps : ∀ (ν_rel : PMF (CoupledState Seed D.State Machine)),
      (∀ t ∈ ν_rel.support, t.state = st) →
      sc.Holds CoupledState.seed CoupledState.state ν_rel →
      (∀ t ∈ ν_rel.support, rep t.seed t.state t.data) →
      SingleStateSupport CoupledState.state singleState ν_rel →
      AmortizedSeq sc rep potential (ExecSteps charge stepExec post) ops ν_rel
        (∑' t, ν_rel t * (potential t.seed t.data : ℝ≥0∞))) :
    ∃ (ν_final : PMF (Seed × Machine)) (T_ops : ℝ≥0∞),
      ExecStepsOfFn stepExec post st ops ν ν_final T_ops ∧
      (∀ θ, (ν_final.map Prod.fst) θ ≤ sc.slack * sc.lawAt (D.run st ops).1 θ) ∧
      (∀ p ∈ ν_final.support, rep p.1 (D.run st ops).1 p.2) ∧
      T_ops + (∑' q, ν_final q * (potential q.1 q.2 : ℝ≥0∞)) ≤
        (D.totalCost charge st ops : ℝ≥0∞) + ∑' p, ν p * (potential p.1 p.2 : ℝ≥0∞) := by
  obtain ⟨hs₀, ν_final_rel, T_ops, _, hex_rel, hseed_f, hrep_f, hamort⟩ :=
    steps_expected_amortized_of_single sc rep potential (ExecSteps charge stepExec post)
      singleState ops ν hseed hrep hsteps
  obtain ⟨hex_det, rfl, hs_final⟩ := hex_rel.toOfFn hs₀
  have hproj_lift : (ν.map (CoupledState.lift st)).map CoupledState.proj = ν :=
    PMF.map_map_eq_self ν fun _ => rfl
  refine ⟨ν_final_rel.map CoupledState.proj, T_ops, hproj_lift ▸ hex_det, fun θ => ?_,
    fun _ hp => ?_, by rwa [Probability.PMF.tsum_map_mul]⟩
  · rw [PMF.map_comp]
    exact (sc.holds_iff_of_single hs_final).mp hseed_f θ
  · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
    exact hs_final q hq ▸ hrep_f q hq

/-- Combine an initial potential upper bound `Φ(p) ≤ initPotential` on `ν₀.support` with a sequence
amortization inequality `T_ops + Φ_final ≤ C_ops + E_{ν₀}[Φ]` to obtain the end-to-end bound
`initTime + T_ops + Φ_final ≤ initTime + initPotential + C_ops`. -/
theorem init_amortized_le {α : Type*} {initTime T_ops C_ops Φ_final : ℝ≥0∞} {initPotential : ℕ}
    (ν₀ : PMF α) (pot : α → ℕ)
    (hpot₀ : ∀ p ∈ ν₀.support, pot p ≤ initPotential)
    (hamort : T_ops + Φ_final ≤ C_ops + ∑' p, ν₀ p * (pot p : ℝ≥0∞)) :
    initTime + T_ops + Φ_final ≤ initTime + (initPotential : ℝ≥0∞) + C_ops := by
  rw [add_assoc, add_assoc, add_comm (initPotential : ℝ≥0∞)]
  exact add_le_add le_rfl (hamort.trans (add_le_add le_rfl
    (Probability.PMF.tsum_mul_le_of_support ν₀ fun p hp => Nat.cast_le.mpr (hpot₀ p hp))))

end Cslib.DataStructure.SeedCoupled
