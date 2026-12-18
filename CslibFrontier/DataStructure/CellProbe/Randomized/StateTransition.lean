/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.CellProbe.StateTransition
public import CslibFrontier.DataStructure.ObliviousSequence
public import CslibFrontier.Computability.CellProbe.Randomized
public import CslibFrontier.DataStructure.StateTransition.SeedCoupled
import CslibFrontier.DataStructure.StateTransition.ExpectedAmortized
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized Cell-Probe State-Transition Implementations

This file extends `Cslib.DataStructure.CellProbe.StateTransitionImpl` to randomized cell-probe
schemes (`Cslib.CellProbe.Randomized.Scheme`; deterministic cell-probe model from [Miltersen1999],
§1.2, internal-coin randomized trees) implementing relational state-transition
specifications (`Cslib.DataStructure.StateTransitionSpec`, [CLRS2009], Section 17.3;
[MitzenmacherUpfal2017], Sections 2.1 and 2.3).

A `Cslib.DataStructure.CellProbe.Randomized.StateTransitionImpl D P s₀` couples cell-probe
execution with a latent seed type `Seed : Type`, a reference distribution `seedLaw : PMF Seed` up to
density factor `seedSlack : ℝ≥0∞`, a seed-coupled invariant `rep`, and an addition-only `ℝ≥0∞`
amortized-in-expectation probe inequality:
* Both initial-memory randomness (`P.init : PMF (Mem cells w)`) and per-operation internal coin
  flips (`P.step o : RandProbeTree cells w (D.Result o)`) are supported;
* `CoupledOutcome` carries the returned `result` explicitly so that the step marginal equation
  `((P.step o).run t.data).map Prod.fst = (μ_step t).map CoupledOutcome.resultMem` holds directly
  without `Classical.choice`;
* `singleState : Prop` (default `False` for general relational specifications; `True` in `ofFn` for
  deterministic specifications `[D.HasStepFn f]`) prevents adaptive correlation between the
  abstract state and latent seed when needed by oblivious-adversary structures.

## Main definitions

* `Cslib.DataStructure.CellProbe.Randomized.CoupledOutcome`,
  `Cslib.DataStructure.CellProbe.Randomized.CoupledOutcome.toCoupledState`,
  `Cslib.DataStructure.CellProbe.Randomized.CoupledOutcome.resultMem`,
  `Cslib.DataStructure.CellProbe.Randomized.TraceState`: named step-outcome and transcript bundles
  for coupled distributional analysis (over the shared `SeedCoupled.CoupledState`).
* `Cslib.DataStructure.CellProbe.Randomized.StateTransitionImpl`: certified randomized cell-probe
  implementation of `D : StateTransitionSpec` from initial state `s₀`.
* `Cslib.DataStructure.CellProbe.Randomized.StateTransitionImpl.ofFn`: constructor for deterministic
  specifications (`[D.HasStepFn f]`).
* `Cslib.DataStructure.CellProbe.Randomized.StateTransitionImpl.padCells`: cell-space monotonicity
  (`cells ≤ cells'`) via `Cslib.CellProbe.Randomized.Scheme.padCells`.
* `Cslib.DataStructure.CellProbe.StateTransitionImpl.toRandomized`: canonical embedding of any
  deterministic `CellProbe.StateTransitionImpl` into `Randomized.StateTransitionImpl`.

## Main results

* `Cslib.DataStructure.CellProbe.Randomized.StateTransitionImpl.seq_expected_amortized`:
  multi-operation coupled transcript and expected-amortized probe telescope over any demonically
  admissible sequence `D.ValidOpSeq s₀ ops`.
* `Cslib.DataStructure.CellProbe.Randomized.StateTransitionImpl.contract_runSeq`: zero-error
  transcript correctness `(D.toObliviousSequenceSpec s₀).Contract ops ((P.runSeq ops).map Prod.fst)`
  on `D.ValidOpSeq s₀ ops`.
* `Cslib.DataStructure.CellProbe.Randomized.StateTransitionImpl.expectedSeqProbes_le_of_opCharge`:
  expected sequence probe bound under a state-independent operation charge bound `opCharge`.
* `Cslib.DataStructure.CellProbe.Randomized.StateTransitionImpl.seq_expected_amortized_ofFn`,
  `Cslib.DataStructure.CellProbe.Randomized.StateTransitionImpl.expectedSeqProbes_le_ofFn`:
  specialization to deterministic specifications (`[D.HasStepFn f]`), certifying exact
  concentration on `(D.run s₀ ops).2` and
  `P.expectedSeqProbes ops ≤ C.initPotential + D.totalCost C.charge s₀ ops`.

## References

* [P. B. Miltersen, *Cell Probe Complexity — a Survey*, §1.2][Miltersen1999]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Section 17.3][CLRS2009]
* [M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomization and Probabilistic
  Techniques in Algorithms and Data Analysis*, Sections 2.1 and 2.3][MitzenmacherUpfal2017]
-/

public section

namespace Cslib.DataStructure.CellProbe.Randomized

open Cslib.CellProbe Cslib.Probability
open Cslib.DataStructure.SeedCoupled (CoupledState)
open scoped ENNReal

universe u v

/-! ### Coupled step-outcome and transcript bundles -/

/-- Coupled post-step outcome pairing the updated latent seed, abstract post-state, post-memory, and
returned observation. Carrying `result` explicitly makes the marginal equation
`((P.step o).run t.data).map Prod.fst = (μ_step t).map CoupledOutcome.resultMem` syntactic without
`Classical.choice`. -/
structure CoupledOutcome (Seed : Type) (State : Type u) (Result : Type) (cells w : ℕ) : Type u where
  /-- Updated latent random seed. -/
  seed : Seed
  /-- Updated abstract specification state. -/
  state : State
  /-- Updated concrete cell-probe memory. -/
  mem : Mem cells w
  /-- Observation returned by the operation. -/
  result : Result

/-- Forget `result` to obtain the post-step `CoupledState`. -/
@[expose] def CoupledOutcome.toCoupledState {Seed : Type} {State : Type u} {Result : Type}
    {cells w : ℕ} (q : CoupledOutcome Seed State Result cells w) :
    CoupledState Seed State (Mem cells w) :=
  ⟨q.seed, q.state, q.mem⟩

/-- Extract `(q.result, q.mem)` for comparison against `((P.step o).run m).map Prod.fst`. -/
@[expose] def CoupledOutcome.resultMem {Seed : Type} {State : Type u} {Result : Type}
    {cells w : ℕ} (q : CoupledOutcome Seed State Result cells w) :
    Result × Mem cells w :=
  (q.result, q.mem)

/-- Coupled state augmented with an accumulated relational transcript `D.Transcript`. -/
structure TraceState (Seed : Type) (D : StateTransitionSpec.{u, v, 0}) (cells w : ℕ) :
    Type (max u v) where
  /-- Current latent random seed. -/
  seed : Seed
  /-- Current abstract specification state. -/
  state : D.State
  /-- Current concrete cell-probe memory. -/
  mem : Mem cells w
  /-- Accumulated relational execution transcript from `s₀`. -/
  trace : D.Transcript

/-! ### Randomized cell-probe `StateTransitionImpl` -/

/-- Certified randomized cell-probe implementation of a relational `D : StateTransitionSpec` from
initial state `s₀` over `P : Cslib.CellProbe.Randomized.Scheme D.Op D.Result cells w`. -/
structure StateTransitionImpl {cells w : ℕ}
    (D : StateTransitionSpec.{u, v, 0})
    (P : Cslib.CellProbe.Randomized.Scheme D.Op D.Result cells w)
    (s₀ : D.State) : Type (max u v 1) where
  /-- Latent random seed type (`Unit` when no persistent seed is needed). -/
  Seed : Type
  /-- Reference distribution over latent seeds. -/
  seedLaw : PMF Seed
  /-- Marginal density slack factor (`1` when the seed marginal is exact). -/
  seedSlack : ℝ≥0∞ := 1
  /-- Finiteness of `seedSlack`. -/
  seedSlack_ne_top : seedSlack ≠ ⊤ := by simp
  /-- Upper bound on initial concrete potential (`0` when unamortized). -/
  initPotential : ℕ := 0
  /-- Amortized expected probe charge per operation. -/
  charge : D.State → D.Op → ℕ
  /-- Seed-indexed representation invariant linking `Seed`, `D.State`, and `Mem cells w`. -/
  rep : Seed → D.State → Mem cells w → Prop
  /-- Seed-indexed nonnegative integer potential (`0` when worst-case / unamortized). -/
  potential : Seed → Mem cells w → ℕ := fun _ _ => 0
  /-- Whether `step_exec` requires the pre-state distribution `ν` to concentrate on a single
  abstract state (`False` by default; `True` in `StateTransitionImpl.ofFn`). -/
  singleState : Prop := False
  /-- Coupled initialization distribution witnessing `P.init`, seed-marginal control, `rep`, and
  `potential ≤ initPotential` at `s₀`. -/
  init_exec : ∃ ν₀ : PMF (Seed × Mem cells w),
    ν₀.map Prod.snd = P.init ∧
    (∀ θ, (ν₀.map Prod.fst) θ ≤ seedSlack * seedLaw θ) ∧
    ∀ p ∈ ν₀.support, rep p.1 s₀ p.2 ∧ potential p.1 p.2 ≤ initPotential
  /-- Coupled one-step execution of `P.step o` from any coupled distribution `ν`, matching the
  `(result, postMem)` marginal of `(P.step o).run t.data`, angelically witnessing `D.step`,
  preserving seed-marginal control and `singleState`, and satisfying the addition-only `ℝ≥0∞`
  amortized-in-expectation probe inequality. -/
  step_exec : ∀ (o : D.Op) (ν : PMF (CoupledState Seed D.State (Mem cells w))),
    (singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
    (∀ θ, (ν.map CoupledState.seed) θ ≤ seedSlack * seedLaw θ) →
    (∀ t ∈ ν.support, D.valid t.state o ∧ rep t.seed t.state t.data) →
    ∃ μ_step : CoupledState Seed D.State (Mem cells w) →
        PMF (CoupledOutcome Seed D.State (D.Result o) cells w),
      (∀ t ∈ ν.support,
        ((P.step o).run t.data).map Prod.fst = (μ_step t).map CoupledOutcome.resultMem ∧
        ∀ q ∈ (μ_step t).support,
          D.step t.state o q.state q.result ∧
          rep q.seed q.state q.mem) ∧
      (∀ θ', ((ν.bind μ_step).map CoupledOutcome.seed) θ' ≤ seedSlack * seedLaw θ') ∧
      (singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
      (∑' t, ν t * ((P.step o).expectedProbes t.data +
          ∑' q, μ_step t q * (potential q.seed q.mem : ℝ≥0∞))) ≤
        ∑' t, ν t * ((charge t.state o : ℝ≥0∞) + (potential t.seed t.data : ℝ≥0∞))

initialize_simps_projections StateTransitionImpl (Seed → seed)

end Cslib.DataStructure.CellProbe.Randomized

/-! ### Deterministic-to-randomized lifting -/

namespace Cslib.DataStructure.CellProbe.StateTransitionImpl

open Cslib.CellProbe Cslib.DataStructure.CellProbe.Randomized
open Cslib.DataStructure.SeedCoupled (CoupledState)
open scoped ENNReal

universe u v

private theorem toRandomized_init_exec {cells w : ℕ} {D : StateTransitionSpec.{u, v, 0}}
    {P : Scheme D.Op D.Result cells w} {s₀ : D.State} (C : StateTransitionImpl D P s₀) :
    ∃ ν₀ : PMF (Unit × Mem cells w),
      ν₀.map Prod.snd = (Cslib.CellProbe.Randomized.Scheme.ofDeterministic P).init ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ 1 * PMF.pure () θ) ∧
      ∀ p ∈ ν₀.support, C.rep s₀ p.2 ∧ C.potential p.2 ≤ C.initPotential := by
  refine ⟨PMF.pure ((), P.init), ?_, fun ⟨⟩ => by simp, ?_⟩
  · simp [Cslib.CellProbe.Randomized.Scheme.ofDeterministic]
  · intro p hp
    supp_cases hp
    exact ⟨C.init_rep, C.init_potential⟩

private theorem toRandomized_step_exec {cells w : ℕ} {D : StateTransitionSpec.{u, v, 0}}
    {P : Scheme D.Op D.Result cells w} {s₀ : D.State} (C : StateTransitionImpl D P s₀)
    (o : D.Op) (ν : PMF (CoupledState Unit D.State (Mem cells w)))
    (hsupp : ∀ t ∈ ν.support, D.valid t.state o ∧ C.rep t.state t.data) :
    ∃ μ_step : CoupledState Unit D.State (Mem cells w) →
        PMF (CoupledOutcome Unit D.State (D.Result o) cells w),
      (∀ t ∈ ν.support,
        (((Cslib.CellProbe.Randomized.Scheme.ofDeterministic P).step o).run t.data).map Prod.fst =
          (μ_step t).map CoupledOutcome.resultMem ∧
        ∀ q ∈ (μ_step t).support, D.step t.state o q.state q.result ∧ C.rep q.state q.mem) ∧
      (∀ θ', ((ν.bind μ_step).map CoupledOutcome.seed) θ' ≤ 1 * PMF.pure () θ') ∧
      (False → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
      (∑' t, ν t * (((Cslib.CellProbe.Randomized.Scheme.ofDeterministic P).step o).expectedProbes
          t.data + ∑' q, μ_step t q * (C.potential q.mem : ℝ≥0∞))) ≤
        ∑' t, ν t * ((C.charge t.state o : ℝ≥0∞) + (C.potential t.data : ℝ≥0∞)) := by
  obtain ⟨μ_step, T_step, hstep, hseed', hsingle', hamort⟩ :=
    SeedCoupled.step_ofDet (.unconditional (PMF.pure ()) 1) le_rfl
      CoupledOutcome.seed CoupledOutcome.state CoupledOutcome.mem C.potential C.charge o
      (fun s' y a => ⟨(), s', y, a⟩)
      (fun s m => D.valid s o ∧ C.rep s m)
      (fun s m y s' a n =>
        y = ((P.step o).run m).2 ∧ a = ((P.step o).run m).1 ∧ n = (P.step o).probes m ∧
        D.step s o s' a ∧ C.rep s' y)
      ν hsupp fun {s m} ⟨hv, hrep⟩ =>
        let ⟨s', hst, hrep', hpot⟩ := C.step_exec o hrep hv
        ⟨((P.step o).run m).2, s', ((P.step o).run m).1, (P.step o).probes m,
          ⟨rfl, rfl, rfl, hst, hrep'⟩, hpot⟩
  refine ⟨μ_step, fun t ht => ?_, hseed', hsingle', ?_⟩
  · obtain ⟨y, s', a, n, hμ, _, rfl, rfl, _, hst, hrep'⟩ := hstep t ht
    refine ⟨by simp only [Cslib.CellProbe.Randomized.Scheme.ofDeterministic,
          RandProbeTree.run_ofProbeTree, PMF.pure_map, hμ, CoupledOutcome.resultMem],
        fun q hq => ?_⟩
    supp_cases hq [hμ]
    exact ⟨hst, hrep'⟩
  · refine (le_of_eq <| Probability.PMF.tsum_mul_congr_support ν fun t ht => ?_).trans hamort
    obtain ⟨_, _, _, _, _, hT, _, _, rfl, _, _⟩ := hstep t ht
    simp only [Cslib.CellProbe.Randomized.Scheme.ofDeterministic,
      RandProbeTree.expectedProbes_ofProbeTree, hT]

/-- Canonical embedding of any deterministic `CellProbe.StateTransitionImpl` into
`CellProbe.Randomized.StateTransitionImpl` over `Randomized.Scheme.ofDeterministic P`
(`Seed := Unit`, `seedLaw := PMF.pure ()`, `seedSlack := 1`). -/
@[expose, simps -fullyApplied seed seedLaw seedSlack initPotential charge]
noncomputable def toRandomized {cells w : ℕ} {D : StateTransitionSpec.{u, v, 0}}
    {P : Scheme D.Op D.Result cells w} {s₀ : D.State}
    (C : StateTransitionImpl D P s₀) :
    Randomized.StateTransitionImpl D (Cslib.CellProbe.Randomized.Scheme.ofDeterministic P) s₀ where
  Seed := Unit
  seedLaw := PMF.pure ()
  seedSlack := 1
  initPotential := C.initPotential
  charge := C.charge
  rep _ s m := C.rep s m
  potential _ m := C.potential m
  init_exec := by exact toRandomized_init_exec C
  step_exec o ν _ _ hsupp := by exact toRandomized_step_exec C o ν hsupp

@[simp]
theorem toRandomized_rep {cells w : ℕ} {D : StateTransitionSpec.{u, v, 0}}
    {P : Scheme D.Op D.Result cells w} {s₀ : D.State} (C : StateTransitionImpl D P s₀)
    (θ : Unit) (s : D.State) (m : Mem cells w) :
    C.toRandomized.rep θ s m ↔ C.rep s m :=
  Iff.rfl

@[simp]
theorem toRandomized_potential {cells w : ℕ} {D : StateTransitionSpec.{u, v, 0}}
    {P : Scheme D.Op D.Result cells w} {s₀ : D.State} (C : StateTransitionImpl D P s₀)
    (θ : Unit) (m : Mem cells w) :
    C.toRandomized.potential θ m = C.potential m :=
  rfl

@[simp]
theorem toRandomized_singleState {cells w : ℕ} {D : StateTransitionSpec.{u, v, 0}}
    {P : Scheme D.Op D.Result cells w} {s₀ : D.State} (C : StateTransitionImpl D P s₀) :
    C.toRandomized.singleState ↔ False :=
  Iff.rfl

end Cslib.DataStructure.CellProbe.StateTransitionImpl

namespace Cslib.DataStructure.CellProbe.Randomized.StateTransitionImpl

open Cslib.CellProbe Cslib.Probability
open Cslib.DataStructure.SeedCoupled (CoupledState)
open scoped ENNReal

universe u v

variable {cells cells' w : ℕ} {D : StateTransitionSpec.{u, v, 0}}
  {P : Cslib.CellProbe.Randomized.Scheme D.Op D.Result cells w} {s₀ : D.State}

/-- Construct a `Randomized.StateTransitionImpl` on a functional specification (`[D.HasStepFn f]`),
setting `singleState := True` and reasoning over `PMF (Seed × Mem cells w)`. -/
@[simps -fullyApplied seed seedLaw seedSlack initPotential charge rep potential]
noncomputable abbrev ofFn {f : (s : D.State) → (o : D.Op) → D.State × D.Result o}
    [D.HasStepFn f]
    (Seed : Type) (seedLaw : PMF Seed)
    (charge : D.State → D.Op → ℕ)
    (rep : Seed → D.State → Mem cells w → Prop)
    (seedSlack : ℝ≥0∞ := 1)
    (seedSlack_ne_top : seedSlack ≠ ⊤ := by simp)
    (initPotential : ℕ := 0)
    (potential : Seed → Mem cells w → ℕ := fun _ _ => 0)
    (init_exec : ∃ ν₀ : PMF (Seed × Mem cells w),
      ν₀.map Prod.snd = P.init ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ seedSlack * seedLaw θ) ∧
      ∀ p ∈ ν₀.support, rep p.1 s₀ p.2 ∧ potential p.1 p.2 ≤ initPotential)
    (step_exec : ∀ (s : D.State) (o : D.Op) (ν : PMF (Seed × Mem cells w)),
      D.valid s o →
      (∀ θ, (ν.map Prod.fst) θ ≤ seedSlack * seedLaw θ) →
      (∀ p ∈ ν.support, rep p.1 s p.2) →
      ∃ μ_step : Seed × Mem cells w → PMF (Seed × Mem cells w),
        (∀ p ∈ ν.support,
          ((P.step o).run p.2).map Prod.fst =
            (μ_step p).map (fun q => ((D.stepFn s o).2, q.2)) ∧
          ∀ q ∈ (μ_step p).support, rep q.1 (D.stepFn s o).1 q.2) ∧
        (∀ θ', ((ν.bind μ_step).map Prod.fst) θ' ≤ seedSlack * seedLaw θ') ∧
        (∑' p, ν p * ((P.step o).expectedProbes p.2 +
            ∑' q, μ_step p q * (potential q.1 q.2 : ℝ≥0∞))) ≤
          (charge s o : ℝ≥0∞) + ∑' p, ν p * (potential p.1 p.2 : ℝ≥0∞)) :
    StateTransitionImpl D P s₀ where
  Seed := Seed
  seedLaw := seedLaw
  seedSlack := seedSlack
  seedSlack_ne_top := seedSlack_ne_top
  initPotential := initPotential
  charge := charge
  rep := rep
  potential := potential
  singleState := True
  init_exec := init_exec
  step_exec o ν hsingle hseed hsupp := by
    obtain ⟨μ_step, T_step, hrel, hseed', hsingle', hamort⟩ :=
      SeedCoupled.step_ofFn (.unconditional seedLaw seedSlack) potential charge o
        CoupledOutcome.seed CoupledOutcome.state CoupledOutcome.mem
        (fun s q => ⟨q.1, (D.stepFn s o).1, q.2, (D.stepFn s o).2⟩)
        (fun s p => rep p.1 s p.2)
        (fun s p μ_p T_p =>
          T_p = (P.step o).expectedProbes p.2 ∧
          ((P.step o).run p.2).map Prod.fst = μ_p.map (fun q => ((D.stepFn s o).2, q.2)) ∧
          ∀ q ∈ μ_p.support, rep q.1 (D.stepFn s o).1 q.2)
        (fun t μ_t T_t =>
          T_t = (P.step o).expectedProbes t.data ∧
          ((P.step o).run t.data).map Prod.fst = μ_t.map CoupledOutcome.resultMem ∧
          ∀ q ∈ μ_t.support, D.step t.state o q.state q.result ∧ rep q.seed q.state q.mem)
        (fun {s t μ_p T_p} hts ⟨hT, hmarg, hq⟩ =>
          ⟨hT, by rw [PMF.map_comp]; exact hmarg, fun q' hq' => by
            obtain ⟨q, hq_m, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq'
            exact ⟨hts ▸ D.step_stepFn s o, hq q hq_m⟩⟩)
        ν hsingle hseed hsupp fun s ν_det hv hseed_d hsupp_d =>
          let ⟨μ_d, hst, hsd, ham⟩ := step_exec s o ν_det hv hseed_d hsupp_d
          ⟨μ_d, fun p => (P.step o).expectedProbes p.2, fun p hp => ⟨rfl, hst p hp⟩, hsd, ham⟩
    refine ⟨μ_step, fun t ht => (hrel t ht).2, hseed', hsingle', ?_⟩
    exact (le_of_eq <| Probability.PMF.tsum_mul_congr_support ν fun t ht => by
      rw [(hrel t ht).1]).trans hamort

@[simp]
theorem ofFn_singleState {f : (s : D.State) → (o : D.Op) → D.State × D.Result o}
    [D.HasStepFn f] (Seed : Type) (seedLaw : PMF Seed) (charge : D.State → D.Op → ℕ)
    (rep : Seed → D.State → Mem cells w → Prop) (seedSlack : ℝ≥0∞)
    (seedSlack_ne_top : seedSlack ≠ ⊤) (initPotential : ℕ)
    (potential : Seed → Mem cells w → ℕ) (init_exec step_exec) :
    (ofFn (P := P) (s₀ := s₀) Seed seedLaw charge rep seedSlack seedSlack_ne_top initPotential
      potential init_exec step_exec).singleState ↔ True :=
  Iff.rfl

/-! ### Cell padding (`cells ≤ cells'`) -/

private theorem padCells_init_exec (h : cells ≤ cells') (C : StateTransitionImpl D P s₀) :
    ∃ ν₀ : PMF (C.Seed × Mem cells' w),
      ν₀.map Prod.snd = (P.padCells h).init ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      ∀ p ∈ ν₀.support,
        (∃ m : Mem cells w, p.2 = padMem m ∧ C.rep p.1 s₀ m) ∧
        C.potential p.1 (fun i => p.2 (Fin.castLE h i)) ≤ C.initPotential := by
  have hunpad : ∀ m : Mem cells w, (fun i => padMem m (Fin.castLE h i)) = m :=
    fun m => funext (padMem_castLE h m)
  obtain ⟨ν₀, hinit, hseed, hsupp⟩ := C.init_exec
  refine ⟨ν₀.map (fun p => (p.1, padMem p.2)), ?_, ?_, ?_⟩
  · rw [PMF.map_comp, Cslib.CellProbe.Randomized.Scheme.padCells, ← hinit, PMF.map_comp]
    rfl
  · intro θ
    rw [PMF.map_comp]
    exact hseed θ
  · intro p' hp'
    supp_cases hp' with ⟨p, hp, rfl⟩
    obtain ⟨hrep, hpot⟩ := hsupp p hp
    rw [hunpad]
    exact ⟨⟨p.2, rfl, hrep⟩, hpot⟩

private theorem padCells_step_exec (h : cells ≤ cells') (C : StateTransitionImpl D P s₀)
    (o : D.Op) (ν' : PMF (CoupledState C.Seed D.State (Mem cells' w)))
    (hsingle' : C.singleState → ∃ s, ∀ t ∈ ν'.support, t.state = s)
    (hseed' : ∀ θ, (ν'.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ)
    (hsupp' : ∀ t ∈ ν'.support,
      D.valid t.state o ∧ ∃ m : Mem cells w, t.data = padMem m ∧ C.rep t.seed t.state m) :
    ∃ μ_step' : CoupledState C.Seed D.State (Mem cells' w) →
        PMF (CoupledOutcome C.Seed D.State (D.Result o) cells' w),
      (∀ t ∈ ν'.support,
        (((P.padCells h).step o).run t.data).map Prod.fst =
          (μ_step' t).map CoupledOutcome.resultMem ∧
        ∀ q ∈ (μ_step' t).support,
          D.step t.state o q.state q.result ∧
          ∃ m : Mem cells w, q.mem = padMem m ∧ C.rep q.seed q.state m) ∧
      (∀ θ', ((ν'.bind μ_step').map CoupledOutcome.seed) θ' ≤ C.seedSlack * C.seedLaw θ') ∧
      (C.singleState → ∃ s', ∀ q ∈ (ν'.bind μ_step').support, q.state = s') ∧
      (∑' t, ν' t * (((P.padCells h).step o).expectedProbes t.data +
          ∑' q, μ_step' t q * (C.potential q.seed (fun i => q.mem (Fin.castLE h i)) : ℝ≥0∞))) ≤
        ∑' t, ν' t * ((C.charge t.state o : ℝ≥0∞) +
          (C.potential t.seed (fun i => t.data (Fin.castLE h i)) : ℝ≥0∞)) := by
  let unpad : Mem cells' w → Mem cells w := fun m' i => m' (Fin.castLE h i)
  have hunpad : ∀ m : Mem cells w, unpad (padMem m) = m :=
    fun m => funext (padMem_castLE h m)
  let unpadState : CoupledState C.Seed D.State (Mem cells' w) →
      CoupledState C.Seed D.State (Mem cells w) :=
    fun t' => ⟨t'.seed, t'.state, unpad t'.data⟩
  let ν : PMF (CoupledState C.Seed D.State (Mem cells w)) := ν'.map unpadState
  have hmem_eq : ∀ t' ∈ ν'.support, t'.data = padMem (unpad t'.data) := fun t' ht' => by
    obtain ⟨m, hm, _⟩ := (hsupp' t' ht').2
    rw [hm, hunpad]
  have hsupp : ∀ t ∈ ν.support, D.valid t.state o ∧ C.rep t.seed t.state t.data := fun _ ht => by
    obtain ⟨t', ht', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    obtain ⟨hval, m, hm, hrep⟩ := hsupp' t' ht'
    exact ⟨hval, by simpa only [unpadState, hm, hunpad] using hrep⟩
  obtain ⟨μ_step, hstep, hseed₁, hsingle₁, hamort⟩ :=
    C.step_exec o ν (SeedCoupled.SingleStateSupport.map unpadState (fun _ => rfl) hsingle')
      (fun θ => by rw [PMF.map_comp]; exact hseed' θ) hsupp
  let padOutcome : CoupledOutcome C.Seed D.State (D.Result o) cells w →
      CoupledOutcome C.Seed D.State (D.Result o) cells' w :=
    fun q => ⟨q.seed, q.state, padMem q.mem, q.result⟩
  let μ_step' : CoupledState C.Seed D.State (Mem cells' w) →
      PMF (CoupledOutcome C.Seed D.State (D.Result o) cells' w) :=
    fun t' => (μ_step (unpadState t')).map padOutcome
  refine ⟨μ_step', fun t' ht' => ?_,
    fun θ' => by
      rw [SeedCoupled.map_bind_map_eq ν' unpadState μ_step (fun _ => padOutcome)
        CoupledOutcome.seed CoupledOutcome.seed (fun _ _ => rfl)]
      exact hseed₁ θ',
    fun hs =>
      let ⟨s', hs'⟩ := hsingle₁ hs
      ⟨s', fun _ hq' => by
        supp_cases hq' [μ_step'] with ⟨t', ht', q, hq, rfl⟩
        exact hs' q ((PMF.mem_support_bind_iff _ _ _).mpr
          ⟨unpadState t', (PMF.mem_support_map_iff _ _ _).mpr ⟨t', ht', rfl⟩, hq⟩)⟩, ?_⟩
  · obtain ⟨hmarg, hq_step⟩ :=
      hstep (unpadState t') ((PMF.mem_support_map_iff _ _ _).mpr ⟨t', ht', rfl⟩)
    refine ⟨?_, fun q' hq' => ?_⟩
    · rw [Cslib.CellProbe.Randomized.Scheme.padCells_step, hmem_eq t' ht',
        RandProbeTree.run_padCells, PMF.map_comp]
      have hcomp :
          ((P.step o).run (unpad t'.data)).map
            (Prod.fst ∘ fun ((a, m₁), p) => ((a, padMem (S' := cells') m₁), p)) =
          (((P.step o).run (unpad t'.data)).map Prod.fst).map
            (fun (a, m₁) => (a, padMem (S' := cells') m₁)) := by
        rw [PMF.map_comp]; rfl
      rw [hcomp, hmarg, PMF.map_comp]
      dsimp only [μ_step', unpadState]
      rw [PMF.map_comp]; rfl
    · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq'
      obtain ⟨hdstep, hqrep⟩ := hq_step q hq
      exact ⟨hdstep, q.mem, rfl, hqrep⟩
  · rw [SeedCoupled.tsum_bind_map_amortized ν' unpadState μ_step (fun _ => padOutcome)
      (fun t => (P.step o).expectedProbes t.data)
      (fun t' => ((P.padCells h).step o).expectedProbes t'.data)
      (fun q => (C.potential q.seed q.mem : ℝ≥0∞))
      (fun q' => (C.potential q'.seed (unpad q'.mem) : ℝ≥0∞))
      (fun t' ht' => by
        conv_lhs =>
          rw [Cslib.CellProbe.Randomized.Scheme.padCells_step, hmem_eq t' ht',
            RandProbeTree.expectedProbes_padCells])
      (fun _ _ q _ => by simp only [padOutcome, hunpad])]
    simpa only [ν, unpadState, PMF.tsum_map_mul] using hamort

/-- Lift a `Randomized.StateTransitionImpl` from `cells` cells to `cells'` cells (`cells ≤ cells'`)
via `Cslib.CellProbe.Randomized.Scheme.padCells`, preserving `initPotential` and `charge`. -/
@[expose, simps -fullyApplied seed seedLaw seedSlack initPotential charge]
noncomputable def padCells (h : cells ≤ cells') (C : StateTransitionImpl D P s₀) :
    StateTransitionImpl D (P.padCells h) s₀ where
  Seed := C.Seed
  seedLaw := C.seedLaw
  seedSlack := C.seedSlack
  seedSlack_ne_top := C.seedSlack_ne_top
  initPotential := C.initPotential
  charge := C.charge
  rep θ s m' := ∃ m : Mem cells w, m' = padMem m ∧ C.rep θ s m
  potential θ m' := C.potential θ (fun i => m' (Fin.castLE h i))
  singleState := C.singleState
  init_exec := by exact padCells_init_exec h C
  step_exec o ν' hsingle' hseed' hsupp' := by
    exact padCells_step_exec h C o ν' hsingle' hseed' hsupp'

@[simp]
theorem padCells_rep (h : cells ≤ cells') (C : StateTransitionImpl D P s₀) (θ : C.Seed)
    (s : D.State) (m' : Mem cells' w) :
    (C.padCells h).rep θ s m' ↔ ∃ m : Mem cells w, m' = padMem m ∧ C.rep θ s m :=
  Iff.rfl

@[simp]
theorem padCells_potential (h : cells ≤ cells') (C : StateTransitionImpl D P s₀) (θ : C.Seed)
    (m' : Mem cells' w) :
    (C.padCells h).potential θ m' = C.potential θ (fun i => m' (Fin.castLE h i)) :=
  rfl

@[simp]
theorem padCells_singleState (h : cells ≤ cells') (C : StateTransitionImpl D P s₀) :
    (C.padCells h).singleState ↔ C.singleState :=
  Iff.rfl

/-! ### Multi-operation expected-amortized sequence bounds -/

private def traceToCoupled {Seed : Type} (u : TraceState Seed D cells w) :
    CoupledState Seed D.State (Mem cells w) :=
  ⟨u.seed, u.state, u.mem⟩

private def TraceInv (C : StateTransitionImpl D P s₀)
    (rem : List D.Op) (st : List D.Op × PMF (TraceState C.Seed D cells w)) : Prop :=
  st.2.map (fun u => (u.trace.labels, u.mem)) =
    (P.init.bind fun m₀ => (P.runFrom m₀ st.1).map Prod.fst) ∧
  (∀ θ, (st.2.map TraceState.seed) θ ≤ C.seedSlack * C.seedLaw θ) ∧
  (C.singleState → ∃ s, ∀ u ∈ st.2.support, u.state = s) ∧
  (∀ u ∈ st.2.support,
    u.trace.ops = st.1 ∧ D.ValidTranscript s₀ u.trace u.state ∧
    D.ValidOpSeq u.state rem ∧ C.rep u.seed u.state u.mem)

private def TraceExec (C : StateTransitionImpl D P s₀) (rem : List D.Op)
    (st₀ st₁ : List D.Op × PMF (TraceState C.Seed D cells w)) (T C_tr : ℝ≥0∞) : Prop :=
  st₁.1 = st₀.1 ++ rem ∧
  P.expectedSeqProbes (st₀.1 ++ rem) = P.expectedSeqProbes st₀.1 + T ∧
  (∑' u, st₁.2 u * (D.totalCostTranscript C.charge s₀ u.trace : ℝ≥0∞)) =
    (∑' u, st₀.2 u * (D.totalCostTranscript C.charge s₀ u.trace : ℝ≥0∞)) + C_tr

private theorem trace_step_advance (C : StateTransitionImpl D P s₀)
    (o : D.Op) (rest : List D.Op) (st : List D.Op × PMF (TraceState C.Seed D cells w))
    (h : C.TraceInv (o :: rest) st) :
    ∃ st₁ T₁ C₁, C.TraceInv rest st₁ ∧
      T₁ + (∑' u, st₁.2 u * (C.potential u.seed u.mem : ℝ≥0∞)) ≤
        C₁ + (∑' u, st.2 u * (C.potential u.seed u.mem : ℝ≥0∞)) ∧
      ∀ stf Tr Cr, C.TraceExec rest st₁ stf Tr Cr →
        C.TraceExec (o :: rest) st stf (T₁ + Tr) (C₁ + Cr) := by
  rcases st with ⟨prefOps, ν⟩
  obtain ⟨hmarg, hseed, hsingle, hsupp⟩ := h
  let ν_c : PMF (CoupledState C.Seed D.State (Mem cells w)) := ν.map traceToCoupled
  have hc {u} (hu : u ∈ ν.support) : traceToCoupled u ∈ ν_c.support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨u, hu, rfl⟩
  obtain ⟨μ_step, hstep, hseed₁, hsingle₁, hamort₁⟩ :=
    C.step_exec o ν_c (SeedCoupled.SingleStateSupport.map traceToCoupled (fun _ => rfl) hsingle)
      (by rwa [PMF.map_comp]) fun _ ht => by
        obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
        obtain ⟨_, _, ⟨hvo, _⟩, hrep⟩ := hsupp u hu
        exact ⟨hvo, hrep⟩
  let liftStep (u : TraceState C.Seed D cells w)
      (q : CoupledOutcome C.Seed D.State (D.Result o) cells w) : TraceState C.Seed D cells w :=
    ⟨q.seed, q.state, q.mem, u.trace ++ [⟨o, q.result, q.state⟩]⟩
  let ν₁ := ν.bind fun u => (μ_step (traceToCoupled u)).map (liftStep u)
  have hmarg₁ : ν₁.map (fun u => (u.trace.labels, u.mem)) =
      P.init.bind fun m₀ => (P.runFrom m₀ (prefOps ++ [o])).map Prod.fst := by
    have hone (m₁) : (P.runFrom m₁ [o]).map Prod.fst =
        (((P.step o).run m₁).map Prod.fst).map fun (a, m₂) => ([⟨o, a⟩], m₂) := by
      simp only [P.runFrom_cons_fst, Cslib.CellProbe.Randomized.Scheme.runFrom_nil, PMF.pure_map]
      exact PMF.bind_pure_comp _ _
    simp_rw [P.runFrom_append_fst, hone, ← PMF.bind_bind, ← hmarg, ν₁, PMF.bind_map,
      PMF.map_bind]
    refine PMF.bind_congr_on_support ν _ _ fun u hu => ?_
    have hst : ((P.step o).run u.mem).map Prod.fst = _ := (hstep (traceToCoupled u) (hc hu)).1
    dsimp only [Function.comp_def]
    rw [hst]
    simp [PMF.map_comp, Function.comp_def, liftStep, CoupledOutcome.resultMem]
  have hmem₁ {u₁} (hu₁ : u₁ ∈ ν₁.support) :
      ∃ u ∈ ν.support, ∃ q ∈ (μ_step (traceToCoupled u)).support, liftStep u q = u₁ := by
    supp_cases hu₁ [ν₁] with ⟨u, hu, q, hq, rfl⟩
    exact ⟨u, hu, q, hq, rfl⟩
  have hcost₁ :
      (∑' u₁, ν₁ u₁ * (D.totalCostTranscript C.charge s₀ u₁.trace : ℝ≥0∞)) =
        (∑' u, ν u * (D.totalCostTranscript C.charge s₀ u.trace : ℝ≥0∞)) +
          ∑' u, ν u * (C.charge u.state o : ℝ≥0∞) := by
    rw [PMF.tsum_bind_mul, ← tsum_add]
    simp_rw [← mul_add]
    refine Cslib.Probability.PMF.tsum_mul_congr_support ν fun u hu => ?_
    have htot (q) : (D.totalCostTranscript C.charge s₀ (liftStep u q).trace : ℝ≥0∞) =
        (D.totalCostTranscript C.charge s₀ u.trace : ℝ≥0∞) + (C.charge u.state o : ℝ≥0∞) := by
      simp [liftStep, D.totalCostTranscript_append C.charge (hsupp u hu).2.1]
    simp only [PMF.tsum_map_mul, htot, PMF.tsum_mul_const]
  have hprobes₁ :
      P.expectedSeqProbes (prefOps ++ [o]) =
        P.expectedSeqProbes prefOps + ∑' u, ν u * (P.step o).expectedProbes u.mem := by
    rw [P.expectedSeqProbes_append_singleton prefOps o,
      Cslib.CellProbe.Randomized.Scheme.expectedStepProbes, ← hmarg, PMF.tsum_map_mul]
  refine ⟨(prefOps ++ [o], ν₁), ∑' u, ν u * (P.step o).expectedProbes u.mem,
    ∑' u, ν u * (C.charge u.state o : ℝ≥0∞),
    ⟨hmarg₁,
      fun θ => by
        rw [SeedCoupled.map_bind_map_eq ν traceToCoupled μ_step liftStep TraceState.seed
          CoupledOutcome.seed (fun _ _ => rfl)]
        exact hseed₁ θ,
      fun hs => (hsingle₁ hs).imp fun s' hs' _ hu₁ => by
        obtain ⟨u, hu, q, hq, rfl⟩ := hmem₁ hu₁
        exact hs' q ((PMF.mem_support_bind_iff _ _ _).mpr ⟨_, hc hu, hq⟩),
      fun _ hu₁ => by
        obtain ⟨u, hu, q, hq, rfl⟩ := hmem₁ hu₁
        obtain ⟨hops_u, htr_u, ⟨hvo, hv_rest⟩, _⟩ := hsupp u hu
        obtain ⟨hdstep, hrep_q⟩ := (hstep (traceToCoupled u) (hc hu)).2 q hq
        exact ⟨by simp [liftStep, hops_u],
          htr_u.append (.cons ⟨o, q.result, q.state⟩ hvo hdstep (.nil q.state)),
          hv_rest q.state q.result hdstep, hrep_q⟩⟩,
    by simpa only [ν₁, ν_c, PMF.tsum_bind_mul, PMF.tsum_map_mul, liftStep, traceToCoupled,
      mul_add, tsum_add] using hamort₁,
    fun _ _ _ ⟨hpref_f, hprobes_r, hcost_r⟩ =>
      ⟨hpref_f.trans (by simp only [List.append_assoc, List.singleton_append]),
        by simpa only [List.append_assoc, List.singleton_append, hprobes₁, add_assoc] using
          hprobes_r,
        by simpa only [hcost₁, add_assoc] using hcost_r⟩⟩

/-- **Multi-operation expected-amortized sequence theorem (`seq_expected_amortized`).**
For any demonically admissible operation sequence `D.ValidOpSeq s₀ ops`, executing `P` from
`P.init` admits a coupled transcript-and-state distribution `ν_final` whose label marginal equals
`(P.runSeq ops).map Prod.fst`, whose support elements are valid relational transcripts of `ops`
ending in represented states, and whose expected total transcript charge plus `C.initPotential`
bounds `P.expectedSeqProbes ops` plus expected final potential. -/
theorem seq_expected_amortized (C : StateTransitionImpl D P s₀)
    (ops : List D.Op) (hv : D.ValidOpSeq s₀ ops) :
    ∃ ν_final : PMF (TraceState C.Seed D cells w),
      (P.runSeq ops).map Prod.fst = ν_final.map (fun u => u.trace.labels) ∧
      (∀ θ, (ν_final.map TraceState.seed) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      (C.singleState → ∃ s', ∀ u ∈ ν_final.support, u.state = s') ∧
      (∀ u ∈ ν_final.support,
        u.trace.ops = ops ∧
        D.ValidTranscript s₀ u.trace u.state ∧
        C.rep u.seed u.state u.mem) ∧
      P.expectedSeqProbes ops + (∑' u, ν_final u * (C.potential u.seed u.mem : ℝ≥0∞)) ≤
        (C.initPotential : ℝ≥0∞) +
          ∑' u, ν_final u * (D.totalCostTranscript C.charge s₀ u.trace : ℝ≥0∞) := by
  obtain ⟨ν₀, hinit, hseed₀, hsupp₀⟩ := C.init_exec
  let ν₀_tr : PMF (TraceState C.Seed D cells w) := ν₀.map fun p => ⟨p.1, s₀, p.2, []⟩
  have hmarg₀ : ν₀_tr.map (fun u => (u.trace.labels, u.mem)) =
      P.init.bind fun m₀ => (P.runFrom m₀ []).map Prod.fst := by
    dsimp only [ν₀_tr]
    rw [PMF.map_comp, ← hinit, PMF.bind_map]
    simp only [Cslib.CellProbe.Randomized.Scheme.runFrom_nil, PMF.pure_map, Function.comp_def,
      StateTransitionSpec.Transcript.labels_nil]
    exact (PMF.bind_pure_comp _ ν₀).symm
  obtain ⟨⟨pref_f, ν_final⟩, T_ops, C_ops, ⟨hpref_f, hprobes_f, hcost_f⟩,
      ⟨hmarg_f, hseed_f, hsingle_f, hsupp_f⟩, hamort_f⟩ :=
    Cslib.DataStructure.expectedAmortizedSequence
      (fun st => ∑' u, st.2 u * (C.potential u.seed u.mem : ℝ≥0∞)) C.TraceInv C.TraceExec
      (fun _ => ⟨(List.append_nil _).symm, by simp only [List.append_nil, add_zero],
        (add_zero _).symm⟩)
      C.trace_step_advance ops ([], ν₀_tr)
      ⟨hmarg₀, fun θ => by rw [PMF.map_comp]; exact hseed₀ θ,
        fun _ => ⟨s₀, fun _ hu => let ⟨_, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
          heq ▸ rfl⟩,
        fun _ hu => let ⟨p, hp, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
          heq ▸ ⟨rfl, .nil s₀, hv, (hsupp₀ p hp).1⟩⟩
  rcases (hpref_f.trans (List.nil_append ops)).symm with rfl
  have hprobes_eq : P.expectedSeqProbes ops = T_ops := by
    simpa only [List.nil_append, Cslib.CellProbe.Randomized.Scheme.expectedSeqProbes_nil,
      zero_add] using hprobes_f
  have hcost_eq :
      (∑' u, ν_final u * (D.totalCostTranscript C.charge s₀ u.trace : ℝ≥0∞)) = C_ops := by
    simpa only [ν₀_tr, PMF.tsum_map_mul, StateTransitionSpec.totalCostTranscript_nil,
      Nat.cast_zero, mul_zero, tsum_zero, zero_add] using hcost_f
  refine ⟨ν_final, ?_, hseed_f, hsingle_f, fun u hu => ?_, ?_⟩
  · simpa only [Cslib.CellProbe.Randomized.Scheme.runSeq, PMF.map_bind, PMF.map_comp,
      Function.comp_def] using congrArg (PMF.map Prod.fst) hmarg_f.symm
  · obtain ⟨hops_u, htr_u, _, hrep_u⟩ := hsupp_f u hu
    exact ⟨hops_u, htr_u, hrep_u⟩
  · rw [hprobes_eq, hcost_eq, add_comm (C.initPotential : ℝ≥0∞)]
    refine hamort_f.trans (add_le_add le_rfl ?_)
    simpa only [ν₀_tr, PMF.tsum_map_mul] using
      Cslib.Probability.PMF.tsum_mul_le_of_support ν₀ fun p hp =>
        Nat.cast_le.mpr (hsupp₀ p hp).2

/-- Zero-error transcript correctness of `P.runSeq ops` in `D.toObliviousSequenceSpec s₀` across any
demonically admissible sequence `D.ValidOpSeq s₀ ops`. -/
theorem contract_runSeq (C : StateTransitionImpl D P s₀)
    {ops : List D.Op} (hv : D.ValidOpSeq s₀ ops) :
    (D.toObliviousSequenceSpec s₀).Contract ops ((P.runSeq ops).map Prod.fst) := by
  obtain ⟨ν_final, hlbl, _, _, hsupp, _⟩ := C.seq_expected_amortized ops hv
  rintro out hout
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (hlbl ▸ hout)
  exact ⟨u.trace, u.state, (hsupp u hu).1, rfl, (hsupp u hu).2.1⟩

private theorem totalCostTranscript_le_sum_map (C : StateTransitionImpl D P s₀)
    {opCharge : D.Op → ℕ}
    (hcharge : ∀ s o, D.valid s o → C.charge s o ≤ opCharge o)
    {s s' : D.State} {tr : D.Transcript} (htr : D.ValidTranscript s tr s') :
    D.totalCostTranscript C.charge s tr ≤ (tr.ops.map opCharge).sum := by
  induction htr with
  | nil _ => simp
  | cons st hv_o _ _ ih =>
    simp only [StateTransitionSpec.totalCostTranscript_cons,
      StateTransitionSpec.Transcript.ops_cons, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hcharge _ st.op hv_o) ih

/-- `P.expectedSeqProbes ops ≤ C.initPotential + c` whenever every valid relational transcript of
`ops` from `s₀` has total charge at most `c`: drop the final potential from
`seq_expected_amortized` and bound the expected transcript charge on the support. -/
private theorem expectedSeqProbes_le_of_transcript (C : StateTransitionImpl D P s₀)
    {ops : List D.Op} (hv : D.ValidOpSeq s₀ ops) {c : ℕ}
    (hc : ∀ (tr : D.Transcript) (s : D.State), tr.ops = ops → D.ValidTranscript s₀ tr s →
      D.totalCostTranscript C.charge s₀ tr ≤ c) :
    P.expectedSeqProbes ops ≤ (C.initPotential : ℝ≥0∞) + (c : ℝ≥0∞) := by
  obtain ⟨ν_final, _, _, _, hsupp, hamort⟩ := C.seq_expected_amortized ops hv
  refine le_self_add.trans (hamort.trans (add_le_add le_rfl ?_))
  refine Cslib.Probability.PMF.tsum_mul_le_of_support ν_final fun u hu => ?_
  obtain ⟨hops, htr, _⟩ := hsupp u hu
  exact Nat.cast_le.mpr (hc u.trace u.state hops htr)

/-- When `C.charge s o ≤ opCharge o` on admissible inputs, `P.expectedSeqProbes ops` is bounded by
`C.initPotential + (ops.map opCharge).sum` for every `ops` satisfying `D.ValidOpSeq s₀ ops`. -/
theorem expectedSeqProbes_le_of_opCharge (C : StateTransitionImpl D P s₀)
    {opCharge : D.Op → ℕ}
    (hcharge : ∀ s o, D.valid s o → C.charge s o ≤ opCharge o)
    {ops : List D.Op} (hv : D.ValidOpSeq s₀ ops) :
    P.expectedSeqProbes ops ≤ (C.initPotential : ℝ≥0∞) + (((ops.map opCharge).sum : ℕ) : ℝ≥0∞) :=
  C.expectedSeqProbes_le_of_transcript hv fun _ _ hops htr =>
    hops ▸ C.totalCostTranscript_le_sum_map hcharge htr

/-- **Sequence-level expected-amortized theorem on deterministic specifications
(`D.HasStepFn f`).** Across any admissible history `D.ValidHistory s₀ ops`, `P.runSeq ops`
satisfies the zero-error contract `(D.toObliviousSequenceSpec s₀).Contract ops` (concentrating
every supported output trace on `(D.run s₀ ops).2`) and satisfies
`P.expectedSeqProbes ops ≤ C.initPotential + D.totalCost C.charge s₀ ops`. -/
theorem seq_expected_amortized_ofFn (C : StateTransitionImpl D P s₀)
    {f : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn f]
    (ops : List D.Op) (hv : D.ValidHistory s₀ ops) :
    (D.toObliviousSequenceSpec s₀).Contract ops ((P.runSeq ops).map Prod.fst) ∧
      (∀ out ∈ ((P.runSeq ops).map Prod.fst).support, out = (D.run s₀ ops).2) ∧
      P.expectedSeqProbes ops ≤
        (C.initPotential : ℝ≥0∞) + (D.totalCost C.charge s₀ ops : ℝ≥0∞) := by
  have hv_rel : D.ValidOpSeq s₀ ops := (D.validOpSeq_iff_validHistory s₀ ops).mpr hv
  have hcontract : (D.toObliviousSequenceSpec s₀).Contract ops ((P.runSeq ops).map Prod.fst) :=
    C.contract_runSeq hv_rel
  refine ⟨hcontract, (D.toObliviousSequenceSpec_contract_iff_of_hasStepFn s₀ hv _).mp hcontract,
    C.expectedSeqProbes_le_of_transcript hv_rel fun tr _ hops htr => le_of_eq ?_⟩
  obtain ⟨_, _, htr_eq⟩ := (D.validTranscript_iff_run s₀ tr _).mp htr
  rw [htr_eq, hops, D.totalCostTranscript_canonicalTranscript]

/-- Expected sequence probes of `P` across any admissible history `D.ValidHistory s₀ ops` on a
deterministic specification (`[D.HasStepFn f]`) is at most
`C.initPotential + D.totalCost C.charge s₀ ops`. -/
theorem expectedSeqProbes_le_ofFn (C : StateTransitionImpl D P s₀)
    {f : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn f]
    (ops : List D.Op) (hv : D.ValidHistory s₀ ops) :
    P.expectedSeqProbes ops ≤
      (C.initPotential : ℝ≥0∞) + (D.totalCost C.charge s₀ ops : ℝ≥0∞) :=
  (C.seq_expected_amortized_ofFn ops hv).2.2

end Cslib.DataStructure.CellProbe.Randomized.StateTransitionImpl
