/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.Randomized.StateTransition
public import CslibFrontier.DataStructure.StateTransition.ObliviousSequence
import CslibFrontier.Probability.PMF.Support

/-!
# Oblivious-Sequence Word-RAM Implementation Certificates

This file connects state-free oblivious-sequence specifications
(`Cslib.DataStructure.ObliviousSequenceSpec`) to concrete randomized Word-RAM subroutines:

1. **`Cslib.DataStructure.WordRAM.Randomized.ObliviousSequenceImpl`**:
   A reusable Word-RAM subroutine certificate realizing an
   `S : Cslib.DataStructure.ObliviousSequenceSpec` at word width `w`, base address `base`, and
   runtime initialization parameters `params`. It provides:
   - fresh zeroed-memory initialization (`initFresh_exec`) and dirty-memory clearing initialization
     (`initClear_exec`);
   - parametric multi-step distributional execution `ExecStepsBy` (with monotonicity lemma
     `ExecStepsBy.mono_step`) specialized to `ExecSteps` across any admissible oblivious
     sequence `ops : List S.Op`;
   - end-to-end expected-time and distributional correctness theorems `seq_expected` and
     `seq_expected_clear` certifying both `S.Contract ops (ν_final.map SeqOutcome.transcript)` and
     the total expected instruction bound;
   - basis simulation transport `mapSimulates` and exact-to-standard lifting `toStandard`.

2. **Canonical embedding
   `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl.toObliviousSequenceImpl`**:
   Every relational
   `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl P D w base params s₀` whose
   per-operation amortized charge is bounded by a state-independent `opCharge : D.Op → ℕ` on
   admissible inputs canonically induces an
   `ObliviousSequenceImpl P (D.toObliviousSequenceSpec s₀) w base params`.

`ObliviousSequenceImpl` bounds the instruction cost of initialization and of the subroutine
operation bodies across an oblivious sequence `ops`, excluding external caller argument delivery and
dispatch, with the word width `w` treated as an external admissible parameter.
Its decoded observations are representation-relative and uncharged. A native typed-output
program additionally needs canonical result words and a charged conversion certificate when
the inline representation differs.

## Main definitions

* `Cslib.DataStructure.WordRAM.Randomized.ExecSteps`: multi-operation distributional execution
  relation across an oblivious sequence `ops : List S.Op` (over the shared
  `SeedCoupled.LatentState`, `SeedCoupled.StepOutcome`, and `SeedCoupled.SeqOutcome` records).
* `Cslib.DataStructure.WordRAM.Randomized.ObliviousSequenceImpl`: Word-RAM implementation
  certificate for an `ObliviousSequenceSpec`.
* `Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl.toObliviousSequenceImpl`: canonical
  embedding of a relational `StateTransitionImpl` into `ObliviousSequenceImpl`.

## Main results

* `Cslib.DataStructure.WordRAM.Randomized.ExecSteps.bounded`,
  `Cslib.DataStructure.WordRAM.Randomized.ExecSteps.arguments_fit`,
  `Cslib.DataStructure.WordRAM.Randomized.ExecSteps.mapSimulates`: preservation of `Data.Bounded w`,
  word-admissibility of encoded operation arguments, and basis simulation lifting for `ExecSteps`.
* `Cslib.DataStructure.WordRAM.Randomized.ObliviousSequenceImpl.initFresh_exec`,
  `Cslib.DataStructure.WordRAM.Randomized.ObliviousSequenceImpl.initClear_exec`,
  `Cslib.DataStructure.WordRAM.Randomized.ObliviousSequenceImpl.seq_expected`,
  `Cslib.DataStructure.WordRAM.Randomized.ObliviousSequenceImpl.seq_expected_clear`:
  initialization, and end-to-end expected-time and distributional-contract theorems.
-/

public section

open Cslib.WordRAM Cslib.Probability
open Cslib.DataStructure.SeedCoupled (LatentState StepOutcome SeqOutcome TraceLatent TraceInitInv)
open scoped ENNReal

universe u v z

namespace Cslib.DataStructure.WordRAM.Randomized

/-! ## Multi-operation distributional execution -/

/-- `ExecStepsBy step P S Latent w base space encode decode ops ν ν_final T_ops`: multi-operation
distributional execution relation across an oblivious sequence `ops : List S.Op`, parameterized
over its single-operation execution predicate `step` (`ExecSteps` instantiates `step` with
`ExecCodeDist w`).
At each operation `o`, `t.data` and the encoded arguments are word-bounded (`Fits w`), arguments
are delivered via `P.prepare encode o`, `P.code` executes under `step` preserving `Data.Bounded w`,
the observation `q.result` is decoded from `q.data.regs`, memory outside `[base, base + space)` is
preserved, and `⟨o, q.result⟩` is appended to the accumulated transcript. -/
inductive ExecStepsBy {B : Basis} {r_ds k_init : ℕ}
    (step : Code B r_ds → Data r_ds → PMF (Data r_ds) → ℝ≥0∞ → Prop)
    (P : SubroutineCode B r_ds k_init)
    (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (w base space : ℕ)
    (encode : S.Op → Fin r_ds → ℕ)
    (decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)) :
    List S.Op → PMF (SeqOutcome Latent S.Result (Data r_ds)) →
      PMF (SeqOutcome Latent S.Result (Data r_ds)) → ℝ≥0∞ → Prop where
  | nil (ν : PMF (SeqOutcome Latent S.Result (Data r_ds))) :
      ExecStepsBy step P S Latent w base space encode decode [] ν ν 0
  | cons {o : S.Op} {ops : List S.Op}
      {ν ν_final : PMF (SeqOutcome Latent S.Result (Data r_ds))}
      {μ_step :
        SeqOutcome Latent S.Result (Data r_ds) → PMF (StepOutcome Latent (S.Result o) (Data r_ds))}
      {T_step : SeqOutcome Latent S.Result (Data r_ds) → ℝ≥0∞} {T_rest : ℝ≥0∞} :
      (∀ t ∈ ν.support,
        t.data.Bounded w ∧
        (∀ i, P.input i = true → Fits w (encode o i)) ∧
        (P.prepare encode o t.data).Bounded w ∧
        step P.code (P.prepare encode o t.data)
          ((μ_step t).map StepOutcome.data) (T_step t) ∧
        ∀ q ∈ (μ_step t).support,
          q.data.Bounded w ∧
          decode o q.data.regs = some q.result ∧
          Modifies (Block.mk base space).footprint t.data.mem q.data.mem) →
      ExecStepsBy step P S Latent w base space encode decode ops
        (ν.bind fun t => (μ_step t).map (t.appendStep o))
        ν_final T_rest →
      ExecStepsBy step P S Latent w base space encode decode (o :: ops) ν ν_final
        ((∑' t, ν t * T_step t) + T_rest)

/-- Lift an `ExecStepsBy` derivation along a pointwise implication between step predicates. -/
theorem ExecStepsBy.mono_step {B : Basis} {r_ds k_init : ℕ}
    {step₁ step₂ : Code B r_ds → Data r_ds → PMF (Data r_ds) → ℝ≥0∞ → Prop}
    {P : SubroutineCode B r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base space : ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {ops : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (Data r_ds))} {T_ops : ℝ≥0∞}
    (h : ExecStepsBy step₁ P S Latent w base space encode decode ops ν ν_final T_ops)
    (himp : ∀ {c x μ T}, step₁ c x μ T → step₂ c x μ T) :
    ExecStepsBy step₂ P S Latent w base space encode decode ops ν ν_final T_ops := by
  induction h with
  | nil ν => exact .nil ν
  | cons hs _ ih =>
    exact .cons (fun t ht => let ⟨a, b, c, d, e⟩ := hs t ht; ⟨a, b, c, himp d, e⟩) ih

/-- Multi-operation distributional execution relation across an oblivious sequence
`ops : List S.Op`, instantiating `ExecStepsBy` with `ExecCodeDist w`. -/
abbrev ExecSteps {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds k_init)
    (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (w base space : ℕ)
    (encode : S.Op → Fin r_ds → ℕ)
    (decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)) :
    List S.Op → PMF (SeqOutcome Latent S.Result (Data r_ds)) →
      PMF (SeqOutcome Latent S.Result (Data r_ds)) → ℝ≥0∞ → Prop :=
  ExecStepsBy (ExecCodeDist w) P S Latent w base space encode decode

/-- Alias for `ExecStepsBy.nil` specialized to `ExecSteps`. -/
theorem ExecSteps.nil {B : Basis} {r_ds k_init : ℕ}
    {P : SubroutineCode B r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base space : ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    (ν : PMF (SeqOutcome Latent S.Result (Data r_ds))) :
    ExecSteps P S Latent w base space encode decode [] ν ν 0 :=
  ExecStepsBy.nil ν

/-- Alias for `ExecStepsBy.cons` specialized to `ExecSteps`. -/
theorem ExecSteps.cons {B : Basis} {r_ds k_init : ℕ}
    {P : SubroutineCode B r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base space : ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {o : S.Op} {ops : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (Data r_ds))}
    {μ_step :
      SeqOutcome Latent S.Result (Data r_ds) → PMF (StepOutcome Latent (S.Result o) (Data r_ds))}
    {T_step : SeqOutcome Latent S.Result (Data r_ds) → ℝ≥0∞} {T_rest : ℝ≥0∞}
    (hstep : ∀ t ∈ ν.support,
      t.data.Bounded w ∧
      (∀ i, P.input i = true → Fits w (encode o i)) ∧
      (P.prepare encode o t.data).Bounded w ∧
      ExecCodeDist w P.code (P.prepare encode o t.data)
        ((μ_step t).map StepOutcome.data) (T_step t) ∧
      ∀ q ∈ (μ_step t).support,
        q.data.Bounded w ∧
        decode o q.data.regs = some q.result ∧
        Modifies (Block.mk base space).footprint t.data.mem q.data.mem)
    (hrest : ExecSteps P S Latent w base space encode decode ops
      (ν.bind fun t => (μ_step t).map (t.appendStep o)) ν_final T_rest) :
    ExecSteps P S Latent w base space encode decode (o :: ops) ν ν_final
      ((∑' t, ν t * T_step t) + T_rest) :=
  ExecStepsBy.cons hstep hrest

/-- `ExecSteps` preserves `Data.Bounded w` on every state in the support of `ν_final` whenever
every state in the support of `ν` is word-bounded. -/
theorem ExecSteps.bounded {B : Basis} {r_ds k_init : ℕ}
    {P : SubroutineCode B r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base space : ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {ops : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (Data r_ds))} {T_ops : ℝ≥0∞}
    (h : ExecSteps P S Latent w base space encode decode ops ν ν_final T_ops)
    (hbdd : ∀ t ∈ ν.support, t.data.Bounded w) :
    ∀ t ∈ ν_final.support, t.data.Bounded w := by
  induction h with
  | nil _ => exact hbdd
  | cons hstep _ ih =>
    refine ih (Cslib.Probability.PMF.forall_mem_support_bind.mpr fun t ht => ?_)
    rw [PMF.support_map, Set.forall_mem_image]
    exact fun q hq => ((hstep t ht).2.2.2.2 q hq).1

/-- Every operation `o ∈ ops` in an `ExecSteps` derivation has word-bounded encoded arguments on
all input registers of `P`. -/
theorem ExecSteps.arguments_fit {B : Basis} {r_ds k_init : ℕ}
    {P : SubroutineCode B r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base space : ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {ops : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (Data r_ds))} {T_ops : ℝ≥0∞}
    (h : ExecSteps P S Latent w base space encode decode ops ν ν_final T_ops) :
    ∀ o ∈ ops, ∀ i, P.input i = true → Fits w (encode o i) := by
  induction h with
  | nil _ => intro _ ho; cases ho
  | @cons o' _ ν' _ _ _ _ hstep _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho'
    · obtain ⟨t₀, ht₀⟩ := ν'.support_nonempty
      exact (hstep t₀ ht₀).2.1
    · exact ih o ho'

/-- Lift an `ExecSteps` derivation along a basis simulation `φ : B.Simulates B'`. -/
theorem ExecSteps.mapSimulates {B B' : Basis} {r_ds k_init : ℕ}
    (φ : B.Simulates B')
    {P : SubroutineCode B r_ds k_init}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w base space : ℕ}
    {encode : S.Op → Fin r_ds → ℕ}
    {decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)}
    {ops : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (Data r_ds))} {T_ops : ℝ≥0∞}
    (h : ExecSteps P S Latent w base space encode decode ops ν ν_final T_ops) :
    ExecSteps (P.mapSimulates φ) S Latent w base space encode decode ops ν ν_final T_ops := by
  induction h with
  | nil ν => exact .nil ν
  | cons hstep _ ih =>
    exact .cons (fun t ht =>
      let ⟨hbdd, hfit, hprep, he, hq⟩ := hstep t ht; ⟨hbdd, hfit, hprep, he.mapSimulates φ, hq⟩) ih

end Cslib.DataStructure.WordRAM.Randomized

namespace Cslib.DataStructure.WordRAM.Randomized

/-! ## `ObliviousSequenceImpl`: Word-RAM implementation for an `ObliviousSequenceSpec` -/

/-- Reusable Word-RAM subroutine implementation certificate for a randomized data structure
`P : SubroutineCode B r_ds k_init` realizing an oblivious-sequence specification
`S : DataStructure.ObliviousSequenceSpec` at word width `w`, base address `base`, and runtime
parameters `params`. -/
structure ObliviousSequenceImpl {B : Basis} {r_ds k_init : ℕ}
    (P : SubroutineCode B r_ds k_init)
    (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (w base : ℕ) (params : Fin k_init → ℕ) : Type (max u v (z + 1)) where
  /-- Internal latent state type (e.g. a hash seed or coupled relational state). -/
  Latent : Type z
  /-- Contiguous memory footprint length `[base, base + space)`. -/
  space : ℕ
  /-- Worst-case instruction bound for `P.allocSpan`. -/
  spanTime : ℕ
  /-- Expected instruction bound for `P.initSetup`. -/
  setupTime : ℝ≥0∞
  /-- Upper bound on initial concrete potential after initialization (`0` when unamortized). -/
  initPotential : ℕ := 0
  /-- Per-operation instruction charge. -/
  charge : S.Op → ℕ
  /-- Distributional invariant on the initial coupled state distribution produced by `P.initSetup`.
  -/
  initInv : PMF (LatentState Latent (Data r_ds)) → Prop
  /-- Standalone register encoding for argument delivery. -/
  encode : S.Op → Fin r_ds → ℕ
  /-- Output decoder reading typed operation observations from final registers. -/
  decode : (o : S.Op) → (Fin r_ds → ℕ) → Option (S.Result o)
  /-- Initial distributions satisfying `initInv` are supported on word-bounded states. -/
  bounded : ∀ {ν : PMF (LatentState Latent (Data r_ds))}, initInv ν →
    ∀ t ∈ ν.support, t.data.Bounded w
  /-- Distinctness of registers used by `zeroFillCode` relative to `baseReg` and `frontierReg`. -/
  clear_nodup : [P.curReg, P.zeroReg, P.oneReg, P.baseReg, P.frontierReg].Nodup
  /-- Initialization parameter registers are not overwritten by `zeroFillCode`. -/
  params_not_clear : ∀ j, P.initParams j ∉ [P.curReg, P.zeroReg, P.oneReg]
  /-- `P.incCur` increments `P.curReg` by `1` when `P.oneReg = 1` and the sum fits in `w` bits. -/
  incCur_eval : ∀ {x : Data r_ds}, x.regs P.oneReg = 1 → Fits w (x.regs P.curReg + 1) →
    P.incCur.eval w x = some (x.set P.curReg (x.regs P.curReg + 1))
  /-- Execution of `P.allocSpan`: records `baseReg = base` and advances `frontierReg`. -/
  span_exec : ∀ {x : Data r_ds},
    x.Bounded w → x.regs P.frontierReg = base → (∀ j, x.regs (P.initParams j) = params j) →
    ∃ x₁, ExecWithin w P.allocSpan x x₁ spanTime ∧ x₁.mem = x.mem ∧
      x₁.regs P.baseReg = base ∧ x₁.regs P.frontierReg = base + space ∧
      (∀ j, x₁.regs (P.initParams j) = params j)
  /-- Execution of `P.initSetup` once `[base, base + space)` holds zeros, producing an initial
  coupled state distribution `ν₀ : PMF (LatentState Latent (Data r_ds))` satisfying `initInv ν₀`. -/
  setup_exec : ∀ {x₁ : Data r_ds},
    x₁.Bounded w → x₁.regs P.baseReg = base → x₁.regs P.frontierReg = base + space →
    (∀ j, x₁.regs (P.initParams j) = params j) →
    (∀ a ∈ (Block.mk base space).footprint, x₁.mem a = 0) →
    ∃ ν₀ : PMF (LatentState Latent (Data r_ds)),
      ExecCodeDist w P.initSetup x₁ (ν₀.map LatentState.data) setupTime ∧
      initInv ν₀ ∧
      ∀ t ∈ ν₀.support,
        t.data.Bounded w ∧
        t.data.regs P.frontierReg = base + space ∧
        Modifies (Block.mk base space).footprint x₁.mem t.data.mem
  /-- Multi-operation execution across any admissible oblivious sequence `ops : List S.Op` from any
  initial distribution `ν₀` satisfying `initInv ν₀`, certifying both `S.Contract ops` on the joint
  output transcript distribution and the expected instruction bound. -/
  steps_exec : ∀ (ops : List S.Op) (ν₀ : PMF (LatentState Latent (Data r_ds))),
    S.ValidOpSeq ops → initInv ν₀ →
    ∃ (ν_final : PMF (SeqOutcome Latent S.Result (Data r_ds))) (T_ops : ℝ≥0∞),
      ExecSteps P S Latent w base space encode decode ops
        (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ (initPotential : ℝ≥0∞) + ((ops.map charge).sum : ℝ≥0∞)

namespace ObliviousSequenceImpl

variable {B B' : Basis} {r_ds k_init w base : ℕ}
  {P : SubroutineCode B r_ds k_init}
  {S : DataStructure.ObliviousSequenceSpec.{u, v}}
  {params : Fin k_init → ℕ}

/-- Deliver externally encoded arguments without executing a native instruction or decoding a
result. Maintained memory and persistent registers are preserved. -/
def prepare (C : ObliviousSequenceImpl.{u, v, z} P S w base params)
    (o : S.Op) (x : Data r_ds) : Data r_ds :=
  P.prepare C.encode o x

/-- Total expected instruction bound for `P.initFresh` (`spanTime + setupTime`). -/
@[expose] def initTime (C : ObliviousSequenceImpl.{u, v, z} P S w base params) : ℝ≥0∞ :=
  (C.spanTime : ℝ≥0∞) + C.setupTime

/-- Total expected instruction bound for `P.initClear` (`spanTime + (4 * space + 6) + setupTime`).
-/
@[expose] def initClearTime (C : ObliviousSequenceImpl.{u, v, z} P S w base params) : ℝ≥0∞ :=
  (C.spanTime : ℝ≥0∞) + ((4 * C.space + 6 : ℕ) : ℝ≥0∞) + C.setupTime

/-- Total operation charge summed across an operation sequence `ops : List S.Op`. -/
@[expose] def totalCharge (C : ObliviousSequenceImpl.{u, v, z} P S w base params)
    (ops : List S.Op) : ℕ :=
  (ops.map C.charge).sum

@[simp]
theorem totalCharge_nil (C : ObliviousSequenceImpl.{u, v, z} P S w base params) :
    C.totalCharge [] = 0 := rfl

@[simp]
theorem totalCharge_cons (C : ObliviousSequenceImpl.{u, v, z} P S w base params)
    (o : S.Op) (ops : List S.Op) :
    C.totalCharge (o :: ops) = C.charge o + C.totalCharge ops := by
  simp [totalCharge]

/-- Specialization of `ExecSteps` to an `ObliviousSequenceImpl` certificate `C`. -/
abbrev Steps (C : ObliviousSequenceImpl.{u, v, z} P S w base params) :
    List S.Op → PMF (SeqOutcome C.Latent S.Result (Data r_ds)) →
      PMF (SeqOutcome C.Latent S.Result (Data r_ds)) → ℝ≥0∞ → Prop :=
  ExecSteps P S C.Latent w base C.space C.encode C.decode

/-- Parameterized multi-operation execution hypothesis asserting that every valid sequence on `C`
executes under `steps`, satisfies `S.Contract`, and fits within `C.initPotential` plus summed
charges. -/
@[expose] def HasStepsBy (C : ObliviousSequenceImpl.{u, v, z} P S w base params)
    (steps : List S.Op → PMF (SeqOutcome C.Latent S.Result (Data r_ds)) →
      PMF (SeqOutcome C.Latent S.Result (Data r_ds)) → ℝ≥0∞ → Prop) : Prop :=
  ∀ (ops : List S.Op) (ν₀ : PMF (LatentState C.Latent (Data r_ds))),
    S.ValidOpSeq ops → C.initInv ν₀ →
    ∃ (ν_final : PMF (SeqOutcome C.Latent S.Result (Data r_ds))) (T_ops : ℝ≥0∞),
      steps ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ (C.initPotential : ℝ≥0∞) + ((ops.map C.charge).sum : ℝ≥0∞)

/-- Transport an `ObliviousSequenceImpl` certificate along a basis simulation `φ : B.Simulates B'`.
-/
def mapSimulates (φ : B.Simulates B')
    (C : ObliviousSequenceImpl.{u, v, z} P S w base params) :
    ObliviousSequenceImpl.{u, v, z} (P.mapSimulates φ) S w base params where
  Latent := C.Latent
  space := C.space
  spanTime := C.spanTime
  setupTime := C.setupTime
  initPotential := C.initPotential
  charge := C.charge
  initInv := C.initInv
  encode := C.encode
  decode := C.decode
  bounded := C.bounded
  clear_nodup := C.clear_nodup
  params_not_clear := C.params_not_clear
  incCur_eval h1 hfit := Op.eval_mapSimulates_of_some φ (C.incCur_eval h1 hfit)
  span_exec hx hfr hpar := by
    obtain ⟨x₁, he, hmem, hb, hfr₁, hpar₁⟩ := C.span_exec hx hfr hpar
    exact ⟨x₁, he.mapSimulates φ, hmem, hb, hfr₁, hpar₁⟩
  setup_exec hx₁ hb hfr hpar hz := by
    obtain ⟨ν₀, he, hinv, hsupp⟩ := C.setup_exec hx₁ hb hfr hpar hz
    exact ⟨ν₀, he.mapSimulates φ, hinv, hsupp⟩
  steps_exec ops ν₀ hv hinv := by
    obtain ⟨ν_final, T_ops, hex, hcontract, hcost⟩ := C.steps_exec ops ν₀ hv hinv
    exact ⟨ν_final, T_ops, hex.mapSimulates φ, hcontract, hcost⟩

/-- Lift an exact-basis `ObliviousSequenceImpl` certificate to `Basis.standard`. -/
abbrev toStandard {P : SubroutineCode .exact r_ds k_init}
    (C : ObliviousSequenceImpl.{u, v, z} P S w base params) :
    ObliviousSequenceImpl.{u, v, z} P.toStandard S w base params :=
  C.mapSimulates .exactStandard

/-- Lifting the certificate to the standard basis preserves the initialization budget. -/
theorem toStandard_initTime {P : SubroutineCode .exact r_ds k_init}
    (C : ObliviousSequenceImpl.{u, v, z} P S w base params) :
    C.toStandard.initTime = C.initTime := by rfl

/-- Expected-time execution of `P.initFresh` when `[base, base + C.space)` already holds zeros. -/
theorem initFresh_exec (C : ObliviousSequenceImpl.{u, v, z} P S w base params)
    {x : Data r_ds} (hx : x.Bounded w) (hfr : x.regs P.frontierReg = base)
    (hpar : ∀ j, x.regs (P.initParams j) = params j)
    (hz : ∀ a ∈ (Block.mk base C.space).footprint, x.mem a = 0) :
    ∃ ν₀ : PMF (LatentState C.Latent (Data r_ds)),
      ExecCodeDist w P.initFresh x (ν₀.map LatentState.data) C.initTime ∧
      C.initInv ν₀ ∧
      ∀ t ∈ ν₀.support,
        t.data.Bounded w ∧
        t.data.regs P.frontierReg = base + C.space ∧
        Modifies (Block.mk base C.space).footprint x.mem t.data.mem := by
  obtain ⟨x₁, he_span, hmem₁, hb₁, hfr₁, hpar₁⟩ := C.span_exec hx hfr hpar
  obtain ⟨ν₀, he_setup, hinv, hsupp⟩ :=
    C.setup_exec (he_span.bounded hx) hb₁ hfr₁ hpar₁ (by rw [hmem₁]; exact hz)
  rw [hmem₁] at hsupp
  exact ⟨ν₀, (ExecCodeDist.of_execWithin he_span).seq_pure he_setup, hinv, hsupp⟩

/-- Expected-time execution of `P.initClear` on arbitrary dirty memory. -/
theorem initClear_exec (C : ObliviousSequenceImpl.{u, v, z} P S w base params)
    {x : Data r_ds} (hx : x.Bounded w) (hfr : x.regs P.frontierReg = base)
    (hpar : ∀ j, x.regs (P.initParams j) = params j) :
    ∃ ν₀ : PMF (LatentState C.Latent (Data r_ds)),
      ExecCodeDist w P.initClear x (ν₀.map LatentState.data) C.initClearTime ∧
      C.initInv ν₀ ∧
      ∀ t ∈ ν₀.support,
        t.data.Bounded w ∧
        t.data.regs P.frontierReg = base + C.space ∧
        Modifies (Block.mk base C.space).footprint x.mem t.data.mem := by
  obtain ⟨x₁, he_span, hmem₁, hb₁, hfr₁, hpar₁⟩ := C.span_exec hx hfr hpar
  obtain ⟨x₂, he_zero, hx₂, hb₂, hfr₂, hpar₂, hz₂, hmod₂⟩ := P.zeroFillCode_exec C.clear_nodup
    C.params_not_clear C.incCur_eval (he_span.bounded hx) hb₁ hfr₁ hpar₁
  obtain ⟨ν₀, he_setup, hinv, hsupp⟩ := C.setup_exec hx₂ hb₂ hfr₂ hpar₂ hz₂
  rw [hmem₁] at hmod₂
  refine ⟨ν₀, ?_, hinv, fun t ht => ?_⟩
  · unfold SubroutineCode.initClear initClearTime
    rw [add_assoc]
    exact (ExecCodeDist.of_execWithin he_span).seq_pure
      ((ExecCodeDist.of_execWithin he_zero).seq_pure he_setup)
  · obtain ⟨hbdd_t, hfr_t, hmod_t⟩ := hsupp t ht
    exact ⟨hbdd_t, hfr_t, by simpa only [Finset.union_self] using hmod₂.trans hmod_t⟩

private theorem seq_expected_of_init (C : ObliviousSequenceImpl.{u, v, z} P S w base params)
    {c_init : Code B r_ds} {T_init : ℝ≥0∞} {x : Data r_ds} (ops : List S.Op) (hv : S.ValidOpSeq ops)
    (hinit : ∃ ν₀ : PMF (LatentState C.Latent (Data r_ds)),
      ExecCodeDist w c_init x (ν₀.map LatentState.data) T_init ∧ C.initInv ν₀) :
    ∃ (ν₀ : PMF (LatentState C.Latent (Data r_ds)))
      (ν_final : PMF (SeqOutcome C.Latent S.Result (Data r_ds))) (T_ops : ℝ≥0∞),
      ExecCodeDist w c_init x (ν₀.map LatentState.data) T_init ∧
      C.Steps ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      (∀ t ∈ ν_final.support, t.data.Bounded w) ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_init + T_ops ≤
        T_init + (C.initPotential : ℝ≥0∞) + (C.totalCharge ops : ℝ≥0∞) := by
  obtain ⟨ν₀, he_init, hinv⟩ := hinit
  obtain ⟨ν_final, T_ops, hex, hcontract, hcost⟩ := C.steps_exec ops ν₀ hv hinv
  exact ⟨ν₀, ν_final, T_ops, he_init, hex,
    hex.bounded (SeedCoupled.forall_support_map_ofLatentState (C.bounded hinv)),
    hcontract, (add_le_add le_rfl hcost).trans_eq (add_assoc _ _ _).symm⟩

/-- **End-to-end expected-time and distributional correctness theorem from fresh initialization
(`seq_expected`).**
Starting from zeroed `[base, base + C.space)`, `P.initFresh` followed by any admissible oblivious
operation sequence `ops : List S.Op` (`S.ValidOpSeq ops`) executes in expected time at most
`C.initTime + C.initPotential + C.totalCharge ops`, preserves `Data.Bounded w` on `ν_final.support`,
and induces an output transcript distribution `ν_final.map SeqOutcome.transcript` satisfying
`S.Contract ops`. -/
theorem seq_expected (C : ObliviousSequenceImpl.{u, v, z} P S w base params)
    {x : Data r_ds} (ops : List S.Op)
    (hx : x.Bounded w) (hfr : x.regs P.frontierReg = base)
    (hpar : ∀ j, x.regs (P.initParams j) = params j)
    (hz : ∀ a ∈ (Block.mk base C.space).footprint, x.mem a = 0)
    (hv : S.ValidOpSeq ops) :
    ∃ (ν₀ : PMF (LatentState C.Latent (Data r_ds)))
      (ν_final : PMF (SeqOutcome C.Latent S.Result (Data r_ds))) (T_ops : ℝ≥0∞),
      ExecCodeDist w P.initFresh x (ν₀.map LatentState.data) C.initTime ∧
      C.Steps ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      (∀ t ∈ ν_final.support, t.data.Bounded w) ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      C.initTime + T_ops ≤
        C.initTime + (C.initPotential : ℝ≥0∞) + (C.totalCharge ops : ℝ≥0∞) :=
  let ⟨ν₀, he, hinv, _⟩ := C.initFresh_exec hx hfr hpar hz
  C.seq_expected_of_init ops hv ⟨ν₀, he, hinv⟩

/-- **End-to-end expected-time and distributional correctness theorem from dirty memory
(`seq_expected_clear`).** -/
theorem seq_expected_clear (C : ObliviousSequenceImpl.{u, v, z} P S w base params)
    {x : Data r_ds} (ops : List S.Op)
    (hx : x.Bounded w) (hfr : x.regs P.frontierReg = base)
    (hpar : ∀ j, x.regs (P.initParams j) = params j)
    (hv : S.ValidOpSeq ops) :
    ∃ (ν₀ : PMF (LatentState C.Latent (Data r_ds)))
      (ν_final : PMF (SeqOutcome C.Latent S.Result (Data r_ds))) (T_ops : ℝ≥0∞),
      ExecCodeDist w P.initClear x (ν₀.map LatentState.data) C.initClearTime ∧
      C.Steps ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      (∀ t ∈ ν_final.support, t.data.Bounded w) ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      C.initClearTime + T_ops ≤
        C.initClearTime + (C.initPotential : ℝ≥0∞) + (C.totalCharge ops : ℝ≥0∞) :=
  let ⟨ν₀, he, hinv, _⟩ := C.initClear_exec hx hfr hpar
  C.seq_expected_of_init ops hv ⟨ν₀, he, hinv⟩

end ObliviousSequenceImpl

end Cslib.DataStructure.WordRAM.Randomized

/-! ## Canonical Embedding of `StateTransitionImpl` into `ObliviousSequenceImpl` -/

namespace Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl

open Cslib.WordRAM Cslib.DataStructure.WordRAM.Randomized

variable {B : Basis} {r_ds k_init w base : ℕ}
  {P : SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
  {params : Fin k_init → ℕ} {s₀ : D.State}

private theorem toObliviousSequenceImpl_setup_exec
    (C : StateTransitionImpl P D w base params s₀) {x₁ : Data r_ds}
    (hx₁ : x₁.Bounded w) (hb : x₁.regs P.baseReg = base)
    (hfr : x₁.regs P.frontierReg = base + C.space)
    (hpar : ∀ j, x₁.regs (P.initParams j) = params j)
    (hz : ∀ a ∈ (Block.mk base C.space).footprint, x₁.mem a = 0) :
    ∃ ν₀ : PMF (LatentState (TraceLatent D C.Seed) (Data r_ds)),
      ExecCodeDist w P.initSetup x₁ (ν₀.map LatentState.data) C.setupTime ∧
      TraceInitInv s₀ (.unconditional C.seedLaw C.seedSlack) C.rep C.potential C.initPotential ν₀ ∧
      ∀ t ∈ ν₀.support,
        t.data.Bounded w ∧ t.data.regs P.frontierReg = base + C.space ∧
        Modifies (Block.mk base C.space).footprint x₁.mem t.data.mem := by
  obtain ⟨ν₀, he, hseed, hsupp⟩ := C.setup_exec hx₁ hb hfr hpar hz
  obtain ⟨hmarg, hinv, hpost⟩ := SeedCoupled.traceInit_lift
    (sc := .unconditional C.seedLaw C.seedSlack)
    (fun d => d.Bounded w ∧ d.regs P.frontierReg = base + C.space ∧
      Modifies (Block.mk base C.space).footprint x₁.mem d.mem)
    hseed fun p hp =>
      let ⟨hfr', hrep, hpot, hmod⟩ := hsupp p hp; ⟨hrep, hpot, C.bounded hrep, hfr', hmod⟩
  exact ⟨_, he.congr_dist hmarg le_rfl, hinv, hpost⟩

private theorem toObliviousSequenceImpl_steps_exec
    (C : StateTransitionImpl P D w base params s₀)
    (opCharge : D.Op → ℕ) (hcharge : ∀ s o, D.valid s o → C.charge s o ≤ opCharge o)
    (ops : List D.Op) (ν₀ : PMF (LatentState (TraceLatent D C.Seed) (Data r_ds)))
    (hv : (D.toObliviousSequenceSpec s₀).ValidOpSeq ops)
    (hinv : TraceInitInv s₀ (.unconditional C.seedLaw C.seedSlack)
      C.rep C.potential C.initPotential ν₀) :
    ∃ (ν_final : PMF (SeqOutcome (TraceLatent D C.Seed) D.Result (Data r_ds))) (T_ops : ℝ≥0∞),
      DataStructure.WordRAM.Randomized.ExecSteps P (D.toObliviousSequenceSpec s₀)
        (TraceLatent D C.Seed) w base C.space C.encode C.decode ops
        (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      (D.toObliviousSequenceSpec s₀).Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ (C.initPotential : ℝ≥0∞) + ((ops.map opCharge).sum : ℝ≥0∞) :=
  SeedCoupled.toOblivious_steps_exec (singleState := C.singleState)
    opCharge hcharge (fun ⟨_, hrep', _⟩ => hrep')
    (fun _ => DataStructure.WordRAM.Randomized.ExecSteps P (D.toObliviousSequenceSpec s₀)
      (TraceLatent D C.Seed) w base C.space C.encode C.decode)
    (fun _ o x μ T =>
      x.Bounded w ∧ (∀ i, P.input i = true → Fits w (C.encode o i)) ∧
      (P.prepare C.encode o x).Bounded w ∧
      ExecCodeDist w P.code (P.prepare C.encode o x) μ T)
    (fun _ o x y a =>
      y.Bounded w ∧ C.decode o y.regs = some a ∧
      Modifies (Block.mk base C.space).footprint x.mem y.mem)
    (fun _ ν => .nil (S := D.toObliviousSequenceSpec s₀) ν)
    (fun hstep hrest => .cons (fun t ht =>
      let ⟨⟨hb, hf, hp, he⟩, hq⟩ := hstep t ht; ⟨hb, hf, hp, he, hq⟩) hrest)
    (fun _ hvo hr he =>
      ⟨C.bounded hr, C.arguments_fit _ hvo,
        C.prepare_bounded (C.bounded hr) (C.arguments_fit _ hvo), he⟩)
    (fun _ ⟨hdec, hr', hmod⟩ => ⟨C.bounded hr', hdec, hmod⟩)
    ops ν₀ hv hinv
    fun ν_rel hs₀ hseed hrep hsingle =>
      C.steps_expected_amortized ops ν_rel (fun t ht => by rwa [hs₀ t ht]) hseed hrep hsingle

/-- Canonical embedding of any relational
`Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl` certificate into
`ObliviousSequenceImpl` realizing `D.toObliviousSequenceSpec s₀`, given a state-independent
operation charge bound `opCharge : D.Op → ℕ` such that
`∀ s o, D.valid s o → C.charge s o ≤ opCharge o`. -/
@[expose, simps -fullyApplied space initPotential charge]
noncomputable def toObliviousSequenceImpl (C : StateTransitionImpl P D w base params s₀)
    (opCharge : D.Op → ℕ := C.charge s₀)
    (hcharge : ∀ s o, D.valid s o → C.charge s o ≤ opCharge o := by intros; exact le_rfl) :
    ObliviousSequenceImpl.{v, z, max u v z} P (D.toObliviousSequenceSpec s₀) w base params where
  Latent := TraceLatent D C.Seed
  space := C.space
  spanTime := C.spanTime
  setupTime := C.setupTime
  initPotential := C.initPotential
  charge := opCharge
  initInv :=
    TraceInitInv s₀ (.unconditional C.seedLaw C.seedSlack) C.rep C.potential C.initPotential
  encode := C.encode
  decode := C.decode
  bounded hinv _ ht := let ⟨_, _, hrep, _⟩ := hinv.2 _ ht; C.bounded hrep
  clear_nodup := C.clear_nodup
  params_not_clear := C.params_not_clear
  incCur_eval := C.incCur_eval
  span_exec := C.span_exec
  setup_exec hx₁ hb hfr hpar hz := by
    exact C.toObliviousSequenceImpl_setup_exec hx₁ hb hfr hpar hz
  steps_exec ops ν₀ hv hinv := by
    exact C.toObliviousSequenceImpl_steps_exec opCharge hcharge ops ν₀ hv hinv

end Cslib.DataStructure.WordRAM.Randomized.StateTransitionImpl
