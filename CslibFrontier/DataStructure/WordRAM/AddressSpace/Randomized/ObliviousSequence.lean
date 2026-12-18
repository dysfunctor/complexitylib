/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.StateTransition.ObliviousSequence
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Randomized.StateTransition
import CslibFrontier.Tactic.SuppCases

/-!
# Oblivious-Sequence Three-Address-Space Word RAM Implementations

This module connects state-free oblivious-sequence specifications
(`Cslib.DataStructure.ObliviousSequenceSpec`) to randomized three-address-space word RAM code
bundles (`Cslib.DataStructure.WordRAM.AddressSpace.DSCode`), parameterized uniformly by
`resizeMode : ResizeMode` across `.fixed` and `.full` persistent state banks.

A single parameterized alias `ExecStepsBy` (specializing
`Cslib.DataStructure.SeedCoupled.PrefixExecSteps`) instantiates both pre-`halt` execution
(`ExecSteps`, over `CodeExecStore`) and total-step flat-program execution (`ExecProgramSteps`, over
`ExecProgramDist`). Shared latent-state, step-outcome, and accumulated-transcript records and the
canonical embedding `StateTransitionImpl.toObliviousSequenceImpl` delegate directly to
`Cslib.DataStructure.SeedCoupled`.

The core `CslibFrontier.Computability.WordRAM.AddressSpace` hierarchy remains independent of
`StateTransitionSpec`.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousPeakFits`: trajectory-relative
  CPU-width peak-frontier guard along remaining operations `remOps` after prefix `prefOps`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ExecStepsBy`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ExecSteps`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ExecProgramSteps`: shared multi-operation
  execution judgment specializing `SeedCoupled.PrefixExecSteps` to `CodeExecStore` and flat
  `ExecProgramDist`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequenceImpl`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequenceImpl.totalCharge`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequenceImpl.mapSimulates`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequenceImpl.toStandard`:
  oblivious-sequence implementation certificate, summed operation charge, and basis simulation
  transport (including `Basis.exact` to `Basis.standard`).
* `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.StateTransitionImpl.toObliviousSequenceImpl`:
  canonical embedding of any relational `Randomized.StateTransitionImpl` into
  `ObliviousSequenceImpl` realizing `D.toObliviousSequenceSpec s₀`.

## Main results

* `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ExecStepsBy.mono_step`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ExecStepsBy.bounded`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ExecStepsBy.frontier_le`: step-rule
  monotonicity, state boundedness and cell-width preservation, and resting frontier bounds.
* `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ExecSteps.toExecProgramSteps`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.not_execProgramSteps_halt`: conversion from
  pre-`halt` `CodeExecStore` sequences to total-step `ExecProgramDist` sequences and rejection of a
  trivial `[.halt]` operation stub.
* `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequenceImpl.seq_expected`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequenceImpl.seq_toExecProgramDist`:
  end-to-end resting-frontier, `S.Contract`, and post-initialization expected-time soundness
  theorems for pre-`halt` and total-step flat execution (kept separate from `C.initTime` so
  bounds remain non-vacuous when `C.initTime = ⊤`).

## References

* [MitzenmacherUpfal2017] Michael Mitzenmacher and Eli Upfal, *Probability and Computing*, 2nd ed.,
  Cambridge University Press, 2017, Section 2.1 (background on discrete expectation).
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.WordRAM.AddressSpace.Randomized

open Cslib.WordRAM Cslib.WordRAM.AddressSpace Cslib.DataStructure
open Cslib.DataStructure.WordRAM.AddressSpace
open Cslib.DataStructure.SeedCoupled (LatentState StepOutcome SeqOutcome TraceLatent TraceInitInv)

universe u v z

/-- Project the `data` field of a `LatentState` carrying a full three-address-space store down to
its persistent `.state` address space. -/
@[expose] def latentStatePort {Latent : Type z}
    (t : LatentState Latent (AddressSpaceStore ThreeAddressSpacePort)) :
    LatentState Latent WordRAM.AddressSpace :=
  ⟨t.latent, t.data .state⟩

/-- Trajectory-relative CPU-width fit predicate along remaining oblivious operations `remOps` after
prefix `prefOps`. -/
@[expose] def ObliviousPeakFits {Op : Type u} (w : ℕ) (peakSpaceBound : List Op → Op → ℕ) :
    List Op → List Op → Prop
  | _, [] => True
  | prefOps, o :: ops =>
    Fits w (peakSpaceBound prefOps o) ∧ ObliviousPeakFits w peakSpaceBound (prefOps ++ [o]) ops

/-- Transport `ObliviousPeakFits` along a pointwise implication on per-step peak-frontier fits. -/
theorem ObliviousPeakFits.of_imp {Op : Type u} {w₁ w₂ : ℕ}
    {pk₁ pk₂ : List Op → Op → ℕ} {pref ops : List Op}
    (h : ObliviousPeakFits w₂ pk₂ pref ops)
    (himp : ∀ pref' o, Fits w₂ (pk₂ pref' o) → Fits w₁ (pk₁ pref' o)) :
    ObliviousPeakFits w₁ pk₁ pref ops := by
  induction ops generalizing pref with
  | nil => trivial
  | cons o _ ih => exact ⟨himp pref o h.1, ih h.2⟩

/-! ## Multi-operation distributional execution (`ExecStepsBy`, `ExecSteps`, `ExecProgramSteps`) -/

/-- Parameterized multi-operation distributional execution across remaining operations `remOps`
after prefix `prefOps`, threaded through per-step store execution judgment `step`, specializing
`SeedCoupled.PrefixExecSteps`. -/
abbrev ExecStepsBy
    (step : AddressSpaceStore ThreeAddressSpacePort → (ThreeAddressSpacePort → ℕ) → ℝ≥0∞ →
      PMF (AddressSpaceStore ThreeAddressSpacePort) → Prop)
    (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (stateWidth outWidth : ℕ)
    (spaceBound : List S.Op → ℕ)
    (peakSpaceBound : List S.Op → S.Op → ℕ)
    (encodeOp : S.Op → WordRAM.AddressSpace)
    (outLen : S.Op → ℕ)
    (decodeOp : (o : S.Op) → WordRAM.AddressSpace → Option (S.Result o)) :
    List S.Op → List S.Op →
      PMF (SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)) →
      PMF (SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)) → ℝ≥0∞ →
      Prop :=
  SeedCoupled.PrefixExecSteps fun prefOps o x μ T =>
    (x .state).Bounded ∧
    (x .state).width = stateWidth ∧
    (encodeOp o).Bounded ∧
    step (callStore (x .state) (encodeOp o) outWidth (outLen o))
      (threeAddressSpacePeak (peakSpaceBound prefOps o) (encodeOp o).frontier (outLen o))
      T (μ.map StepOutcome.data) ∧
    ∀ q ∈ μ.support,
      (q.data .state).Bounded ∧
      (q.data .state).width = stateWidth ∧
      (q.data .state).frontier ≤ spaceBound (prefOps ++ [o]) ∧
      decodeOp o (q.data .output) = some q.result

section ExecStepsByLemmas

variable {step step₁ step₂ : AddressSpaceStore ThreeAddressSpacePort →
    (ThreeAddressSpacePort → ℕ) → ℝ≥0∞ → PMF (AddressSpaceStore ThreeAddressSpacePort) → Prop}
  {S : DataStructure.ObliviousSequenceSpec.{u, v}} {Latent : Type z} {stateWidth outWidth : ℕ}
  {spaceBound : List S.Op → ℕ} {peakSpaceBound : List S.Op → S.Op → ℕ}
  {encodeOp : S.Op → WordRAM.AddressSpace} {outLen : S.Op → ℕ}
  {decodeOp : (o : S.Op) → WordRAM.AddressSpace → Option (S.Result o)}
  {prefOps remOps : List S.Op}
  {ν ν_final : PMF (SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort))}
  {T_ops : ℝ≥0∞}

/-- Transport an `ExecStepsBy` derivation along a pointwise implication on the step predicate. -/
theorem ExecStepsBy.mono_step
    (h : ExecStepsBy step₁ S Latent stateWidth outWidth spaceBound peakSpaceBound encodeOp outLen
      decodeOp prefOps remOps ν ν_final T_ops)
    (himp : ∀ {init peak T μ}, step₁ init peak T μ → step₂ init peak T μ) :
    ExecStepsBy step₂ S Latent stateWidth outWidth spaceBound peakSpaceBound encodeOp outLen
      decodeOp prefOps remOps ν ν_final T_ops :=
  h.mono fun ⟨hb, hw, hi, he, hq⟩ => ⟨hb, hw, hi, himp he, hq⟩

/-- `ExecStepsBy` preserves `.state` boundedness and cell bit-width `stateWidth`. -/
theorem ExecStepsBy.bounded
    (h : ExecStepsBy step S Latent stateWidth outWidth spaceBound peakSpaceBound encodeOp outLen
      decodeOp prefOps remOps ν ν_final T_ops)
    (hbdd : ∀ t ∈ ν.support, (t.data .state).Bounded ∧ (t.data .state).width = stateWidth) :
    ∀ t ∈ ν_final.support, (t.data .state).Bounded ∧ (t.data .state).width = stateWidth :=
  h.preserve (fun _ x => (x .state).Bounded ∧ (x .state).width = stateWidth)
    (fun _ ⟨_, _, _, _, hq_all⟩ q hq =>
      let ⟨hb, hw, _⟩ := hq_all q hq
      ⟨hb, hw⟩)
    hbdd

/-- `ExecStepsBy` establishes the resting `.state` frontier bound `spaceBound (prefOps ++ remOps)`
on `ν_final.support`. -/
theorem ExecStepsBy.frontier_le
    (h : ExecStepsBy step S Latent stateWidth outWidth spaceBound peakSpaceBound encodeOp outLen
      decodeOp prefOps remOps ν ν_final T_ops)
    (hfr : ∀ t ∈ ν.support, (t.data .state).frontier ≤ spaceBound prefOps) :
    ∀ t ∈ ν_final.support, (t.data .state).frontier ≤ spaceBound (prefOps ++ remOps) :=
  h.preserve (fun pref x => (x .state).frontier ≤ spaceBound pref)
    (fun _ ⟨_, _, _, _, hq_all⟩ q hq =>
      let ⟨_, _, hfr', _⟩ := hq_all q hq
      hfr')
    hfr

end ExecStepsByLemmas

/-- Pre-`halt` multi-operation oblivious execution specializing `ExecStepsBy` to
`CodeExecStore w P.opCode` (counting expected steps excluding each trailing `Instr.halt`). -/
abbrev ExecSteps {resizeMode : ResizeMode} {B : Basis} {r : ℕ}
    (P : DSCode resizeMode B r) (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (w stateWidth outWidth : ℕ)
    (spaceBound : List S.Op → ℕ) (peakSpaceBound : List S.Op → S.Op → ℕ)
    (encodeOp : S.Op → WordRAM.AddressSpace) (outLen : S.Op → ℕ)
    (decodeOp : (o : S.Op) → WordRAM.AddressSpace → Option (S.Result o)) :
    List S.Op → List S.Op →
      PMF (SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)) →
      PMF (SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)) → ℝ≥0∞ →
      Prop :=
  ExecStepsBy (CodeExecStore w P.opCode) S Latent stateWidth outWidth spaceBound peakSpaceBound
    encodeOp outLen decodeOp

/-- Compiled flat-program multi-operation oblivious execution specializing `ExecStepsBy` to
`ExecProgramDist w p_op`. -/
abbrev ExecProgramSteps {resizeMode : ResizeMode} {B : Basis} {r : ℕ}
    (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (Latent : Type z) (w stateWidth outWidth : ℕ)
    (spaceBound : List S.Op → ℕ) (peakSpaceBound : List S.Op → S.Op → ℕ)
    (encodeOp : S.Op → WordRAM.AddressSpace) (outLen : S.Op → ℕ)
    (decodeOp : (o : S.Op) → WordRAM.AddressSpace → Option (S.Result o))
    (p_op : Program (ThreeAddressSpaceSig (.readWrite resizeMode)) B r) :
    List S.Op → List S.Op →
      PMF (SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)) →
      PMF (SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)) → ℝ≥0∞ →
      Prop :=
  ExecStepsBy (fun init peak T μ => ExecProgramDist w p_op ⟨0, .init init⟩ peak T μ) S Latent
    stateWidth outWidth spaceBound peakSpaceBound encodeOp outLen decodeOp

/-- Convert a pre-`halt` `ExecSteps` derivation to `ExecProgramSteps ... P.opProg`, adding `+ 1`
expected step per operation for the trailing `Instr.halt`. -/
theorem ExecSteps.toExecProgramSteps {resizeMode : ResizeMode} {B : Basis} {r : ℕ}
    {P : DSCode resizeMode B r} {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w stateWidth outWidth : ℕ}
    {spaceBound : List S.Op → ℕ} {peakSpaceBound : List S.Op → S.Op → ℕ}
    {encodeOp : S.Op → WordRAM.AddressSpace} {outLen : S.Op → ℕ}
    {decodeOp : (o : S.Op) → WordRAM.AddressSpace → Option (S.Result o)}
    {prefOps remOps : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort))}
    {T_ops : ℝ≥0∞}
    (h : ExecSteps P S Latent w stateWidth outWidth spaceBound peakSpaceBound encodeOp outLen
      decodeOp prefOps remOps ν ν_final T_ops) :
    ExecProgramSteps S Latent w stateWidth outWidth spaceBound peakSpaceBound encodeOp outLen
      decodeOp P.opProg prefOps remOps ν ν_final (T_ops + (remOps.length : ℝ≥0∞)) :=
  h.add_one id

/-- A trivial `[.halt]` operation program cannot satisfy `ExecProgramSteps` on `o :: ops` when for
some supported `t ∈ ν.support`, no observation decoded from the zero-initialized `.output` bank can
extend `t.transcript` inside `ν_final.support` within `spaceBound (prefOps ++ [o])`. -/
theorem not_execProgramSteps_halt {resizeMode : ResizeMode} {B : Basis} {r : ℕ}
    {S : DataStructure.ObliviousSequenceSpec.{u, v}}
    {Latent : Type z} {w stateWidth outWidth : ℕ}
    {spaceBound : List S.Op → ℕ} {peakSpaceBound : List S.Op → S.Op → ℕ}
    {encodeOp : S.Op → WordRAM.AddressSpace} {outLen : S.Op → ℕ}
    {decodeOp : (o : S.Op) → WordRAM.AddressSpace → Option (S.Result o)}
    {prefOps : List S.Op} {o : S.Op} {ops : List S.Op}
    {ν ν_final : PMF (SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort))}
    {T_prog : ℝ≥0∞}
    {t : SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)}
    (ht : t ∈ ν.support)
    (hbad : ∀ a,
      decodeOp o (zeroAddressSpace outWidth (outLen o)) = some a →
      (t.data .state).frontier ≤ spaceBound (prefOps ++ [o]) →
      ∀ u ∈ ν_final.support, t.transcript ++ [⟨o, a⟩] <+: u.transcript → False) :
    ¬ExecProgramSteps (resizeMode := resizeMode) (B := B) (r := r) S Latent w stateWidth outWidth
      spaceBound peakSpaceBound encodeOp outLen decodeOp [.halt] prefOps (o :: ops)
      ν ν_final T_prog := by
  intro h
  cases h with
  | @cons _ _ _ _ _ μ_step _ _ hstep hrest =>
    obtain ⟨_, _, _, hprog, hq_all⟩ := hstep t ht
    obtain ⟨q, hq⟩ := (μ_step t).support_nonempty
    obtain ⟨_, _, hfr, hdec⟩ := hq_all q hq
    by_cases hqd : q.data = callStore (t.data .state) (encodeOp o) outWidth (outLen o)
    · rw [hqd] at hfr hdec
      have hnext : t.appendStep o q ∈
          (ν.bind fun s => (μ_step s).map (s.appendStep o)).support := by
        simp only [supp_norm]
        exact ⟨t, ht, q, hq, rfl⟩
      obtain ⟨u, hu, hpref⟩ := hrest.transcript_prefix hnext
      exact hbad q.result hdec hfr u hu hpref
    · have hdata : q.data ∈ ((μ_step t).map StepOutcome.data).support := by
        simp only [supp_norm]
        exact ⟨q, hq, rfl⟩
      exact not_execProgramDist_halt hdata hqd hprog

/-! ## `ObliviousSequenceImpl` certificate -/

/-- Randomized three-address-space word RAM implementation certificate for an oblivious-sequence
specification `S : DataStructure.ObliviousSequenceSpec` at CPU register width `w` and persistent
`.state` cell width `stateWidth`. -/
structure ObliviousSequenceImpl {resizeMode : ResizeMode} {B : Basis} {r : ℕ}
    (P : DSCode resizeMode B r) (S : DataStructure.ObliviousSequenceSpec.{u, v})
    (w stateWidth : ℕ) : Type (max u v (z + 1)) where
  /-- Internal latent state type (such as a random seed or coupled relational trace). -/
  Latent : Type z
  /-- Resting post-prefix `.state` frontier upper bound `st.frontier ≤ spaceBound prefOps`. -/
  spaceBound : List S.Op → ℕ
  /-- Peak intermediate `.state` frontier upper bound while executing `o` after `prefOps`. -/
  peakSpaceBound : List S.Op → S.Op → ℕ
  /-- Initial zero-filled `.state` frontier passed to `P.initCode`. -/
  initFrontier : ℕ := 0
  /-- Peak intermediate `.state` frontier bound visited while executing `P.initCode`. -/
  initPeak : ℕ := spaceBound []
  /-- Expected instruction bound for `P.initProg` (excluding the trailing `Instr.halt`). -/
  initTime : ℝ≥0∞
  /-- Upper bound on initial concrete potential (`0` when unamortized). -/
  initPotential : ℕ := 0
  /-- Per-operation expected instruction charge (excluding trailing `Instr.halt`). -/
  charge : S.Op → ℕ
  /-- Distributional invariant on the initialized `(latent, state)` distribution. -/
  initInv : PMF (LatentState Latent WordRAM.AddressSpace) → Prop
  /-- Cell bit-width of the fresh zero-filled `.output` address space (defaults to `w`; set a
  `w`-independent width when using `¬P.ReadsWidth` if code may emit `Op.addressSpaceWidth`). -/
  outWidth : ℕ := w
  /-- Read-only `.input` address space supplied to `P.initCode`. -/
  initInput : WordRAM.AddressSpace
  /-- Frontier of the fresh zero-filled `.output` address space supplied to `P.initCode`. -/
  initOutLen : ℕ := 0
  /-- Read-only `.input` address space encoding operation `o`. -/
  encodeOp : S.Op → WordRAM.AddressSpace
  /-- Frontier of the fresh zero-filled `.output` address space allocated for operation `o`. -/
  outLen : S.Op → ℕ
  /-- Decoder extracting the typed result of operation `o` from the halting `.output` bank. -/
  decodeOp : (o : S.Op) → WordRAM.AddressSpace → Option (S.Result o)
  /-- The initialization `.input` address space is bounded. -/
  initInput_bounded : initInput.Bounded
  /-- Initial distributions meeting `initInv` keep `.state` bounded with width `stateWidth`. -/
  bounded : ∀ {ν}, initInv ν → ∀ t ∈ ν.support, t.data.Bounded ∧ t.data.width = stateWidth
  /-- Initial distributions meeting `initInv` satisfy `t.data.frontier ≤ spaceBound []`. -/
  frontier_le : ∀ {ν}, initInv ν → ∀ t ∈ ν.support, t.data.frontier ≤ spaceBound []
  /-- Distributional execution of `P.initCode` from zeroed registers when `Fits w initPeak`. -/
  init_exec : Fits w initPeak →
    ∃ ν₀ : PMF (LatentState Latent (AddressSpaceStore ThreeAddressSpacePort)),
      CodeExecStore w P.initCode
        (callStore (zeroAddressSpace stateWidth initFrontier) initInput outWidth initOutLen)
        (threeAddressSpacePeak initPeak initInput.frontier initOutLen)
        initTime (ν₀.map LatentState.data) ∧
      initInv (ν₀.map latentStatePort)
  /-- Multi-operation execution across any admissible oblivious sequence `ops` whose trajectory
  peaks fit in `w`-bit CPU registers. -/
  steps_exec : ∀ (ops : List S.Op)
    (ν₀ : PMF (LatentState Latent (AddressSpaceStore ThreeAddressSpacePort))),
    S.ValidOpSeq ops → ObliviousPeakFits w peakSpaceBound [] ops →
    initInv (ν₀.map latentStatePort) →
    ∃ (ν_final : PMF (SeqOutcome Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)))
      (T_ops : ℝ≥0∞),
      ExecSteps P S Latent w stateWidth outWidth spaceBound peakSpaceBound encodeOp outLen decodeOp
        [] ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ (initPotential : ℝ≥0∞) + ((ops.map charge).sum : ℝ≥0∞)

namespace ObliviousSequenceImpl

variable {resizeMode : ResizeMode} {B B' : Basis} {r w stateWidth : ℕ}
  {P : DSCode resizeMode B r} {S : DataStructure.ObliviousSequenceSpec.{u, v}}

/-- Initial three-address-space store passed to `P.initCode`. -/
@[expose] def initStore (C : ObliviousSequenceImpl.{u, v, z} P S w stateWidth) :
    AddressSpaceStore ThreeAddressSpacePort :=
  callStore (zeroAddressSpace stateWidth C.initFrontier) C.initInput C.outWidth C.initOutLen

/-- Per-port peak-frontier bound enforced during `P.initCode`. -/
@[expose] def initPeakBound (C : ObliviousSequenceImpl.{u, v, z} P S w stateWidth) :
    ThreeAddressSpacePort → ℕ :=
  threeAddressSpacePeak C.initPeak C.initInput.frontier C.initOutLen

/-- Sum of per-operation charges across `ops`. -/
@[expose] def totalCharge (C : ObliviousSequenceImpl.{u, v, z} P S w stateWidth)
    (ops : List S.Op) : ℕ :=
  (ops.map C.charge).sum

/-- Transport an `ObliviousSequenceImpl` certificate along a basis simulation `φ`. -/
@[expose] def mapSimulates (φ : B.Simulates B')
    (C : ObliviousSequenceImpl.{u, v, z} P S w stateWidth) :
    ObliviousSequenceImpl.{u, v, z} (P.mapSimulates φ) S w stateWidth where
  Latent := C.Latent
  spaceBound := C.spaceBound
  peakSpaceBound := C.peakSpaceBound
  initFrontier := C.initFrontier
  initPeak := C.initPeak
  initTime := C.initTime
  initPotential := C.initPotential
  charge := C.charge
  initInv := C.initInv
  outWidth := C.outWidth
  initInput := C.initInput
  initOutLen := C.initOutLen
  encodeOp := C.encodeOp
  outLen := C.outLen
  decodeOp := C.decodeOp
  initInput_bounded := C.initInput_bounded
  bounded := C.bounded
  frontier_le := C.frontier_le
  init_exec hfit :=
    let ⟨ν₀, he, hinv⟩ := C.init_exec hfit
    ⟨ν₀, he.mapSimulates φ, hinv⟩
  steps_exec ops ν₀ hv hfit hinv :=
    let ⟨ν_final, T_ops, hex, hcontract, hcost⟩ := C.steps_exec ops ν₀ hv hfit hinv
    ⟨ν_final, T_ops, hex.mono_step (CodeExecStore.mapSimulates φ), hcontract, hcost⟩

/-- Transport an exact-basis `ObliviousSequenceImpl` certificate to `Basis.standard`. -/
abbrev toStandard {P : DSCode resizeMode .exact r}
    (C : ObliviousSequenceImpl.{u, v, z} P S w stateWidth) :
    ObliviousSequenceImpl.{u, v, z} P.toStandard S w stateWidth :=
  C.mapSimulates .exactStandard

/-- End-to-end resting-frontier, `S.Contract`, and post-initialization expected-time soundness
theorem over `CodeExecStore` (bounded separately from `C.initTime` so the
operation bound stays non-vacuous when `C.initTime = ⊤`). -/
theorem seq_expected (C : ObliviousSequenceImpl.{u, v, z} P S w stateWidth)
    (ops : List S.Op) (hfit₀ : Fits w C.initPeak)
    (hv : S.ValidOpSeq ops) (hfit_ops : ObliviousPeakFits w C.peakSpaceBound [] ops) :
    ∃ (ν₀ : PMF (LatentState C.Latent (AddressSpaceStore ThreeAddressSpacePort)))
      (ν_final : PMF (SeqOutcome C.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)))
      (T_ops : ℝ≥0∞),
      CodeExecStore w P.initCode C.initStore C.initPeakBound C.initTime (ν₀.map LatentState.data) ∧
      ExecSteps P S C.Latent w stateWidth C.outWidth C.spaceBound C.peakSpaceBound C.encodeOp
        C.outLen C.decodeOp [] ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      (∀ t ∈ ν_final.support,
        (t.data .state).Bounded ∧
        (t.data .state).width = stateWidth ∧
        (t.data .state).frontier ≤ C.spaceBound ops) ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ (C.initPotential : ℝ≥0∞) + (C.totalCharge ops : ℝ≥0∞) := by
  obtain ⟨ν₀, he_init, hinv⟩ := C.init_exec hfit₀
  obtain ⟨ν_final, T_ops, hex, hcontract, hcost⟩ := C.steps_exec ops ν₀ hv hfit_ops hinv
  have hmem (u : LatentState C.Latent (AddressSpaceStore ThreeAddressSpacePort))
      (hu : u ∈ ν₀.support) : latentStatePort u ∈ (ν₀.map latentStatePort).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨u, hu, rfl⟩
  exact ⟨ν₀, ν_final, T_ops, he_init, hex, fun t ht =>
    let ⟨hb, hw⟩ := hex.bounded
      (SeedCoupled.forall_support_map_ofLatentState fun u hu => C.bounded hinv _ (hmem u hu)) t ht
    ⟨hb, hw, hex.frontier_le
      (SeedCoupled.forall_support_map_ofLatentState fun u hu => C.frontier_le hinv _ (hmem u hu))
      t ht⟩,
    hcontract, hcost⟩

/-- End-to-end compiled flat-program resting-frontier, `S.Contract`, and post-initialization
expected-time soundness theorem over `ExecProgramDist` (bounded separately from
`C.initTime + 1`). -/
theorem seq_toExecProgramDist (C : ObliviousSequenceImpl.{u, v, z} P S w stateWidth)
    (ops : List S.Op) (hfit₀ : Fits w C.initPeak)
    (hv : S.ValidOpSeq ops) (hfit_ops : ObliviousPeakFits w C.peakSpaceBound [] ops) :
    ∃ (ν₀ : PMF (LatentState C.Latent (AddressSpaceStore ThreeAddressSpacePort)))
      (ν_final : PMF (SeqOutcome C.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)))
      (T_prog : ℝ≥0∞),
      ExecProgramDist w P.initProg ⟨0, .init C.initStore⟩ C.initPeakBound (C.initTime + 1)
        (ν₀.map LatentState.data) ∧
      ExecProgramSteps S C.Latent w stateWidth C.outWidth C.spaceBound C.peakSpaceBound C.encodeOp
        C.outLen C.decodeOp P.opProg [] ops (ν₀.map SeqOutcome.ofLatentState) ν_final T_prog ∧
      (∀ t ∈ ν_final.support,
        (t.data .state).Bounded ∧
        (t.data .state).width = stateWidth ∧
        (t.data .state).frontier ≤ C.spaceBound ops) ∧
      S.Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_prog ≤
        (C.initPotential : ℝ≥0∞) + (C.totalCharge ops : ℝ≥0∞) + (ops.length : ℝ≥0∞) := by
  obtain ⟨ν₀, ν_final, T_ops, he_init, hex, hfin, hcontract, hcost⟩ :=
    C.seq_expected ops hfit₀ hv hfit_ops
  exact ⟨ν₀, ν_final, T_ops + (ops.length : ℝ≥0∞), he_init,
    hex.toExecProgramSteps, hfin, hcontract, add_le_add hcost le_rfl⟩

end ObliviousSequenceImpl

/-! ## Canonical embedding of `Randomized.StateTransitionImpl` -/

namespace StateTransitionImpl

variable {resizeMode : ResizeMode} {B : Basis} {r w stateWidth : ℕ}
  {P : DSCode resizeMode B r} {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}

private theorem peakFitsOpSeq_of_obliviousPeakFits (C : StateTransitionImpl P D w stateWidth s₀)
    (seqPeakSpaceBound : List D.Op → D.Op → ℕ)
    (hpeak : ∀ (tr : D.Transcript) (s : D.State) (o : D.Op),
      D.ValidTranscript s₀ tr s → D.valid s o → C.peakSpaceBound s o ≤ seqPeakSpaceBound tr.ops o)
    {remOps : List D.Op} :
    ∀ (tr : D.Transcript) (s : D.State),
      D.ValidTranscript s₀ tr s → D.ValidOpSeq s remOps →
      ObliviousPeakFits w seqPeakSpaceBound tr.ops remOps →
      PeakFitsOpSeq w C.peakSpaceBound s remOps := by
  induction remOps with
  | nil => exact fun _ _ _ _ _ => trivial
  | cons o os ih =>
    intro tr s htr hvo hf
    exact ⟨Nat.lt_of_le_of_lt (hpeak tr s o htr hvo.1) hf.1, fun s' a hstep =>
      ih (tr ++ [⟨o, a, s'⟩]) s'
        (htr.append (.cons ⟨o, a, s'⟩ hvo.1 hstep (.nil s')))
        (hvo.2 s' a hstep)
        (by
          rw [StateTransitionSpec.Transcript.ops_append]
          exact hf.2)⟩

private theorem toObliviousSequenceImpl_init_exec (C : StateTransitionImpl P D w stateWidth s₀)
    (hfit : Fits w C.initPeak) :
    ∃ ν₀ : PMF (LatentState (TraceLatent D C.Seed) (AddressSpaceStore ThreeAddressSpacePort)),
      CodeExecStore w P.initCode
        (callStore (zeroAddressSpace stateWidth C.initFrontier) C.initInput C.outWidth C.initOutLen)
        (threeAddressSpacePeak C.initPeak C.initInput.frontier C.initOutLen)
        C.initTime (ν₀.map LatentState.data) ∧
      TraceInitInv s₀ (.stateConditional C.seedLaw C.seedSlack) C.rep C.potential C.initPotential
        (ν₀.map latentStatePort) := by
  obtain ⟨ν₀, he, hseed, hsupp⟩ := C.init_exec hfit
  refine ⟨ν₀.map fun p => ⟨⟨p.1, s₀, []⟩, p.2⟩, ?_, ?_⟩
  · rw [PMF.map_comp]
    exact he
  · have hinv' := SeedCoupled.traceInitInv_map_init (s₀ := s₀)
      (sc := .stateConditional C.seedLaw C.seedSlack)
      (ν₀ := ν₀.map fun p => (p.1, p.2 .state))
      (fun θ => by
        rw [PMF.map_comp]
        exact hseed θ)
      (fun _ hp => by
        supp_cases hp with ⟨p, hp', rfl⟩
        exact hsupp p hp')
    rw [PMF.map_comp] at hinv' ⊢
    exact hinv'

private theorem toObliviousSequenceImpl_steps_exec (C : StateTransitionImpl P D w stateWidth s₀)
    (seqSpaceBound : List D.Op → ℕ) (seqPeakSpaceBound : List D.Op → D.Op → ℕ)
    (opCharge : D.Op → ℕ)
    (hspace : ∀ (tr : D.Transcript) (s : D.State),
      D.ValidTranscript s₀ tr s → C.spaceBound s ≤ seqSpaceBound tr.ops)
    (hpeak : ∀ (tr : D.Transcript) (s : D.State) (o : D.Op),
      D.ValidTranscript s₀ tr s → D.valid s o → C.peakSpaceBound s o ≤ seqPeakSpaceBound tr.ops o)
    (hcharge : ∀ s o, D.valid s o → C.charge s o ≤ opCharge o)
    (ops : List D.Op)
    (ν₀ : PMF (LatentState (TraceLatent D C.Seed) (AddressSpaceStore ThreeAddressSpacePort)))
    (hv : (D.toObliviousSequenceSpec s₀).ValidOpSeq ops)
    (hfit_ops : ObliviousPeakFits w seqPeakSpaceBound [] ops)
    (hinv : TraceInitInv s₀ (.stateConditional C.seedLaw C.seedSlack)
      C.rep C.potential C.initPotential (ν₀.map latentStatePort)) :
    ∃ (ν_final : PMF (SeqOutcome (TraceLatent D C.Seed) D.Result
        (AddressSpaceStore ThreeAddressSpacePort))) (T_ops : ℝ≥0∞),
      Randomized.ExecSteps P (D.toObliviousSequenceSpec s₀) (TraceLatent D C.Seed) w stateWidth
        C.outWidth seqSpaceBound seqPeakSpaceBound C.encodeOp C.outLen C.decodeOp [] ops
        (ν₀.map SeqOutcome.ofLatentState) ν_final T_ops ∧
      (D.toObliviousSequenceSpec s₀).Contract ops (ν_final.map SeqOutcome.transcript) ∧
      T_ops ≤ (C.initPotential : ℝ≥0∞) + ((ops.map opCharge).sum : ℝ≥0∞) := by
  have hfit₀ :=
    C.peakFitsOpSeq_of_obliviousPeakFits seqPeakSpaceBound hpeak [] s₀ (.nil s₀) hv hfit_ops
  have hinv_store : TraceInitInv s₀ (.stateConditional C.seedLaw C.seedSlack)
      (fun θ s store => C.rep θ s (store .state))
      (fun θ store => C.potential θ (store .state)) C.initPotential ν₀ :=
    ⟨fun θ => by
        have h1 := hinv.1 θ
        rw [PMF.map_comp] at h1
        exact h1,
      fun t ht => hinv.2 (latentStatePort t) ((PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩)⟩
  exact SeedCoupled.toOblivious_steps_exec (singleState := C.singleState)
    opCharge hcharge (fun ⟨_, hrep'⟩ => hrep')
    (Randomized.ExecSteps P (D.toObliviousSequenceSpec s₀) (TraceLatent D C.Seed) w stateWidth
      C.outWidth seqSpaceBound seqPeakSpaceBound C.encodeOp C.outLen C.decodeOp)
    (fun pref o store μ T =>
      (store .state).Bounded ∧ (store .state).width = stateWidth ∧ (C.encodeOp o).Bounded ∧
      CodeExecStore w P.opCode (C.opStore o (store .state))
        (threeAddressSpacePeak (seqPeakSpaceBound pref o) (C.encodeOp o).frontier (C.outLen o))
        T μ)
    (fun pref o _ store' a =>
      (store' .state).Bounded ∧ (store' .state).width = stateWidth ∧
      (store' .state).frontier ≤ seqSpaceBound (pref ++ [o]) ∧
      C.decodeOp o (store' .output) = some a)
    (fun pref ν => .nil pref ν)
    (fun hstep hrest => .cons (fun t ht =>
      let ⟨⟨hb, hw, hi, he⟩, hq⟩ := hstep t ht
      ⟨hb, hw, hi, he, hq⟩) hrest)
    (fun htr hvo hr he =>
      let ⟨hb, hw⟩ := C.bounded hr
      ⟨hb, hw, C.encodeOp_bounded _ hvo,
        ExecProgramDist.mono_peak he (threeAddressSpacePeak_mono (hpeak _ _ _ htr hvo))⟩)
    (fun {tr o _ _ s' _ _} htr' ⟨hdec, hr'⟩ =>
      let ⟨hb, hw⟩ := C.bounded hr'
      have hs : C.spaceBound s' ≤ seqSpaceBound (tr.ops ++ [o]) := by
        have hsp := hspace _ s' htr'
        rw [StateTransitionSpec.Transcript.ops_append] at hsp
        exact hsp
      ⟨hb, hw, (C.frontier_le hr').trans hs, hdec⟩)
    ops ν₀ hv hinv_store
    fun ν_rel hs₀ hseed hrep hsingle =>
      C.steps_expected_amortized ops ν_rel
        (fun t ht => (hs₀ t ht).symm ▸ hv)
        (fun t ht => (hs₀ t ht).symm ▸ hfit₀)
        hseed hrep hsingle

/-- Canonical embedding of a relational `Randomized.StateTransitionImpl` into
`ObliviousSequenceImpl` realizing `D.toObliviousSequenceSpec s₀`, delegating directly to
`SeedCoupled.toOblivious_steps_exec`. -/
@[expose] noncomputable def toObliviousSequenceImpl
    (C : StateTransitionImpl P D w stateWidth s₀)
    (seqSpaceBound : List D.Op → ℕ) (seqPeakSpaceBound : List D.Op → D.Op → ℕ)
    (opCharge : D.Op → ℕ := C.charge s₀)
    (hspace : ∀ (tr : D.Transcript) (s : D.State),
      D.ValidTranscript s₀ tr s → C.spaceBound s ≤ seqSpaceBound tr.ops)
    (hpeak : ∀ (tr : D.Transcript) (s : D.State) (o : D.Op),
      D.ValidTranscript s₀ tr s → D.valid s o → C.peakSpaceBound s o ≤ seqPeakSpaceBound tr.ops o)
    (hcharge : ∀ s o, D.valid s o → C.charge s o ≤ opCharge o) :
    ObliviousSequenceImpl.{v, z, max u v z} P (D.toObliviousSequenceSpec s₀) w stateWidth where
  Latent := TraceLatent D C.Seed
  spaceBound := seqSpaceBound
  peakSpaceBound := seqPeakSpaceBound
  initFrontier := C.initFrontier
  initPeak := C.initPeak
  initTime := C.initTime
  initPotential := C.initPotential
  charge := opCharge
  initInv :=
    TraceInitInv s₀ (.stateConditional C.seedLaw C.seedSlack) C.rep C.potential C.initPotential
  outWidth := C.outWidth
  initInput := C.initInput
  initOutLen := C.initOutLen
  encodeOp := C.encodeOp
  outLen := C.outLen
  decodeOp := C.decodeOp
  initInput_bounded := C.initInput_bounded
  bounded hinv _ ht :=
    let ⟨_, _, hrep, _⟩ := hinv.2 _ ht
    C.bounded hrep
  frontier_le hinv _ ht :=
    let ⟨_, _, hrep, _⟩ := hinv.2 _ ht
    (C.frontier_le hrep).trans (hspace [] s₀ (.nil s₀))
  init_exec hfit := by exact C.toObliviousSequenceImpl_init_exec hfit
  steps_exec ops ν₀ hv hfit_ops hinv := by
    exact C.toObliviousSequenceImpl_steps_exec seqSpaceBound seqPeakSpaceBound opCharge
      hspace hpeak hcharge ops ν₀ hv hfit_ops hinv

end StateTransitionImpl

end Cslib.DataStructure.WordRAM.AddressSpace.Randomized

end
