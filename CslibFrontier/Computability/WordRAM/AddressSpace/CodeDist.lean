/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.ClockedDist
public import CslibFrontier.Probability.PMF.LoopExit
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Compositional distributional execution for address-space word RAMs

This module defines the compositional structured randomized execution judgment
`Cslib.WordRAM.AddressSpace.CodeExecDist` for `Cslib.WordRAM.AddressSpace.Code`, reusing
`Cslib.WordRAM.AddressSpace.CodeExecPeak` for deterministic fragments and
`Cslib.Probability.PMF.loopExit` directly for geometric `while` loops without duplicating
absorbing Markov-chain exit distributions.

All definitions and theorems remain fully universe-polymorphic over the address space index type
`ι : Type*`. Assembly soundness preserves the full machine state `Data ι r` (both registers and
address spaces) at subprogram fall-through label `pc + c.size`, and `CodeExecDist.toExecProgramDist`
compiles a top-level judgment via `Code.program` (adding `1` step for the trailing argument-free
`Instr.halt`) to `Cslib.WordRAM.AddressSpace.ExecProgramDist` on `μ.map Data.addressSpaces`.

This module is original infrastructure and stays independent of `CslibFrontier.DataStructure`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.CodeExecDist`: inductive compositional judgment tracking a pointwise
  per-address-space peak-frontier bound, expected step bound in `ℝ≥0∞`, and fall-through
  distribution `PMF (Data ι r)`.

## Main results

* `Cslib.WordRAM.AddressSpace.CodeExecDist.mono_peak`,
  `Cslib.WordRAM.AddressSpace.CodeExecDist.congr_dist`,
  `Cslib.WordRAM.AddressSpace.CodeExecDist.frontier_le`,
  `Cslib.WordRAM.AddressSpace.CodeExecDist.post_frontier_le`,
  `Cslib.WordRAM.AddressSpace.CodeExecDist.post_bounded`: congruence, entry/exit
  per-address-space frontier bounds, and boundedness preservation.
* `Cslib.WordRAM.AddressSpace.CodeExecDist.loop_exit`,
  `Cslib.WordRAM.AddressSpace.CodeExecDist.loopUntil_exit`,
  `Cslib.WordRAM.AddressSpace.CodeExecDist.branch`,
  `Cslib.WordRAM.AddressSpace.CodeExecDist.seq_const`,
  `Cslib.WordRAM.AddressSpace.CodeExecDist.seq_pure`,
  `Cslib.WordRAM.AddressSpace.CodeExecDist.loop_bounded`,
  `Cslib.WordRAM.AddressSpace.CodeExecDist.lift_bind`,
  `Cslib.WordRAM.AddressSpace.CodeExecDist.loop_geometric_map`: derived structured combinators and
  injective-embedding lifting for bind and geometric loops.
* `Cslib.WordRAM.AddressSpace.CodeExecDist.mapSimulates`: zero-overhead transport along any
  defined-evaluation basis simulation `Basis.Simulates`.
* `Cslib.WordRAM.AddressSpace.CodeExecDist.expectedStepsWithin_assemble`,
  `Cslib.WordRAM.AddressSpace.CodeExecDist.expectedTime_assemble`,
  `Cslib.WordRAM.AddressSpace.CodeExecDist.safeWithin_assemble`,
  `Cslib.WordRAM.AddressSpace.CodeExecDist.le_haltedReach_assemble`: subprogram assembly soundness
  for `Cslib.Program.Contains p pc (c.assemble pc)`.
* `Cslib.WordRAM.AddressSpace.CodeExecDist.toExecProgramDist`,
  `Cslib.WordRAM.AddressSpace.CodeExecDist.toSolvesRandAt`: compilation soundness to flat
  `ExecProgramDist` and `Program.SolvesRandAt`.
-/

public section

open scoped ENNReal
open Cslib (ProbComp)
open Cslib.Probability.PMF (LoopStateInv loopExit loopIter)

namespace Cslib.WordRAM.AddressSpace

variable {ι : Type*} {σ : AddressSpaceSig ι} {B B' : Basis} {r : ℕ}

/-- Compositional distributional execution for structured address-space code `c` starting from
`x : Data ι r` at CPU register width `w`, keeping per-address-space frontiers pointwise at most
`peakBound`, using at most `T : ℝ≥0∞` expected flat instructions matching `Code.assemble`, and
realizing fall-through distribution `μ : PMF (Data ι r)` at `pc + c.size`. -/
inductive CodeExecDist [DecidableEq ι] (w : ℕ) :
    Code σ B r → Data ι r → (ι → ℕ) → ℝ≥0∞ → PMF (Data ι r) → Prop where
  /-- Lift a `CodeExecPeak` derivation with a fixed exit state `y` and peak within `peakBound`. -/
  | of_codeExecPeak {c : Code σ B r} {x y : Data ι r} {peakBound : ι → ℕ} {n : ℕ} :
      CodeExecPeak w c x (fun z peak => z = y ∧ ∀ t, peak t ≤ peakBound t) n →
      CodeExecDist w c x peakBound n (PMF.pure y)
  /-- Sample uniformly from `[0, x.regs src]` into register `dst` in `1` step when `x.regs src`
  fits the CPU width `w`. -/
  | rand {dst src : Fin r} {x : Data ι r} {peakBound : ι → ℕ} :
      (∀ t, (x.addressSpaces t).frontier ≤ peakBound t) →
      Fits w (x.regs src) →
      CodeExecDist w (.rand dst src) x peakBound 1
        ((ProbComp.unifFin (x.regs src)).eval.map fun k => x.set dst k.val)
  /-- Relax the expected running-time upper bound. -/
  | mono {c : Code σ B r} {x : Data ι r} {peakBound : ι → ℕ} {T₁ T₂ : ℝ≥0∞}
      {μ : PMF (Data ι r)} :
      CodeExecDist w c x peakBound T₁ μ →
      T₁ ≤ T₂ →
      CodeExecDist w c x peakBound T₂ μ
  /-- Compose two structured computations sequentially, averaging continuation time over `μ₁`. -/
  | seq {c₁ c₂ : Code σ B r} {x : Data ι r} {peakBound : ι → ℕ}
      {T₁ : ℝ≥0∞} {T₂ : Data ι r → ℝ≥0∞}
      {μ₁ : PMF (Data ι r)} {μ₂ : Data ι r → PMF (Data ι r)} :
      CodeExecDist w c₁ x peakBound T₁ μ₁ →
      (∀ y ∈ μ₁.support, CodeExecDist w c₂ y peakBound (T₂ y) (μ₂ y)) →
      CodeExecDist w (.seq c₁ c₂) x peakBound (T₁ + ∑' y, μ₁ y * T₂ y) (μ₁.bind μ₂)
  /-- Take the true branch of `Code.branch`, charging `1` step for the conditional jump. -/
  | branch_pos {cond : Cond r} {pos neg : Code σ B r} {x : Data ι r} {peakBound : ι → ℕ}
      {T : ℝ≥0∞} {μ : PMF (Data ι r)} :
      cond.Holds ⟨x.regs, fun _ => 0⟩ →
      CodeExecDist w pos x peakBound T μ →
      CodeExecDist w (.branch cond pos neg) x peakBound (T + 1) μ
  /-- Take the false branch of `Code.branch`, charging `2` steps for branch and skip jump. -/
  | branch_neg {cond : Cond r} {pos neg : Code σ B r} {x : Data ι r} {peakBound : ι → ℕ}
      {T : ℝ≥0∞} {μ : PMF (Data ι r)} :
      ¬cond.Holds ⟨x.regs, fun _ => 0⟩ →
      CodeExecDist w neg x peakBound T μ →
      CodeExecDist w (.branch cond pos neg) x peakBound (T + 2) μ
  /-- Unroll one active iteration of `Code.loop`, charging `2` control-flow steps plus body and
  expected residual time. -/
  | loop_iter {cond : Cond r} {body : Code σ B r} {x : Data ι r} {peakBound : ι → ℕ}
      {T₁ : ℝ≥0∞} {T₂ : Data ι r → ℝ≥0∞}
      {μ₁ : PMF (Data ι r)} {μ₂ : Data ι r → PMF (Data ι r)} :
      cond.Holds ⟨x.regs, fun _ => 0⟩ →
      CodeExecDist w body x peakBound T₁ μ₁ →
      (∀ y ∈ μ₁.support, CodeExecDist w (.loop cond body) y peakBound (T₂ y) (μ₂ y)) →
      CodeExecDist w (.loop cond body) x peakBound
        (T₁ + 2 + ∑' y, μ₁ y * T₂ y) (μ₁.bind μ₂)
  /-- Unroll one active iteration of `Code.loopUntil`, charging `2` control-flow steps plus body and
  expected residual time. -/
  | loopUntil_iter {cond : Cond r} {body : Code σ B r} {x : Data ι r} {peakBound : ι → ℕ}
      {T₁ : ℝ≥0∞} {T₂ : Data ι r → ℝ≥0∞}
      {μ₁ : PMF (Data ι r)} {μ₂ : Data ι r → PMF (Data ι r)} :
      ¬cond.Holds ⟨x.regs, fun _ => 0⟩ →
      CodeExecDist w body x peakBound T₁ μ₁ →
      (∀ y ∈ μ₁.support, CodeExecDist w (.loopUntil cond body) y peakBound (T₂ y) (μ₂ y)) →
      CodeExecDist w (.loopUntil cond body) x peakBound
        (T₁ + 2 + ∑' y, μ₁ y * T₂ y) (μ₁.bind μ₂)
  /-- Geometric exit rule for `Code.loop`, whose limiting exit distribution is `loopExit`. -/
  | loop_geometric {cond : Cond r} {body : Code σ B r} {peakBound : ι → ℕ}
      (I Q : Data ι r → Prop) {μ_body : Data ι r → PMF (Data ι r)}
      {T_body : Data ι r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞} {x : Data ι r} :
      0 < p_exit →
      (∀ z, I z → cond.Holds ⟨z.regs, fun _ => 0⟩ →
        CodeExecDist w body z peakBound (T_body z) (μ_body z)) →
      (∀ z, I z → cond.Holds ⟨z.regs, fun _ => 0⟩ → T_body z ≤ B_body) →
      (∀ z, I z → cond.Holds ⟨z.regs, fun _ => 0⟩ →
        ∀ y ∈ (μ_body z).support,
          LoopStateInv (fun u : Data ι r => cond.Holds ⟨u.regs, fun _ => 0⟩) I Q y) →
      (∀ z, I z → cond.Holds ⟨z.regs, fun _ => 0⟩ →
        p_exit ≤ (μ_body z).toOuterMeasure {y : Data ι r | ¬cond.Holds ⟨y.regs, fun _ => 0⟩}) →
      (¬cond.Holds ⟨x.regs, fun _ => 0⟩ → ∀ t, (x.addressSpaces t).frontier ≤ peakBound t) →
      LoopStateInv (fun u : Data ι r => cond.Holds ⟨u.regs, fun _ => 0⟩) I Q x →
      CodeExecDist w (.loop cond body) x peakBound ((B_body + 2) / p_exit + 2)
        (loopExit (fun u : Data ι r => cond.Holds ⟨u.regs, fun _ => 0⟩) μ_body x)

namespace CodeExecDist

variable [DecidableEq ι] {w : ℕ} {c c₁ c₂ pos neg body : Code σ B r} {cond : Cond r}
  {x y : Data ι r} {peakBound : ι → ℕ} {T T' T₁ T₂ : ℝ≥0∞} {μ μ₁ μ' : PMF (Data ι r)}

/-! ## Derived combinators and transport -/

/-- Relax the pointwise per-address-space peak-frontier upper bound. -/
theorem mono_peak {peak₁ peak₂ : ι → ℕ} (h : CodeExecDist w c x peak₁ T μ)
    (hp : ∀ t, peak₁ t ≤ peak₂ t) : CodeExecDist w c x peak₂ T μ := by
  induction h with
  | of_codeExecPeak hd =>
    exact .of_codeExecPeak
      (hd.mono (fun _ _ ⟨hz, hpk⟩ => ⟨hz, fun t => (hpk t).trans (hp t)⟩) le_rfl)
  | rand hfr hfit => exact .rand (fun t => (hfr t).trans (hp t)) hfit
  | mono _ hT ih => exact (ih hp).mono hT
  | seq _ _ ih₁ ih₂ => exact (ih₁ hp).seq fun z hz => ih₂ z hz hp
  | branch_pos hc _ ih => exact .branch_pos hc (ih hp)
  | branch_neg hc _ ih => exact .branch_neg hc (ih hp)
  | loop_iter hc _ _ ihb ihr => exact .loop_iter hc (ihb hp) fun z hz => ihr z hz hp
  | loopUntil_iter hc _ _ ihb ihr => exact .loopUntil_iter hc (ihb hp) fun z hz => ihr z hz hp
  | loop_geometric I Q hp_pos _ hB hinv hp_exit hfr hx ih_body =>
    exact .loop_geometric I Q hp_pos (fun z hI hc => ih_body z hI hc hp) hB hinv hp_exit
      (fun hc t => (hfr hc t).trans (hp t)) hx

/-- Rewrite the post-distribution and relax the expected-time upper bound. -/
theorem congr_dist (h : CodeExecDist w c x peakBound T μ) (hμ : μ = μ') (hT : T ≤ T') :
    CodeExecDist w c x peakBound T' μ' :=
  hμ ▸ h.mono hT

/-- Every address space frontier of the initial state `x` is at most `peakBound`. -/
theorem frontier_le (h : CodeExecDist w c x peakBound T μ) :
    ∀ t, (x.addressSpaces t).frontier ≤ peakBound t := by
  induction h with
  | @of_codeExecPeak c₀ _ _ _ _ hd =>
    obtain ⟨_, _, _, _, ⟨_, hpk⟩, _, hsteps⟩ :=
      hd.runRand_pure (p := c₀.assemble 0) ⟨[], [], by simp, rfl⟩
    obtain ⟨_, hs, hx⟩ := hsteps 0 (Nat.zero_le _)
    cases (PFunctor.FreeM.pure_inj _ _).mp hs
    exact fun t => (hx t).trans (hpk t)
  | rand hfr _ => exact hfr
  | mono _ _ ih | seq _ _ ih _ | branch_pos _ _ ih | branch_neg _ _ ih
  | loop_iter _ _ _ ih _ | loopUntil_iter _ _ _ ih _ => exact ih
  | loop_geometric _ _ _ _ _ _ _ hfr hx ih_body =>
    exact hx.elim (fun ⟨hc, hI⟩ => ih_body _ hI hc) (fun ⟨hc, _⟩ => hfr hc)

/-- Every state in the support of `μ` has frontiers pointwise at most `peakBound`. -/
theorem post_frontier_le (h : CodeExecDist w c x peakBound T μ) :
    ∀ z ∈ μ.support, ∀ t, (z.addressSpaces t).frontier ≤ peakBound t := by
  induction h with
  | of_codeExecPeak hd =>
    obtain ⟨_, _, ⟨rfl, hpk⟩, hle⟩ := hd.frontier_le.exists_post
    intro z hz t
    exact (PMF.mem_support_pure_iff _ _).mp hz ▸ (hle t).trans (hpk t)
  | rand hfr _ =>
    intro z hz t
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact hfr t
  | mono _ _ ih | branch_pos _ _ ih | branch_neg _ _ ih => exact ih
  | seq _ _ _ ih₂ | loop_iter _ _ _ _ ih₂ | loopUntil_iter _ _ _ _ ih₂ =>
    intro z hz
    obtain ⟨u, hu, hzu⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    exact ih₂ u hu z hzu
  | loop_geometric _ _ hp_pos hbody _ hinv hp_exit hfr hx ih_body =>
    intro z hz
    obtain ⟨_, K, hK⟩ := Cslib.Probability.PMF.mem_support_loopExit hp_pos hinv hp_exit hx hz
    exact Cslib.Probability.PMF.loopIter_support_of_preserves hinv
      (fun u hIu hcu _ => ih_body u hIu hcu) K hx
      (hx.elim (fun ⟨hc, hI⟩ => (hbody _ hI hc).frontier_le) (fun ⟨hc, _⟩ => hfr hc)) z hK

/-- Every state in the support of `μ` inherits `Data.Bounded w` from a bounded entry state `x`. -/
theorem post_bounded (hx : x.Bounded w) (h : CodeExecDist w c x peakBound T μ) :
    ∀ z ∈ μ.support, z.Bounded w := by
  induction h with
  | of_codeExecPeak hd =>
    obtain ⟨_, _, ⟨rfl, _⟩, hb⟩ := (hd.post_bounded hx).exists_post
    intro z hz
    exact (PMF.mem_support_pure_iff _ _).mp hz ▸ hb
  | rand _ hfit =>
    intro z hz
    obtain ⟨k, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact hx.set (hfit.of_le (Nat.le_of_lt_succ k.isLt))
  | mono _ _ ih | branch_pos _ _ ih | branch_neg _ _ ih => exact ih hx
  | seq _ _ ih₁ ih₂ | loop_iter _ _ _ ih₁ ih₂ | loopUntil_iter _ _ _ ih₁ ih₂ =>
    intro z hz
    obtain ⟨u, hu, hzu⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    exact ih₂ u hu (ih₁ hx u hu) z hzu
  | loop_geometric _ _ hp_pos _ _ hinv hp_exit _ hx_inv ih_body =>
    intro z hz
    obtain ⟨_, K, hK⟩ := Cslib.Probability.PMF.mem_support_loopExit hp_pos hinv hp_exit hx_inv hz
    exact Cslib.Probability.PMF.loopIter_support_of_preserves hinv ih_body K hx_inv hx z hK

/-- Exit a `Code.loop` immediately when its guard is false (`2` steps). -/
theorem loop_exit (hfr : ∀ t, (x.addressSpaces t).frontier ≤ peakBound t)
    (hc : ¬cond.Holds ⟨x.regs, fun _ => 0⟩) :
    CodeExecDist w (.loop cond body) x peakBound 2 (PMF.pure x) :=
  .of_codeExecPeak (.loop_exit hc ⟨rfl, hfr⟩)

/-- Exit a `Code.loopUntil` immediately when its guard is true (`1` step). -/
theorem loopUntil_exit (hfr : ∀ t, (x.addressSpaces t).frontier ≤ peakBound t)
    (hc : cond.Holds ⟨x.regs, fun _ => 0⟩) :
    CodeExecDist w (.loopUntil cond body) x peakBound 1 (PMF.pure x) := by
  simpa only [Nat.cast_one] using
    of_codeExecPeak (w := w) (CodeExecPeak.loopUntil_exit (body := body) hc ⟨rfl, hfr⟩)

/-- Uniform two-arm branching rule charging at most `T + 2` expected steps. -/
theorem branch (hpos : cond.Holds ⟨x.regs, fun _ => 0⟩ → CodeExecDist w pos x peakBound T μ)
    (hneg : ¬cond.Holds ⟨x.regs, fun _ => 0⟩ → CodeExecDist w neg x peakBound T μ) :
    CodeExecDist w (.branch cond pos neg) x peakBound (T + 2) μ := by
  by_cases hc : cond.Holds ⟨x.regs, fun _ => 0⟩
  · exact (branch_pos hc (hpos hc)).mono (add_le_add le_rfl one_le_two)
  · exact branch_neg hc (hneg hc)

/-- Sequential composition when continuation time is uniformly bounded on `μ₁.support`. -/
theorem seq_const {μ₂ : Data ι r → PMF (Data ι r)} {T₂ : Data ι r → ℝ≥0∞} {B₂ : ℝ≥0∞}
    (h₁ : CodeExecDist w c₁ x peakBound T₁ μ₁)
    (h₂ : ∀ y ∈ μ₁.support, CodeExecDist w c₂ y peakBound (T₂ y) (μ₂ y))
    (hB₂ : ∀ y ∈ μ₁.support, T₂ y ≤ B₂) :
    CodeExecDist w (.seq c₁ c₂) x peakBound (T₁ + B₂) (μ₁.bind μ₂) :=
  (h₁.seq h₂).mono (add_le_add le_rfl (Cslib.Probability.PMF.tsum_mul_le_of_support μ₁ hB₂))

/-- Sequential composition when the first stage produces a point mass `PMF.pure y`. -/
theorem seq_pure (h₁ : CodeExecDist w c₁ x peakBound T₁ (PMF.pure y))
    (h₂ : CodeExecDist w c₂ y peakBound T₂ μ) :
    CodeExecDist w (.seq c₁ c₂) x peakBound (T₁ + T₂) μ :=
  (h₁.seq (μ₂ := fun _ => μ) (T₂ := fun _ => T₂) fun _ hz =>
    (PMF.mem_support_pure_iff _ _).mp hz ▸ h₂).congr_dist
    (PMF.pure_bind y _) (by simp only [Cslib.Probability.PMF.tsum_pure_mul, le_rfl])

/-- Sequence a randomized step whose intermediate distribution projects onto `μ_θ` via `ext` with a
deterministic continuation indexed solely by the extracted value `ext y`. -/
theorem seq_of_extractSeed {α : Type*} {μ_θ : PMF α}
    (ext : Data ι r → α) (zOf : α → Data ι r) (T₂ : α → ℝ≥0∞)
    (hex₁ : CodeExecDist w c₁ x peakBound T₁ μ₁)
    (hmap : μ₁.map ext = μ_θ)
    (hstep : ∀ u ∈ μ₁.support,
      CodeExecDist w c₂ u peakBound (T₂ (ext u)) (PMF.pure (zOf (ext u)))) :
    CodeExecDist w (.seq c₁ c₂) x peakBound
      (T₁ + ∑' θ, μ_θ θ * T₂ θ) (μ_θ.map zOf) := by
  refine (hex₁.seq hstep).congr_dist ?_ (le_of_eq ?_)
  · rw [← hmap, PMF.map_comp]
    rfl
  · rw [← hmap, Cslib.Probability.PMF.tsum_map_mul]

/-- Ranked worst-case `K`-iteration `Code.loop` rule yielding `loopIter`. -/
theorem loop_bounded (I Q : Data ι r → Prop) {μ_body : Data ι r → PMF (Data ι r)}
    {T_body : Data ι r → ℝ≥0∞} {B_body : ℝ≥0∞} (rank : Data ι r → ℕ) (K : ℕ)
    (hbody : ∀ z, I z → cond.Holds ⟨z.regs, fun _ => 0⟩ →
      CodeExecDist w body z peakBound (T_body z) (μ_body z))
    (hB : ∀ z, I z → cond.Holds ⟨z.regs, fun _ => 0⟩ → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds ⟨z.regs, fun _ => 0⟩ → ∀ y ∈ (μ_body z).support,
      LoopStateInv (fun u : Data ι r => cond.Holds ⟨u.regs, fun _ => 0⟩) I Q y ∧
        (cond.Holds ⟨y.regs, fun _ => 0⟩ → rank y < rank z))
    (hfr : ¬cond.Holds ⟨x.regs, fun _ => 0⟩ → ∀ t, (x.addressSpaces t).frontier ≤ peakBound t)
    (hx_inv : LoopStateInv (fun u : Data ι r => cond.Holds ⟨u.regs, fun _ => 0⟩) I Q x)
    (hrank : cond.Holds ⟨x.regs, fun _ => 0⟩ → rank x < K) :
    CodeExecDist w (.loop cond body) x peakBound ((K : ℝ≥0∞) * (B_body + 2) + 2)
      (loopIter (fun u : Data ι r => cond.Holds ⟨u.regs, fun _ => 0⟩) μ_body K x) := by
  induction K generalizing x with
  | zero =>
    rcases hx_inv with ⟨hcx, _⟩ | ⟨hcx, _⟩
    · exact absurd (hrank hcx) (Nat.not_lt_zero _)
    · simpa using loop_exit (hfr hcx) hcx
  | succ K ih =>
    rcases hx_inv with ⟨hcx, hIx⟩ | ⟨hcx, _⟩
    · refine (loop_iter hcx (hbody x hIx hcx) fun z hz =>
        ih (fun _ => (hbody x hIx hcx).post_frontier_le z hz) (hinv x hIx hcx z hz).1 fun hcz =>
          Nat.lt_of_lt_of_le ((hinv x hIx hcx z hz).2 hcz)
            (Nat.lt_succ_iff.mp (hrank hcx))).congr_dist
        (by rw [Cslib.Probability.PMF.loopIter_succ,
          Cslib.Probability.PMF.loopStep_of_holds
            (cond := fun u : Data ι r => cond.Holds ⟨u.regs, fun _ => 0⟩) hcx]) ?_
      rw [ENNReal.tsum_mul_right, (μ_body x).tsum_coe, one_mul, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      exact (add_le_add (add_le_add (hB x hIx hcx) le_rfl) le_rfl).trans_eq (by ac_rfl)
    · exact (loop_exit (hfr hcx) hcx).congr_dist
        (Cslib.Probability.PMF.loopIter_of_not_holds
          (cond := fun u : Data ι r => cond.Holds ⟨u.regs, fun _ => 0⟩) hcx (K + 1)).symm
        le_add_self

/-- Transport `CodeExecDist` along any defined-evaluation basis simulation `φ : B.Simulates B'`. -/
theorem mapSimulates (φ : B.Simulates B') (h : CodeExecDist w c x peakBound T μ) :
    CodeExecDist w (c.mapSimulates φ) x peakBound T μ := by
  induction h with
  | of_codeExecPeak hd => exact .of_codeExecPeak (hd.mapSimulates φ)
  | rand hfr hfit => exact .rand hfr hfit
  | mono _ hT ih => exact ih.mono hT
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_iter hc _ _ ihb ihr => exact .loop_iter hc ihb ihr
  | loopUntil_iter hc _ _ ihb ihr => exact .loopUntil_iter hc ihb ihr
  | loop_geometric I Q hp_pos _ hB hinv hp_exit hfr hx ih_body =>
    exact .loop_geometric I Q hp_pos ih_body hB hinv hp_exit hfr hx

/-- Extend a family of `CodeExecDist` continuations along a state embedding `e` injective on
`ν₁.support`, yielding post-distribution `(ν₁.bind ν₂).map e₂` and matching expected step sum. -/
theorem lift_bind {α β : Type*} {e : α → Data ι r} {ν₁ : PMF α}
    (he : Set.InjOn e ν₁.support) (e₂ : β → Data ι r)
    {ν₂ : α → PMF β} {T₂' : α → ℝ≥0∞}
    (hstep : ∀ u ∈ ν₁.support, CodeExecDist w c (e u) peakBound (T₂' u) ((ν₂ u).map e₂)) :
    ∃ (μ₂ : Data ι r → PMF (Data ι r)) (T₂ : Data ι r → ℝ≥0∞),
      (∀ z ∈ (ν₁.map e).support, CodeExecDist w c z peakBound (T₂ z) (μ₂ z)) ∧
      (ν₁.map e).bind μ₂ = (ν₁.bind ν₂).map e₂ ∧
      (∑' z, (ν₁.map e) z * T₂ z) = ∑' u, ν₁ u * T₂' u := by
  let eS (u : {a : α // a ∈ ν₁.support}) : Data ι r := e u.val
  have heS : Function.Injective eS := fun a b hab => Subtype.ext (he a.property b.property hab)
  refine ⟨Function.extend eS (fun u => (ν₂ u.val).map e₂) PMF.pure,
    Function.extend eS (fun u => T₂' u.val) (fun _ => 0), ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    rw [show e u = eS ⟨u, hu⟩ from rfl, heS.extend_apply, heS.extend_apply]
    exact hstep u hu
  · rw [PMF.bind_map, PMF.map_bind]
    ext z
    simp only [PMF.bind_apply, Function.comp_apply]
    exact Cslib.Probability.PMF.tsum_mul_congr_support _ fun u hu =>
      congrArg (fun p : PMF (Data ι r) => p z) (heS.extend_apply _ _ ⟨u, hu⟩)
  · rw [Cslib.Probability.PMF.tsum_map_mul]
    exact Cslib.Probability.PMF.tsum_mul_congr_support _ fun u hu =>
      heS.extend_apply _ _ ⟨u, hu⟩

/-- Lift a geometric `Code.loop` step in `CodeExecDist` along a guard-preserving embedding
`e : α → Data ι r` injective on `{z | Inv z}`, propagating `Inv` to the loop-exit support. -/
theorem loop_geometric_map {α : Type*} {g₁ : α → Prop}
    (e : α → Data ι r) (Inv I Q : α → Prop) (he : Set.InjOn e {z | Inv z})
    (hc : ∀ z, Inv z → (cond.Holds ⟨(e z).regs, fun _ => 0⟩ ↔ g₁ z))
    {μ_b : α → PMF α} {T_b : α → ℝ≥0∞} {B_body p_exit : ℝ≥0∞} {a : α}
    (hp_pos : 0 < p_exit)
    (hbody : ∀ z, I z → g₁ z → Inv z →
      CodeExecDist w body (e z) peakBound (T_b z) ((μ_b z).map e))
    (hB : ∀ z, I z → g₁ z → Inv z → T_b z ≤ B_body)
    (hinv : ∀ z, I z → g₁ z → Inv z → ∀ u ∈ (μ_b z).support, LoopStateInv g₁ I Q u)
    (hInv : ∀ z, I z → g₁ z → Inv z → ∀ u ∈ (μ_b z).support, Inv u)
    (hp : ∀ z, I z → g₁ z → Inv z → p_exit ≤ (μ_b z).toOuterMeasure {u : α | ¬g₁ u})
    (hfr : ¬g₁ a → ∀ t, ((e a).addressSpaces t).frontier ≤ peakBound t)
    (ha : LoopStateInv g₁ I Q a) (hia : Inv a) :
    CodeExecDist w (.loop cond body) (e a) peakBound ((B_body + 2) / p_exit + 2)
      ((loopExit g₁ μ_b a).map e) ∧
    ∀ u ∈ (loopExit g₁ μ_b a).support, Inv u := by
  let g₂ (u : Data ι r) := cond.Holds ⟨u.regs, fun _ => 0⟩
  let I₁ (z : α) := I z ∧ Inv z
  let Q₁ (z : α) := Q z ∧ Inv z
  have hinv₁ : ∀ z, I₁ z → g₁ z → ∀ u ∈ (μ_b z).support, LoopStateInv g₁ I₁ Q₁ u :=
    fun z ⟨hIz, hiz⟩ hcz u hu =>
      (hinv z hIz hcz hiz u hu).imp (fun h => ⟨h.1, h.2, hInv z hIz hcz hiz u hu⟩)
        (fun h => ⟨h.1, h.2, hInv z hIz hcz hiz u hu⟩)
  let eS (u : {z : α // Inv z}) : Data ι r := e u.val
  have heS : Function.Injective eS := fun u v huv => Subtype.ext (he u.property v.property huv)
  let μ_b' := Function.extend eS (fun u => (μ_b u.val).map e) PMF.pure
  let T_b' := Function.extend eS (fun u => T_b u.val) fun _ => 0
  let I' (z' : Data ι r) := ∃ z, z' = e z ∧ I₁ z
  let Q' (z' : Data ι r) := ∃ z, z' = e z ∧ Q₁ z
  have ha₁ : LoopStateInv g₁ I₁ Q₁ a :=
    ha.imp (fun h => ⟨h.1, h.2, hia⟩) (fun h => ⟨h.1, h.2, hia⟩)
  have hμ' {z} (hiz : Inv z) : μ_b' (e z) = (μ_b z).map e := heS.extend_apply _ _ ⟨z, hiz⟩
  have hT' {z} (hiz : Inv z) : T_b' (e z) = T_b z := heS.extend_apply _ _ ⟨z, hiz⟩
  have lift {u} (hu : LoopStateInv g₁ I₁ Q₁ u) : LoopStateInv g₂ I' Q' (e u) :=
    hu.imp (fun ⟨h1, h2⟩ => ⟨(hc u h2.2).mpr h1, u, rfl, h2⟩)
      (fun ⟨h1, h2⟩ => ⟨mt (hc u h2.2).mp h1, u, rfl, h2⟩)
  have heq : loopExit g₂ μ_b' (e a) = (loopExit g₁ μ_b a).map e :=
    Cslib.Probability.PMF.loopExit_map_inv (g := e) (cond' := g₂) hinv₁
      (fun u hu => hc u (hu.elim (·.2.2) (·.2.2))) (fun u hI₁ _ => hμ' hI₁.2) ha₁
  have hinv' : ∀ z', I' z' → g₂ z' → ∀ u' ∈ (μ_b' z').support, LoopStateInv g₂ I' Q' u' := by
    rintro _ ⟨z, rfl, hI₁⟩ hcz u' hu'
    rw [hμ' hI₁.2] at hu'
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hu'
    exact lift (hinv₁ z hI₁ ((hc z hI₁.2).mp hcz) u hu)
  have hp' : ∀ z', I' z' → g₂ z' → p_exit ≤ (μ_b' z').toOuterMeasure {u' | ¬g₂ u'} := by
    rintro _ ⟨z, rfl, hI₁⟩ hcz
    have hg : g₁ z := (hc z hI₁.2).mp hcz
    rw [hμ' hI₁.2, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine (hp z hI₁.1 hg hI₁.2).trans_eq ?_
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun u => ?_
    classical
    by_cases hu : u ∈ (μ_b z).support
    · simp [Set.indicator, g₂, hc u (hInv z hI₁.1 hg hI₁.2 u hu)]
    · simp [Set.indicator, (PMF.apply_eq_zero_iff (μ_b z) u).mpr hu]
  refine ⟨(loop_geometric (μ_body := μ_b') (T_body := T_b') I' Q' hp_pos ?_ ?_ hinv' hp'
      (fun hcx => hfr (mt (hc a hia).mpr hcx)) (lift ha₁)).congr_dist heq le_rfl,
    fun u hu => (Cslib.Probability.PMF.mem_support_loopExit hp_pos hinv₁
      (fun z hz hcz => hp z hz.1 hcz hz.2) ha₁ hu).1.2.2⟩
  · rintro _ ⟨z, rfl, hI₁⟩ hcz
    rw [hμ' hI₁.2, hT' hI₁.2]
    exact hbody z hI₁.1 ((hc z hI₁.2).mp hcz) hI₁.2
  · rintro _ ⟨z, rfl, hI₁⟩ hcz
    rw [hT' hI₁.2]
    exact hB z hI₁.1 ((hc z hI₁.2).mp hcz) hI₁.2

/-! ## Subprogram assembly and compilation soundness -/

private theorem tsum_expectedStepsWithin_jump {N pc₁ pc₂ : ℕ} {p : Program σ B r}
    (hj : p[pc₁]? = some (.jump pc₂)) (ν : PMF (Data ι r)) :
    (∑' z, ν z * expectedStepsWithin w p N (.next ⟨pc₁, z⟩)) ≤
      1 + ∑' z, ν z * expectedStepsWithin w p N (.next ⟨pc₂, z⟩) := by
  calc ∑' z, ν z * expectedStepsWithin w p N (.next ⟨pc₁, z⟩)
      ≤ ∑' z, ν z * (1 + expectedStepsWithin w p N (.next ⟨pc₂, z⟩)) :=
        tsum_le_tsum fun z =>
          mul_le_mul_right (expectedStepsWithin_le_of_pure (stepRand_jump hj)) _
    _ = 1 + ∑' z, ν z * expectedStepsWithin w p N (.next ⟨pc₂, z⟩) := by
        simp_rw [mul_add, tsum_add, mul_one, ν.tsum_coe]

private theorem expectedStepsWithin_iter_step {p : Program σ B r}
    {pc bodyPc bodySize loopSize N : ℕ} {T₁ : ℝ≥0∞} {T₂ : Data ι r → ℝ≥0∞}
    {μ₂ : Data ι r → PMF (Data ι r)}
    (hstep : stepRand w p (.next ⟨pc, x⟩) = pure (.next ⟨bodyPc, x⟩))
    (hback : p[bodyPc + bodySize]? = some (.jump pc))
    (ihb : expectedStepsWithin w p N (.next ⟨bodyPc, x⟩) ≤
      T₁ + ∑' u, μ₁ u * expectedStepsWithin w p N (.next ⟨bodyPc + bodySize, u⟩))
    (ihr : ∀ u ∈ μ₁.support, expectedStepsWithin w p N (.next ⟨pc, u⟩) ≤
      T₂ u + ∑' z, μ₂ u z * expectedStepsWithin w p N (.next ⟨pc + loopSize, z⟩)) :
    expectedStepsWithin w p N (.next ⟨pc, x⟩) ≤
      T₁ + 2 + (∑' u, μ₁ u * T₂ u) +
        ∑' z, (μ₁.bind μ₂) z * expectedStepsWithin w p N (.next ⟨pc + loopSize, z⟩) := by
  have hrest := Cslib.Probability.PMF.tsum_mul_mono_support μ₁ ihr
  simp_rw [mul_add, tsum_add, ← Cslib.Probability.PMF.tsum_bind_mul] at hrest
  have htail := (tsum_expectedStepsWithin_jump hback μ₁).trans (add_le_add le_rfl hrest)
  refine (expectedStepsWithin_le_of_pure hstep).trans
    ((add_le_add le_rfl (ihb.trans (add_le_add le_rfl htail))).trans_eq ?_)
  rw [← one_add_one_eq_two]
  ac_rfl

/-- Finite-horizon Bellman inequality for an assembled `CodeExecDist` subprogram preserving the
full `Data ι r` state at `pc + c.size`. -/
theorem expectedStepsWithin_assemble (h : CodeExecDist w c x peakBound T μ) {p : Program σ B r}
    {pc : ℕ} (hp : Cslib.Program.Contains p pc (c.assemble pc)) (N : ℕ) :
    expectedStepsWithin w p N (.next ⟨pc, x⟩) ≤
      T + ∑' z, μ z * expectedStepsWithin w p N (.next ⟨pc + c.size, z⟩) := by
  induction h generalizing pc N with
  | of_codeExecPeak hd =>
    rw [Cslib.Probability.PMF.tsum_pure_mul]
    exact (hd.expectedStepsWithin_assemble hp).trans
      (add_le_add le_rfl (iSup₂_le fun _ ⟨_, hz, _⟩ => hz ▸ le_rfl))
  | @rand dst src x _ _ hfit =>
    cases N with
    | zero => simp
    | succ n =>
      rw [expectedStepsWithin_next_succ, eval_stepRand_rand hp.head hfit,
        Cslib.Probability.PMF.tsum_map_mul, Cslib.Probability.PMF.tsum_map_mul]
      exact add_le_add le_rfl <| tsum_le_tsum fun _ =>
        mul_le_mul_right (expectedStepsWithin_mono w p _ (Nat.le_succ n)) _
  | mono _ hT ih => exact (ih hp N).trans (add_le_add hT le_rfl)
  | seq _ _ ih₁ ih₂ =>
    refine (ih₁ hp.append_left N).trans <| (add_le_add le_rfl ?_).trans_eq (add_assoc _ _ _).symm
    refine (Cslib.Probability.PMF.tsum_mul_mono_support _ fun u hu =>
      ih₂ u hu (contains_seq_right hp) N).trans_eq ?_
    simp_rw [mul_add, tsum_add, Cslib.Program.Code.size, Nat.add_assoc,
      ← Cslib.Probability.PMF.tsum_bind_mul]
  | @branch_pos _ pos neg _ _ _ _ hc _ ih =>
    have hpc : pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) := by omega
    refine ((expectedStepsWithin_le_of_pure (stepRand_branch_pos hp.head hc)).trans
      (add_le_add le_rfl (ih (contains_branch_pos hp) N))).trans_eq ?_
    simp only [Cslib.Program.Code.size, hpc]
    ac_rfl
  | @branch_neg _ _ _ _ _ _ ν hc _ ih =>
    refine ((expectedStepsWithin_le_of_pure (stepRand_branch_neg hp.head hc)).trans
      (add_le_add le_rfl ((ih hp.cons_tail.append_left N).trans (add_le_add le_rfl
        (tsum_expectedStepsWithin_jump (contains_branch_jump hp) ν))))).trans_eq ?_
    simp only [Cslib.Program.Code.size, Nat.add_assoc, ← one_add_one_eq_two]
    ac_rfl
  | loop_iter hc _ _ ihb ihr =>
    exact expectedStepsWithin_iter_step (stepRand_branch_pos hp.head hc)
      (contains_loop_back hp) (ihb (contains_loop_body hp) N) (fun u hu => ihr u hu hp N)
  | loopUntil_iter hc _ _ ihb ihr =>
    exact expectedStepsWithin_iter_step (stepRand_branch_neg hp.head hc)
      (contains_loopUntil_back hp) (ihb hp.cons_tail.append_left N) (fun u hu => ihr u hu hp N)
  | @loop_geometric cond _ _ _ _ μ_body _ _ _ _ hp_pos _ hB hinv hp_exit _ hx_inv ih_body =>
    refine Cslib.Probability.PMF.loopExit_bellman_le
      (cond := fun v : Data ι r => cond.Holds ⟨v.regs, fun _ => 0⟩)
      (F := fun n z => expectedStepsWithin w p n (.next ⟨pc, z⟩)) hp_pos hinv hp_exit
      (fun _ => by simp) (fun n _ z hIz hcz => ?_) (fun n hn z hcz _ =>
        (((expectedStepsWithin_le_of_pure (stepRand_branch_neg hp.head hcz)).trans
          (add_le_add le_rfl (expectedStepsWithin_le_of_pure
            (stepRand_jump hp.cons_tail.head)))).trans_eq
          (by rw [← add_assoc, one_add_one_eq_two])).trans (add_le_add le_rfl (by
            simpa only [Cslib.Program.Code.size, Nat.add_assoc] using
              expectedStepsWithin_mono w p _ hn))) hx_inv
    exact ((expectedStepsWithin_succ_of_pure
      (stepRand_branch_pos hp.head hcz)).trans_le (add_le_add le_rfl
        (((ih_body z hIz hcz (contains_loop_body hp) n).trans
          (add_le_add (hB z hIz hcz) le_rfl)).trans (add_le_add le_rfl
            (tsum_expectedStepsWithin_jump (contains_loop_back hp) (μ_body z)))))).trans_eq
      (by rw [add_left_comm, ← add_assoc (1 : ℝ≥0∞), one_add_one_eq_two, ← add_assoc])

/-- Full-horizon Bellman inequality for `expectedTime` on an assembled `CodeExecDist` subprogram. -/
theorem expectedTime_assemble (h : CodeExecDist w c x peakBound T μ) {p : Program σ B r} {pc : ℕ}
    (hp : Cslib.Program.Contains p pc (c.assemble pc)) :
    expectedTime w p ⟨pc, x⟩ ≤ T + ∑' z, μ z * expectedTime w p ⟨pc + c.size, z⟩ :=
  (iSup_expectedStepsWithin w p ⟨pc, x⟩).symm.trans_le <|
    iSup_le fun N => (h.expectedStepsWithin_assemble hp N).trans <|
      add_le_add le_rfl (tsum_le_tsum fun z =>
        mul_le_mul_right (expectedStepsWithin_le_expectedTime w p N ⟨pc + c.size, z⟩) _)

private theorem safeWithin_iter_step {p : Program σ B r}
    {pc bodyPc bodySize loopSize horizon : ℕ} {μ₂ : Data ι r → PMF (Data ι r)}
    (hfrx : ∀ t, (x.addressSpaces t).frontier ≤ peakBound t)
    (hstep : stepRand w p (.next ⟨pc, x⟩) = pure (.next ⟨bodyPc, x⟩))
    (hback : p[bodyPc + bodySize]? = some (.jump pc))
    (hfru : ∀ u ∈ μ₁.support, ∀ t, (u.addressSpaces t).frontier ≤ peakBound t)
    (ihb : ∀ k, (∀ u ∈ μ₁.support, SafeWithin w p ⟨bodyPc + bodySize, u⟩ peakBound k) →
      SafeWithin w p ⟨bodyPc, x⟩ peakBound k)
    (ihr : ∀ u ∈ μ₁.support, ∀ k,
      (∀ z ∈ (μ₂ u).support, SafeWithin w p ⟨pc + loopSize, z⟩ peakBound k) →
      SafeWithin w p ⟨pc, u⟩ peakBound k)
    (hcont : ∀ z ∈ (μ₁.bind μ₂).support,
      SafeWithin w p ⟨pc + loopSize, z⟩ peakBound horizon) :
    SafeWithin w p ⟨pc, x⟩ peakBound horizon :=
  safeWithin_of_pure hfrx hstep fun k hk => ihb k fun u hu =>
    safeWithin_of_pure (hfru u hu) (stepRand_jump hback) fun k' hk' =>
      ihr u hu k' fun z hz =>
        (hcont z ((PMF.mem_support_bind_iff _ _ _).mpr ⟨u, hu, hz⟩)).anti (by omega)

/-- Horizon-bounded safety and peak-frontier transfer for an assembled `CodeExecDist` subprogram. -/
theorem safeWithin_assemble (h : CodeExecDist w c x peakBound T μ)
    {p : Program σ B r} {pc horizon : ℕ}
    (hp : Cslib.Program.Contains p pc (c.assemble pc))
    (hcont : ∀ z ∈ μ.support, SafeWithin w p ⟨pc + c.size, z⟩ peakBound horizon) :
    SafeWithin w p ⟨pc, x⟩ peakBound horizon := by
  induction h generalizing pc horizon with
  | of_codeExecPeak hd =>
    exact hd.safeWithin_assemble (fun _ _ ⟨_, hpk⟩ => hpk) hp
      fun z _ ⟨hz, _⟩ => hcont z (by simp [hz])
  | @rand dst src x _ hfr hfit =>
    exact safeWithin_of_rand hfr hp.head hfit fun k _ hk =>
      (hcont (x.set dst k.val) <| (PMF.mem_support_map_iff _ _ _).mpr
        ⟨k, ProbComp.support_eval _ ▸ ProbComp.mem_support_unifFin _ k, rfl⟩).anti (by omega)
  | mono _ _ ih => exact ih hp hcont
  | seq _ _ ih₁ ih₂ =>
    exact ih₁ hp.append_left fun u hu =>
      ih₂ u hu (contains_seq_right hp) fun z hz => by
        simpa [Cslib.Program.Code.size, Nat.add_assoc] using
          hcont z ((PMF.mem_support_bind_iff _ _ _).mpr ⟨u, hu, hz⟩)
  | @branch_pos _ pos neg _ _ _ _ hc hpos ih =>
    have hpc : pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) := by omega
    exact safeWithin_of_pure hpos.frontier_le
      (stepRand_branch_pos hp.head hc) fun _ hk =>
        ih (contains_branch_pos hp) fun z hz => by
          simpa [Cslib.Program.Code.size, hpc] using (hcont z hz).anti (by omega)
  | branch_neg hc hneg ih =>
    exact safeWithin_of_pure hneg.frontier_le
      (stepRand_branch_neg hp.head hc) fun _ hk =>
        ih hp.cons_tail.append_left fun z hz =>
          safeWithin_of_pure (hcont z hz).frontier_le
            (stepRand_jump (contains_branch_jump hp)) fun _ hk' => by
              simpa [Cslib.Program.Code.size, Nat.add_assoc] using (hcont z hz).anti (by omega)
  | loop_iter hc hbodyExec hrest ihb ihr =>
    exact safeWithin_iter_step hbodyExec.frontier_le
      (stepRand_branch_pos hp.head hc) (contains_loop_back hp)
      (fun u hu => (hrest u hu).frontier_le) (fun _ => ihb (contains_loop_body hp))
      (fun u hu _ => ihr u hu hp) hcont
  | loopUntil_iter hc hbodyExec hrest ihb ihr =>
    exact safeWithin_iter_step hbodyExec.frontier_le
      (stepRand_branch_neg hp.head hc) (contains_loopUntil_back hp)
      (fun u hu => (hrest u hu).frontier_le) (fun _ => ihb hp.cons_tail.append_left)
      (fun u hu _ => ihr u hu hp) hcont
  | @loop_geometric cond _ _ _ _ _ _ _ _ _ hp_pos hbody _ hinv hp_exit _ hx_inv ih_body =>
    refine Cslib.Probability.PMF.loopExit_safe_within
      (cond := fun v : Data ι r => cond.Holds ⟨v.regs, fun _ => 0⟩) hp_pos hinv hp_exit
      (fun _ _ z hIz hcz ih =>
        safeWithin_of_pure (hbody z hIz hcz).frontier_le
          (stepRand_branch_pos hp.head hcz) fun _ hk =>
          ih_body z hIz hcz (contains_loop_body hp) fun u hu =>
            safeWithin_of_pure ((hbody z hIz hcz).post_frontier_le u hu)
              (stepRand_jump (contains_loop_back hp)) fun k' hk' =>
              ih k' (by omega) u hu)
      (fun _ hn z hcz _ hz =>
        safeWithin_of_pure hz.frontier_le
          (stepRand_branch_neg hp.head hcz) fun _ _ =>
          safeWithin_of_pure hz.frontier_le
            (stepRand_jump hp.cons_tail.head) fun _ _ => by
              simpa [Cslib.Program.Code.size, Nat.add_assoc] using hz.anti (by omega))
      hx_inv hcont horizon le_rfl

section HaltedReachCodeDist
attribute [local irreducible] haltedReach

private theorem le_haltedReach_iter_step {p : Program σ B r}
    {pc bodyPc bodySize loopSize : ℕ} {store : AddressSpaceStore ι}
    {μ₂ : Data ι r → PMF (Data ι r)}
    (hstep : stepRand w p (.next ⟨pc, x⟩) = pure (.next ⟨bodyPc, x⟩))
    (hback : p[bodyPc + bodySize]? = some (.jump pc))
    (ihb : (∑' u, μ₁ u * haltedReach w p store (bodyPc + bodySize) u) ≤
      haltedReach w p store bodyPc x)
    (ihr : ∀ u ∈ μ₁.support, (∑' z, μ₂ u z * haltedReach w p store (pc + loopSize) z) ≤
      haltedReach w p store pc u) :
    (∑' z, (μ₁.bind μ₂) z * haltedReach w p store (pc + loopSize) z) ≤
      haltedReach w p store pc x := by
  rw [Cslib.Probability.PMF.tsum_bind_mul]
  exact (Cslib.Probability.PMF.tsum_mul_mono_support _ fun u hu =>
    (ihr u hu).trans (haltedReach_le_of_pure (stepRand_jump hback))).trans
    (ihb.trans (haltedReach_le_of_pure hstep))

/-- Halting-reachability transfer for an assembled `CodeExecDist` subprogram. -/
theorem le_haltedReach_assemble (h : CodeExecDist w c x peakBound T μ) {p : Program σ B r}
    {pc : ℕ} {store : AddressSpaceStore ι} (hp : Cslib.Program.Contains p pc (c.assemble pc)) :
    (∑' z, μ z * haltedReach w p store (pc + c.size) z) ≤ haltedReach w p store pc x := by
  induction h generalizing pc with
  | of_codeExecPeak hd =>
    rw [Cslib.Probability.PMF.tsum_pure_mul]
    exact (le_iInf₂ fun _ ⟨_, hz, _⟩ => hz ▸ le_rfl).trans (hd.le_haltedReach_assemble hp)
  | rand _ hfit =>
    exact (Cslib.Probability.PMF.tsum_map_mul _ _ _).trans_le
      (haltedReach_le_of_rand hp.head hfit)
  | mono _ _ ih => exact ih hp
  | seq _ _ ih₁ ih₂ =>
    simp only [Cslib.Program.Code.size, ← Nat.add_assoc]
    rw [Cslib.Probability.PMF.tsum_bind_mul]
    exact (Cslib.Probability.PMF.tsum_mul_mono_support _ fun u hu =>
      ih₂ u hu (contains_seq_right hp)).trans (ih₁ hp.append_left)
  | @branch_pos _ pos neg _ _ _ _ hc _ ih =>
    have hpc : pc + (neg.size + pos.size + 2) = pc + neg.size + 2 + pos.size := by omega
    simpa only [Cslib.Program.Code.size, hpc] using (ih (contains_branch_pos hp)).trans
      (haltedReach_le_of_pure (stepRand_branch_pos hp.head hc))
  | branch_neg hc _ ih =>
    exact (tsum_le_tsum fun z => mul_le_mul_right (by
      simpa only [Cslib.Program.Code.size, Nat.add_assoc] using
        haltedReach_le_of_pure (stepRand_jump (contains_branch_jump hp))) _).trans
      ((ih hp.cons_tail.append_left).trans
        (haltedReach_le_of_pure (stepRand_branch_neg hp.head hc)))
  | loop_iter hc _ _ ihb ihr =>
    exact le_haltedReach_iter_step (stepRand_branch_pos hp.head hc)
      (contains_loop_back hp) (ihb (contains_loop_body hp)) (fun u hu => ihr u hu hp)
  | loopUntil_iter hc _ _ ihb ihr =>
    exact le_haltedReach_iter_step (stepRand_branch_neg hp.head hc)
      (contains_loopUntil_back hp) (ihb hp.cons_tail.append_left) (fun u hu => ihr u hu hp)
  | @loop_geometric cond _ _ _ _ _ _ _ _ _ hp_pos _ _ hinv hp_exit _ hx_inv ih_body =>
    exact Cslib.Probability.PMF.tsum_loopExit_mul_le
      (cond := fun v : Data ι r => cond.Holds ⟨v.regs, fun _ => 0⟩) hp_pos hinv hp_exit
      (fun z hIz hcz =>
        (tsum_le_tsum fun u => mul_le_mul_right (haltedReach_le_of_pure
          (stepRand_jump (contains_loop_back hp))) _).trans <|
        (ih_body z hIz hcz (contains_loop_body hp)).trans <|
          haltedReach_le_of_pure (stepRand_branch_pos hp.head hcz))
      (fun z hcz _ => LE.le.trans (by
        simpa only [Cslib.Program.Code.size, Nat.add_assoc] using
          haltedReach_le_of_pure (stepRand_jump hp.cons_tail.head))
        (haltedReach_le_of_pure (stepRand_branch_neg hp.head hcz)))
      hx_inv

end HaltedReachCodeDist

/-- Compile a structured `CodeExecDist` witness via `Code.program` to a flat `ExecProgramDist`
witness on the projected store distribution `μ.map Data.addressSpaces`, charging `1` extra step for
the trailing `Instr.halt`. -/
theorem toExecProgramDist (h : CodeExecDist w c x peakBound T μ) :
    ExecProgramDist w c.program ⟨0, x⟩ peakBound (T + 1) (μ.map Data.addressSpaces) := by
  have hp : Cslib.Program.Contains c.program 0 (c.assemble 0) := ⟨[], [.halt], rfl, rfl⟩
  have hhalt : c.program[0 + c.size]? = some .halt := by simp [Code.program]
  have hpeak : PeakFrontierLe w c.program ⟨0, x⟩ peakBound := fun t cfg hcfg =>
    h.safeWithin_assemble hp (fun z hz k _ out hout => by
      cases k <;> simp only [evalRand, runRand, stepRand, step, hhalt, pure_bind,
        runRand_halted, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hout <;>
        exact hout ▸ h.post_frontier_le z hz) t le_rfl cfg hcfg
  refine ⟨hpeak, ?_, fun store => ?_⟩
  · refine (h.expectedTime_assemble hp).trans <| add_le_add le_rfl <|
      Cslib.Probability.PMF.tsum_mul_le_of_support μ fun z _ => by
        simpa only [Nat.cast_one] using
          expectedTime_le_of_halted (w := w) (p := c.program) (s := ⟨0 + c.size, z⟩) (T := 1)
            fun out hout => by
              simp only [evalRand, runRand, stepRand, step, hhalt, pure_bind,
                ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
              exact ⟨z.addressSpaces, hout⟩
  · rw [PMF.map_apply]
    refine (tsum_le_tsum fun z => ?_).trans (h.le_haltedReach_assemble (store := store) hp)
    split_ifs with heq
    · refine le_mul_of_one_le_right' <| le_iSup_of_le 1 <| ?_
      simp only [evalRand, runRand, stepRand, step, hhalt, pure_bind, ProbComp.eval_pure, heq,
        PMF.pure_apply_self, le_rfl]
    · exact zero_le

/-- Compile a family of `CodeExecDist` derivations starting from `Data.init initStores` directly
into `Program.SolvesRandAt`. -/
theorem toSolvesRandAt {spec : ProblemSpec σ} {time : AddressSpaceStore ι → ℝ≥0∞}
    (h : ∀ initStores, initStores.Bounded → spec.pre initStores →
      ∃ peakBound μ, CodeExecDist w c (.init initStores) peakBound (time initStores) μ ∧
        ∀ z ∈ μ.support, spec.post initStores z.addressSpaces) :
    c.program.SolvesRandAt w spec (fun initStores => time initStores + 1) :=
  ExecProgramDist.toSolvesRandAt fun initStores hb hpre => by
    obtain ⟨peakBound, μ, hc, hpost⟩ := h initStores hb hpre
    refine ⟨peakBound, μ.map Data.addressSpaces, hc.toExecProgramDist, fun store hstore => ?_⟩
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hstore
    exact hpost z hz

end CodeExecDist

end Cslib.WordRAM.AddressSpace

end
