/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Spec
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.Semantics
import CslibFrontier.Probability.PMF.Event

/-!
# Clocked randomized execution for address-space-based word RAMs

This module adds clocked randomized operational semantics, syntactic `rand`-freeness predicates,
extended-nonnegative-real expected running time, and CPU-independent randomized solving contracts
for `Cslib.WordRAM.AddressSpace.Program`, reusing `Cslib.WordRAM.AddressSpace.Outcome` directly with
absorbing `.halt` and `.fault` outcomes. All definitions and theorems are universe-polymorphic over
`ι : Type*` via heterogeneous `PFunctor.FreeM.bind` in `stepRand`, except
`Cslib.WordRAM.AddressSpace.runRand_isQueryBounded_zero_of_isRandFree`, where
`OracleComp.IsQueryBounded` pins `ι` to `Type`.

On `Instr.rand dst src`, when the bound stored in `src` fits the CPU word width, `stepRand` draws
uniformly from the inclusive integer range `[0, regs src]` via `ProbComp.unifFin`, writes the sample
into `dst`, and advances the program counter by `1`. If the value in `src` does not fit the CPU word
width, `stepRand` transitions to the absorbing `.fault` outcome. Every non-`rand` instruction
delegates directly to `Cslib.WordRAM.AddressSpace.step`.

Expected running time (`Cslib.WordRAM.AddressSpace.expectedTime`) sums `PMF.toOuterMeasure` of
`(Outcome.haltedSet ι r)ᶜ` (both `.next` and `.fault`) across all step horizons. Unlike
`Cslib.WordRAM.expectedTime` (which sums only active running mass so faulting contributes `0`),
summing `(Outcome.haltedSet ι r)ᶜ` assigns `⊤` to faulting runs as well as diverging runs, and
agrees identically with summing active `.next` mass on every `RandFaultFree` execution.

This module is original infrastructure and stays independent of
`Cslib.DataStructure.StateTransitionSpec`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.Instr.IsRandFree`, `Cslib.WordRAM.AddressSpace.Program.IsRandFree`:
  syntactic absence predicates for `Instr.rand` with `Decidable` instances.
* `Cslib.WordRAM.AddressSpace.Outcome.Bounded`, `Cslib.WordRAM.AddressSpace.Outcome.haltedSet`,
  `Cslib.WordRAM.AddressSpace.Outcome.haltedIn`: word-width boundedness and halted event subsets on
  `Cslib.WordRAM.AddressSpace.Outcome`.
* `Cslib.WordRAM.AddressSpace.stepRand`, `Cslib.WordRAM.AddressSpace.runRand`,
  `Cslib.WordRAM.AddressSpace.evalRand`: single-step and clocked randomized execution in `ProbComp`
  and `PMF`.
* `Cslib.WordRAM.AddressSpace.RandFaultFree`, `Cslib.WordRAM.AddressSpace.expectedTime`:
  fault freedom and expected step count in `ℝ≥0∞`.
* `Cslib.WordRAM.AddressSpace.Program.SolvesRandAt`,
  `Cslib.WordRAM.AddressSpace.CPUModel.SolvesRand`, `Cslib.WordRAM.AddressSpace.UniformSolvesRand`:
  randomized solving contracts over the unchanged CPU-independent
  `Cslib.WordRAM.AddressSpace.ProblemSpec`, with input admissibility on `UniformSolvesRand`.

## Main results

* `Cslib.WordRAM.AddressSpace.stepRand_next_cases`,
  `Cslib.WordRAM.AddressSpace.runRand_add`: four-way case split of `stepRand` on active states and
  additive composition of clocked runs.
* `Cslib.WordRAM.AddressSpace.stepRand_bounded`, `Cslib.WordRAM.AddressSpace.runRand_bounded`:
  preservation of `Outcome.Bounded` on supported outcomes.
* `Cslib.WordRAM.AddressSpace.runRand_eq_pure_halted_iff`,
  `Cslib.WordRAM.AddressSpace.DetReach.runRand_pure`,
  `Cslib.WordRAM.AddressSpace.DetReach.evalRand_add`: full two-way equivalence between pure halting
  and `Halts` on arbitrary programs, and pure execution / horizon shifting along `DetReach` traces.
* `Cslib.WordRAM.AddressSpace.runRand_isQueryBounded_zero_of_isRandFree`: zero oracle queries on
  `rand`-free programs.
* `Cslib.WordRAM.AddressSpace.runRand_weaken`,
  `Cslib.WordRAM.AddressSpace.runRand_mapSimulates_ofHom`: invariance under address space capability
  weakening and basis homomorphisms (including faulting runs).
* `Cslib.WordRAM.AddressSpace.evalRand_haltedIn_mono`,
  `Cslib.WordRAM.AddressSpace.evalRand_haltedIn_compl_anti`,
  `Cslib.WordRAM.AddressSpace.not_mem_support_of_iSup_haltedIn_eq_one`: monotonicity of halting-set
  mass, antitonicity of its complement, and exclusion of outside absorbing outcomes when limiting
  halting mass equals `1`.
* `Cslib.WordRAM.AddressSpace.expectedTime_le_of_halted`,
  `Cslib.WordRAM.AddressSpace.expectedTime_eq_top_of_fault`,
  `Cslib.WordRAM.AddressSpace.RandFaultFree.expectedTime_eq_tsum_next`,
  `Cslib.WordRAM.AddressSpace.almostSurelyHalts_of_expectedTime_ne_top`: tail-sum bounds, divergence
  to `⊤` on fault, active-mass sum characterization on fault-free runs, and almost-sure halting from
  finite expected time.
* `Cslib.WordRAM.AddressSpace.runRand_mapSimulates`,
  `Cslib.WordRAM.AddressSpace.evalRand_mapSimulates`,
  `Cslib.WordRAM.AddressSpace.RandFaultFree.expectedTime_mapSimulates`: invariance of fault-free
  randomized execution and expected time along `Basis.Simulates`.
* `Cslib.WordRAM.AddressSpace.Program.SolvesRandAt.faultFree`,
  `Cslib.WordRAM.AddressSpace.Program.SolvesRandAt.of_haltedWithin`,
  `Cslib.WordRAM.AddressSpace.Program.SolvesAt.toSolvesRandAt`: derived fault freedom from
  almost-sure halting, finite-horizon constructor, and collapse of deterministic `Program.SolvesAt`
  into `Program.SolvesRandAt`.
* `Cslib.WordRAM.AddressSpace.Program.SolvesRandAt.mapSimulates`,
  `Cslib.WordRAM.AddressSpace.CPUModel.SolvesRand.mapSimulates`,
  `Cslib.WordRAM.AddressSpace.UniformSolvesRand.mapSimulates`,
  `Cslib.WordRAM.AddressSpace.Program.SolvesRandAt.weaken`,
  `Cslib.WordRAM.AddressSpace.CPUModel.SolvesRand.weaken`,
  `Cslib.WordRAM.AddressSpace.UniformSolvesRand.weaken`: zero-overhead transport of randomized
  solutions along `Basis.Simulates` and pointwise `≤` on `AddressSpaceSig`.
-/

public section

open scoped ENNReal

namespace Cslib.WordRAM.AddressSpace

/-! ## Syntactic `rand`-freeness and outcome predicates -/

variable {ι : Type*} {σ σ₁ σ₂ : AddressSpaceSig ι} {B B' : Basis} {r : ℕ}

/-- An instruction is `rand`-free when it is not `Instr.rand`. -/
@[expose] def Instr.IsRandFree : Instr σ B r → Prop
  | .rand _ _ => False
  | _ => True

/-- Decidability of `Instr.IsRandFree`. -/
instance (i : Instr σ B r) : Decidable i.IsRandFree :=
  match i with
  | .rand _ _ => isFalse id
  | .op _ | .jump _ | .branch _ _ | .halt => isTrue trivial

/-- A program is `rand`-free when none of its instructions is `Instr.rand`. -/
@[expose] def Program.IsRandFree (p : Program σ B r) : Prop :=
  ∀ i ∈ p, i.IsRandFree

/-- Decidability of `Program.IsRandFree`. -/
instance (p : Program σ B r) : Decidable p.IsRandFree :=
  inferInstanceAs (Decidable (∀ i ∈ p, i.IsRandFree))

/-- Word-width boundedness lifted to execution outcomes. -/
@[expose] def Outcome.Bounded (w : ℕ) : Outcome ι r → Prop
  | .next s => s.data.Bounded w
  | .halt addressSpaces => addressSpaces.Bounded
  | .fault => True

/-- Cleanly halted execution outcomes. -/
@[expose] def Outcome.haltedSet (ι : Type*) (r : ℕ) : Set (Outcome ι r) :=
  {cfg | ∃ addressSpaces, cfg = .halt addressSpaces}

/-- Cleanly halted execution outcomes whose final address space store lies in `E`. -/
@[expose] def Outcome.haltedIn {ι : Type*} {r : ℕ} (E : Set (AddressSpaceStore ι)) :
    Set (Outcome ι r) :=
  {cfg | ∃ st ∈ E, cfg = .halt st}

/-- Halting in `Set.univ` coincides with `Outcome.haltedSet`. -/
theorem Outcome.haltedIn_univ (ι : Type*) (r : ℕ) :
    Outcome.haltedIn (r := r) (Set.univ : Set (AddressSpaceStore ι)) = Outcome.haltedSet ι r := by
  ext cfg
  simp [Outcome.haltedIn, Outcome.haltedSet]

/-! ## Clocked randomized execution -/

/-- Execute one randomized step of `p` at CPU width `w`.
When `p[s.pc]? = some (.rand dst src)` and `Fits w (s.data.regs src)`, samples uniformly from the
inclusive range `[0, s.data.regs src]` via `ProbComp.unifFin (s.data.regs src)`, stores the value
in `dst`, and advances `pc` by `1`. Faults if `¬Fits w (s.data.regs src)`. Every non-`rand`
instruction delegates directly to `step w p s`, and `.halt` and `.fault` outcomes are absorbing. -/
@[expose] def stepRand [DecidableEq ι] (w : ℕ)
    (p : Program σ B r) : Outcome ι r → ProbComp (Outcome ι r)
  | .next s =>
    match p[s.pc]? with
    | some (.rand dst src) =>
      if Fits w (s.data.regs src) then
        PFunctor.FreeM.bind (ProbComp.unifFin (s.data.regs src)) fun k =>
          pure (.next ⟨s.pc + 1, s.data.set dst k.val⟩)
      else
        pure .fault
    | _ => pure (step w p s)
  | cfg => pure cfg

/-- Clocked `T`-step randomized execution of `p` at CPU width `w`. -/
@[expose] def runRand [DecidableEq ι] (w : ℕ) (p : Program σ B r) :
    ℕ → Outcome ι r → ProbComp (Outcome ι r)
  | 0, cfg => pure cfg
  | T + 1, cfg => do
    let cfg' ← stepRand w p cfg
    runRand w p T cfg'

/-- Outcome distribution produced by `runRand` after `T` steps starting from state `s`. -/
@[expose] noncomputable def evalRand [DecidableEq ι] (w : ℕ)
    (p : Program σ B r) (T : ℕ) (s : State ι r) : PMF (Outcome ι r) :=
  (runRand w p T (.next s)).eval

private theorem stepRand_eq_step [DecidableEq ι] {w : ℕ}
    {p : Program σ B r} {s : State ι r} (h : ∀ dst src, p[s.pc]? ≠ some (.rand dst src)) :
    stepRand w p (.next s) = pure (step w p s) := by
  rcases hpc : p[s.pc]? with _ | (_ | _ | _ | _ | ⟨dst, src⟩) <;>
    first | exact absurd hpc (h _ _) | simp only [stepRand, hpc]

/-- A non-faulting deterministic `step` yields the same pure outcome under `stepRand`. -/
theorem stepRand_of_step_ne_fault [DecidableEq ι] {w : ℕ} {p : Program σ B r} {s : State ι r}
    {cfg : Outcome ι r} (h : step w p s = cfg) (hne : cfg ≠ .fault) :
    stepRand w p (.next s) = pure cfg :=
  h ▸ stepRand_eq_step fun _ _ hpc => hne (by simpa [step, hpc] using h.symm)

/-- Four-way case split of `stepRand` on an active `.next s` state: fault, deterministic halt,
deterministic continuing step, or non-faulting `Instr.rand`. -/
theorem stepRand_next_cases [DecidableEq ι] (w : ℕ) (p : Program σ B r) (s : State ι r) :
    stepRand w p (.next s) = pure .fault ∨
    (∃ fin, step w p s = .halt fin ∧ stepRand w p (.next s) = pure (.halt fin)) ∨
    (∃ s', step w p s = .next s' ∧ stepRand w p (.next s) = pure (.next s')) ∨
    (∃ dst src, p[s.pc]? = some (.rand dst src) ∧ Fits w (s.data.regs src)) := by
  by_cases hr : ∃ dst src, p[s.pc]? = some (.rand dst src)
  · obtain ⟨dst, src, hpc⟩ := hr
    by_cases hfit : Fits w (s.data.regs src)
    · exact Or.inr (Or.inr (Or.inr ⟨dst, src, hpc, hfit⟩))
    · exact Or.inl (by simp [stepRand, hpc, hfit])
  · have hsr := stepRand_eq_step (w := w) fun dst src hpc => hr ⟨dst, src, hpc⟩
    cases hs : step w p s with
    | fault => exact Or.inl (hs ▸ hsr)
    | halt fin => exact Or.inr (Or.inl ⟨fin, rfl, hs ▸ hsr⟩)
    | next s' => exact Or.inr (Or.inr (Or.inl ⟨s', rfl, hs ▸ hsr⟩))

/-- Halted outcomes remain fixed under clocked randomized execution. -/
@[simp] theorem runRand_halted [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (T : ℕ) (addressSpaces : AddressSpaceStore ι) :
    runRand w p T (.halt addressSpaces) = pure (.halt addressSpaces) := by
  induction T with
  | zero => rfl
  | succ T ih => simp only [runRand, stepRand, pure_bind, ih]

/-- Fault outcomes remain fixed under clocked randomized execution. -/
@[simp] theorem runRand_faulted [DecidableEq ι] (w : ℕ) (p : Program σ B r) (T : ℕ) :
    runRand w p T .fault = pure .fault := by
  induction T with
  | zero => rfl
  | succ T ih => simp only [runRand, stepRand, pure_bind, ih]

/-- Clocked randomized runs compose additively in `ProbComp`. -/
theorem runRand_add [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (T₁ T₂ : ℕ) (cfg : Outcome ι r) :
    runRand w p (T₁ + T₂) cfg = (do
      let cfg' ← runRand w p T₁ cfg
      runRand w p T₂ cfg') := by
  induction T₁ generalizing cfg with
  | zero => simp only [Nat.zero_add, runRand, pure_bind]
  | succ T₁ ih =>
    rw [Nat.succ_add, runRand, runRand, bind_assoc]
    exact congrArg (stepRand w p cfg >>= ·) (funext ih)

/-! ## Boundedness and deterministic collapse -/

/-- Every outcome in the support of a single `stepRand` preserves `Outcome.Bounded w`. -/
theorem stepRand_bounded [DecidableEq ι] {w : ℕ}
    {p : Program σ B r} {cfg cfg' : Outcome ι r}
    (hcfg : cfg.Bounded w) (hmem : cfg' ∈ (stepRand w p cfg).support) :
    cfg'.Bounded w := by
  cases cfg with
  | halt _ | fault => exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ hcfg
  | next s =>
    by_cases hr : ∃ dst src, p[s.pc]? = some (.rand dst src)
    · obtain ⟨dst, src, hpc⟩ := hr
      by_cases hfit : Fits w (s.data.regs src)
      · simp only [stepRand, hpc, hfit, ↓reduceIte] at hmem
        obtain ⟨k, -, hk⟩ := OracleComp.mem_supportWith_freeMBind_iff.mp hmem
        cases OracleComp.eq_of_mem_supportWith_pure hk
        refine ⟨fun j => ?_, hcfg.2⟩
        rcases eq_or_ne j dst with rfl | hne
        · simpa [Data.set] using hfit.of_le (Nat.le_of_lt_succ k.isLt)
        · simpa [Data.set, Function.update_of_ne hne] using hcfg.1 j
      · simp only [stepRand, hpc, hfit, ↓reduceIte] at hmem
        cases OracleComp.eq_of_mem_supportWith_pure hmem
        trivial
    · rw [stepRand_eq_step fun dst src hpc => hr ⟨dst, src, hpc⟩] at hmem
      cases OracleComp.eq_of_mem_supportWith_pure hmem
      cases hstep : step w p s with
      | next s' => exact step_bounded hcfg hstep
      | halt _ => exact (step_eq_halt_iff.mp hstep).2 ▸ hcfg.2
      | fault => trivial

/-- Every outcome in the support of `runRand` preserves `Outcome.Bounded w`. -/
theorem runRand_bounded [DecidableEq ι] {w T : ℕ} {p : Program σ B r}
    {cfg cfg' : Outcome ι r}
    (hcfg : cfg.Bounded w) (hmem : cfg' ∈ (runRand w p T cfg).support) :
    cfg'.Bounded w := by
  induction T generalizing cfg with
  | zero => exact (OracleComp.eq_of_mem_supportWith_pure hmem).symm ▸ hcfg
  | succ T ih =>
    obtain ⟨mid, hmid, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hmem
    exact ih (stepRand_bounded hcfg hmid) hrest

private theorem runRand_eq_pure_halted_of_halts [DecidableEq ι] {w bound : ℕ}
    {p : Program σ B r} {s : State ι r} {post : AddressSpaceStore ι → Prop}
    (h : Halts w p s post bound) :
    ∃ fin, post fin ∧ runRand w p bound (.next s) = pure (.halt fin) := by
  induction bound generalizing s with
  | zero => cases h
  | succ bound ih =>
    rcases h.step_cases with ⟨hhalt, hpost⟩ | ⟨s', hnext, hrest⟩
    · refine ⟨s.data.addressSpaces, hpost, ?_⟩
      rw [runRand, stepRand_of_step_ne_fault hhalt (by simp), pure_bind, runRand_halted]
    · rw [runRand, stepRand_of_step_ne_fault hnext (by simp), pure_bind]
      exact ih hrest

/-- Halting purely in `bound` steps is equivalent to `Halts` for every program `p`. -/
theorem runRand_eq_pure_halted_iff [DecidableEq ι] {w bound : ℕ}
    {p : Program σ B r} {s : State ι r} {post : AddressSpaceStore ι → Prop} :
    (∃ fin, post fin ∧ runRand w p bound (.next s) = pure (.halt fin)) ↔
      Halts w p s post bound := by
  refine ⟨fun h => ?_, runRand_eq_pure_halted_of_halts⟩
  induction bound generalizing s with
  | zero =>
    obtain ⟨_, _, heq⟩ := h
    cases (PFunctor.FreeM.pure_inj _ _).mp heq
  | succ bound ih =>
    have hfault (hnr : ∀ dst src, p[s.pc]? ≠ some (.rand dst src))
        (hf : step w p s = .fault) : False := by
      obtain ⟨_, _, heq⟩ := h
      rw [runRand, stepRand_eq_step hnr, hf, pure_bind, runRand_faulted] at heq
      cases (PFunctor.FreeM.pure_inj _ _).mp heq
    cases hpc : p[s.pc]? with
    | none => exact (hfault (by simp [hpc]) (by simp [step, hpc])).elim
    | some instr =>
      cases instr with
      | halt =>
        obtain ⟨fin, hpost, heq⟩ := h
        simp only [runRand, stepRand, step, hpc, pure_bind, runRand_halted] at heq
        cases (PFunctor.FreeM.pure_inj _ _).mp heq
        exact .halt hpc hpost
      | op o =>
        cases heval : o.eval w s.data with
        | none => exact (hfault (by simp [hpc]) (by simp [step, hpc, heval])).elim
        | some x =>
          exact .op hpc heval (ih (by simpa [runRand, stepRand, step, hpc, heval] using h))
      | jump target =>
        exact .jump hpc (ih (by simpa [runRand, stepRand, step, hpc] using h))
      | branch c target =>
        exact .branch hpc (ih (by simpa [runRand, stepRand, step, hpc] using h))
      | rand dst src =>
        obtain ⟨_, _, heq⟩ := h
        by_cases hfit : Fits w (s.data.regs src)
        · simp only [runRand, stepRand, hpc, hfit, ↓reduceIte, ← PFunctor.FreeM.bind_eq_bind,
            PFunctor.FreeM.bind_assoc] at heq
          cases heq
        · simp only [runRand, stepRand, hpc, hfit, ↓reduceIte, pure_bind, runRand_faulted] at heq
          cases (PFunctor.FreeM.pure_inj _ _).mp heq

/-- A `k`-step `DetReach` trace executes purely in `runRand` to `.next s'`, visiting only `.next`
states with frontier profiles pointwise at most `pk` at every intermediate step `j ≤ k`. -/
theorem DetReach.runRand_pure [DecidableEq ι] {w k : ℕ} {p : Program σ B r} {pk : ι → ℕ}
    {s s' : State ι r} (h : DetReach w p pk s s' k) :
    runRand w p k (.next s) = pure (.next s') ∧
      ∀ j ≤ k, ∃ u, runRand w p j (.next s) = pure (.next u) ∧ frontierOf u ≤ pk := by
  induction h with
  | refl hfr => exact ⟨rfl, fun _ hj => ⟨_, Nat.le_zero.mp hj ▸ rfl, hfr⟩⟩
  | step hfr hs _ ih =>
    have hsr := stepRand_of_step_ne_fault hs (by simp)
    refine ⟨by rw [runRand, hsr, pure_bind, ih.1], fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨_, rfl, hfr⟩
    | succ j =>
      rw [runRand, hsr, pure_bind]
      exact ih.2 j (Nat.le_of_succ_le_succ hj)

/-- Shifting a clocked randomized run past a `k`-step `DetReach` trace yields the run from `s'`. -/
theorem DetReach.evalRand_add [DecidableEq ι] {w k : ℕ} {p : Program σ B r} {pk : ι → ℕ}
    {s s' : State ι r} (h : DetReach w p pk s s' k) (t : ℕ) :
    evalRand w p (k + t) s = evalRand w p t s' := by
  rw [evalRand, runRand_add, h.runRand_pure.1, pure_bind, evalRand]

/-- On a `rand`-free program, clocked execution issues zero oracle queries. -/
theorem runRand_isQueryBounded_zero_of_isRandFree {ι : Type} [DecidableEq ι]
    {σ : AddressSpaceSig ι} {w T : ℕ}
    {p : Program σ B r} (hr : p.IsRandFree) (cfg : Outcome ι r) :
    (runRand w p T cfg).IsQueryBounded 0 := by
  induction T generalizing cfg with
  | zero => exact .pure _ 0
  | succ T ih =>
    have hstep : (stepRand w p cfg).IsQueryBounded 0 := by
      cases cfg with
      | halt _ | fault => exact .pure _ 0
      | next s =>
        rw [stepRand_eq_step fun _ _ hpc => hr _ (List.mem_of_getElem? hpc)]
        exact .pure _ 0
    simpa only [runRand, Nat.add_zero] using hstep.bind ih

/-! ## Capability weakening and basis homomorphism invariance -/

private theorem runRand_mapInstr [DecidableEq ι] {w : ℕ} {p : Program σ₁ B r}
    (f : Instr σ₁ B r → Instr σ₂ B' r)
    (P : ℕ → Outcome ι r → Prop)
    (hP_step : ∀ T cfg cfg', P (T + 1) cfg →
      cfg' ∈ (stepRand w p cfg).support → P T cfg')
    (hop : ∀ T s o, P (T + 1) (.next s) → p[s.pc]? = some (.op o) →
      ∃ o', f (.op o) = .op o' ∧ o'.eval w s.data = o.eval w s.data)
    (hjump : ∀ target, f (.jump target) = .jump target)
    (hbranch : ∀ c target, f (.branch c target) = .branch c target)
    (hhalt : f .halt = .halt)
    (hrand : ∀ dst src, f (.rand dst src) = .rand dst src)
    (T : ℕ) (cfg : Outcome ι r) (hP : P T cfg) :
    runRand w (p.map f) T cfg = runRand w p T cfg := by
  induction T generalizing cfg with
  | zero => rfl
  | succ T ih =>
    have hstep : stepRand w (p.map f) cfg = stepRand w p cfg := by
      cases cfg with
      | halt _ | fault => rfl
      | next s =>
        cases hpc : p[s.pc]? with
        | none => simp [stepRand, step, hpc]
        | some i =>
          cases i with
          | op o =>
            obtain ⟨o', hf, he⟩ := hop T s o hP hpc
            simp [stepRand, step, hpc, hf, he]
          | jump target => simp [stepRand, step, hpc, hjump target]
          | branch c target => simp [stepRand, step, hpc, hbranch c target]
          | halt => simp [stepRand, step, hpc, hhalt]
          | rand dst src => simp [stepRand, hpc, hrand dst src]
    simp only [runRand, hstep]
    exact OracleComp.bind_congr_on_support fun cfg' hmem =>
      ih cfg' (hP_step T cfg cfg' hP hmem)

/-- Weakening a program's address space capability signature leaves `runRand` unchanged. -/
@[simp] theorem runRand_weaken [DecidableEq ι] (hσ : σ₁ ≤ σ₂) (w : ℕ)
    (p : Program σ₁ B r) (T : ℕ) (cfg : Outcome ι r) :
    runRand w (p.weaken hσ) T cfg = runRand w p T cfg :=
  runRand_mapInstr (Instr.weaken hσ) (fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (fun _ s o _ _ => ⟨o.weaken hσ, rfl, Op.eval_weaken hσ w o s.data⟩)
    (fun _ => rfl) (fun _ _ => rfl) rfl (fun _ _ => rfl) T cfg trivial

/-- Translating a program along a basis homomorphism leaves `runRand` unchanged, including faults.
-/
@[simp] theorem runRand_mapSimulates_ofHom [DecidableEq ι] (φ : B.Hom B') (w : ℕ)
    (p : Program σ B r) (T : ℕ) (cfg : Outcome ι r) :
    runRand w (p.mapSimulates (.ofHom φ)) T cfg = runRand w p T cfg :=
  runRand_mapInstr (Instr.mapSimulates (.ofHom φ)) (fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (fun _ s o _ _ => ⟨o.mapSimulates (.ofHom φ), rfl, Op.eval_mapSimulates_ofHom φ w o s.data⟩)
    (fun _ => rfl) (fun _ _ => rfl) rfl (fun _ _ => rfl) T cfg trivial

/-! ## Fault-freedom, expected running time, and solving contracts -/

/-- Starting from `s`, randomized execution of `p` never reaches `.fault` at any step horizon. -/
@[expose] def RandFaultFree [DecidableEq ι] (w : ℕ) (p : Program σ B r) (s : State ι r) : Prop :=
  ∀ t : ℕ, .fault ∉ (evalRand w p t s).support

/-- Expected running time of `p` from `s` at CPU width `w`, defined as the tail sum of
`(Outcome.haltedSet ι r)ᶜ` probability mass across all step horizons. Unlike
`Cslib.WordRAM.expectedTime` (which sums only active running mass so faulting contributes `0`),
summing `(Outcome.haltedSet ι r)ᶜ` assigns `⊤` to faulting runs as well as diverging runs, and
agrees identically with summing active `.next` mass on every `RandFaultFree` execution. -/
@[expose] noncomputable def expectedTime [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (s : State ι r) : ℝ≥0∞ :=
  ∑' t : ℕ, (evalRand w p t s).toOuterMeasure (Outcome.haltedSet ι r)ᶜ

private theorem runRand_eq_of_halted_at [DecidableEq ι] {w T t : ℕ}
    {p : Program σ B r} {s : State ι r}
    (hhalt : ∀ cfg ∈ (evalRand w p T s).support, ∃ addressSpaces, cfg = .halt addressSpaces)
    (ht : T ≤ t) :
    runRand w p t (.next s) = runRand w p T (.next s) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = T + k := ⟨t - T, by omega⟩
  rw [runRand_add]
  refine (OracleComp.bind_congr_on_support fun cfg hmem => ?_).trans (bind_pure _)
  obtain ⟨addressSpaces, rfl⟩ := hhalt cfg (by simpa [evalRand, ProbComp.support_eval] using hmem)
  exact runRand_halted w p k addressSpaces

/-- Probability mass on any absorbing outcome `c` is monotone non-decreasing in the step horizon. -/
theorem absorbing_mass_mono [DecidableEq ι] {w t₁ t₂ : ℕ}
    {p : Program σ B r} {s : State ι r} {c : Outcome ι r}
    (habs : ∀ k, runRand w p k c = pure c) (hle : t₁ ≤ t₂) :
    evalRand w p t₁ s c ≤ evalRand w p t₂ s c := by
  obtain ⟨k, rfl⟩ : ∃ k, t₂ = t₁ + k := ⟨t₂ - t₁, by omega⟩
  simp only [evalRand, runRand_add, ProbComp.eval_bind, PMF.bind_apply]
  have hself : (runRand w p t₁ (.next s)).eval c *
      (runRand w p k c).eval c = (runRand w p t₁ (.next s)).eval c := by
    simp [habs]
  exact hself ▸ le_tsum (f := fun cfg =>
    (runRand w p t₁ (.next s)).eval cfg * (runRand w p k cfg).eval c) c

/-- Probability mass of halting in `E` is monotone non-decreasing in the step horizon. -/
theorem evalRand_haltedIn_mono [DecidableEq ι] (w : ℕ) (p : Program σ B r) (s : State ι r)
    (E : Set (AddressSpaceStore ι)) :
    Monotone fun t => (evalRand w p t s).toOuterMeasure (Outcome.haltedIn E) := by
  intro _ _ hle
  simp only [PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun cfg => ?_
  by_cases hcfg : cfg ∈ Outcome.haltedIn E
  · rw [Set.indicator_of_mem hcfg, Set.indicator_of_mem hcfg]
    obtain ⟨st, _, rfl⟩ := hcfg
    exact absorbing_mass_mono (s := s) (fun k => runRand_halted w p k st) hle
  · simp [hcfg]

/-- Probability mass of not having halted in `E` is antitone in the step horizon. -/
theorem evalRand_haltedIn_compl_anti [DecidableEq ι] (w : ℕ) (p : Program σ B r) (s : State ι r)
    (E : Set (AddressSpaceStore ι)) :
    Antitone fun t => (evalRand w p t s).toOuterMeasure (Outcome.haltedIn E)ᶜ := by
  intro t₁ _ hle
  refine (ENNReal.add_le_add_iff_left
    (Cslib.Probability.PMF.toOuterMeasure_ne_top (evalRand w p t₁ s) (Outcome.haltedIn E))).mp ?_
  exact (add_le_add (evalRand_haltedIn_mono w p s E hle) le_rfl).trans_eq
    ((Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal _ _).trans
      (Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal _ _).symm)

/-- If `evalRand` halts in `E` with limiting probability `1`, no absorbing outcome outside
`Outcome.haltedIn E` can lie in the support at any finite horizon. -/
theorem not_mem_support_of_iSup_haltedIn_eq_one [DecidableEq ι] {w t₀ : ℕ} {p : Program σ B r}
    {s : State ι r} {E : Set (AddressSpaceStore ι)} {c : Outcome ι r}
    (h1 : (⨆ t : ℕ, (evalRand w p t s).toOuterMeasure (Outcome.haltedIn E)) = 1)
    (habs : ∀ k, runRand w p k c = pure c) (hc : c ∉ Outcome.haltedIn E) :
    c ∉ (evalRand w p t₀ s).support := by
  intro hmem
  have hsum : (⨆ t : ℕ, (evalRand w p t s).toOuterMeasure (Outcome.haltedIn E)) +
      evalRand w p t₀ s c ≤ 1 := by
    rw [ENNReal.iSup_add]
    refine iSup_le fun t => ?_
    have hcm : evalRand w p t₀ s c ≤
        (evalRand w p (max t t₀) s).toOuterMeasure (Outcome.haltedIn E)ᶜ :=
      (absorbing_mass_mono habs (le_max_right t t₀)).trans <| by
        rw [← PMF.toOuterMeasure_apply_singleton]
        exact (evalRand w p (max t t₀) s).toOuterMeasure.mono (Set.singleton_subset_iff.mpr hc)
    exact (add_le_add (evalRand_haltedIn_mono w p s E (le_max_left t t₀)) hcm).trans_eq
      (Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal _ _)
  rw [h1] at hsum
  exact (PMF.mem_support_iff _ _).mp hmem (nonpos_iff_eq_zero.mp
    ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (by simpa using hsum)))

private theorem fault_le_nonHalted [DecidableEq ι] {w t : ℕ}
    {p : Program σ B r} {s : State ι r} :
    evalRand w p t s .fault ≤
      (evalRand w p t s).toOuterMeasure (Outcome.haltedSet ι r)ᶜ := by
  rw [PMF.toOuterMeasure_apply]
  have hmem : (Outcome.fault : Outcome ι r) ∈ (Outcome.haltedSet ι r)ᶜ := fun ⟨_, h⟩ => by cases h
  exact (Set.indicator_of_mem hmem _).symm.trans_le
    (le_tsum (f := (Outcome.haltedSet ι r)ᶜ.indicator (evalRand w p t s)) Outcome.fault)

/-- If every supported outcome has halted by step `T`, then `expectedTime` is at most `T`. -/
theorem expectedTime_le_of_halted [DecidableEq ι] {w T : ℕ} {p : Program σ B r} {s : State ι r}
    (hhalt : ∀ cfg : Outcome ι r,
      cfg ∈ (evalRand w p T s).support → ∃ addressSpaces, cfg = .halt addressSpaces) :
    expectedTime w p s ≤ T := by
  rw [expectedTime, tsum_eq_sum (s := Finset.range T)]
  · exact (Finset.sum_le_sum fun _ _ =>
      Cslib.Probability.PMF.toOuterMeasure_le_one _ _).trans_eq (by simp)
  · intro t ht
    have heq := runRand_eq_of_halted_at hhalt (Nat.le_of_not_lt (Finset.mem_range.not.mp ht))
    rw [evalRand, heq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro cfg hmem hnh
    exact hnh (hhalt cfg hmem)

/-- Reaching `.fault` with positive probability forces `expectedTime = ⊤`. -/
theorem expectedTime_eq_top_of_fault [DecidableEq ι] {w t₀ : ℕ}
    {p : Program σ B r} {s : State ι r}
    (hf : .fault ∈ (evalRand w p t₀ s).support) :
    expectedTime w p s = ⊤ := by
  have hq : evalRand w p t₀ s .fault ≠ 0 := (PMF.mem_support_iff _ _).mp hf
  refine top_unique ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hq).ge.trans ?_)
  refine (tsum_le_tsum fun k => ?_).trans
    (tsum_comp_le_tsum_of_injective (add_left_injective t₀) _)
  exact (absorbing_mass_mono (runRand_faulted w p) (Nat.le_add_left t₀ k)).trans
    fault_le_nonHalted

/-- On a fault-free execution, `expectedTime` equals the tail sum of active `.next` probability
mass. -/
theorem RandFaultFree.expectedTime_eq_tsum_next [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} (hff : RandFaultFree w p s) :
    expectedTime w p s =
      ∑' t : ℕ, (evalRand w p t s).toOuterMeasure {cfg | ∃ u, cfg = .next u} := by
  refine tsum_congr fun t => ?_
  simp only [PMF.toOuterMeasure_apply]
  refine tsum_congr fun cfg => ?_
  cases cfg with
  | next _ | halt _ => simp [Outcome.haltedSet]
  | fault =>
    have h0 : evalRand w p t s .fault = 0 :=
      not_ne_iff.mp ((PMF.mem_support_iff _ _).not.mp (hff t))
    simp [Outcome.haltedSet, h0]

/-- Translating a program along a basis simulation leaves a fault-free `T`-step randomized
execution unchanged starting from `.next s`. -/
theorem runRand_mapSimulates [DecidableEq ι] {w T : ℕ} {p : Program σ B r}
    {s : State ι r} (hff : .fault ∉ (evalRand w p T s).support) (φ : B.Simulates B') :
    runRand w (p.mapSimulates φ) T (.next s) = runRand w p T (.next s) :=
  runRand_mapInstr (Instr.mapSimulates φ)
    (fun T cfg => .fault ∉ (runRand w p T cfg).eval.support)
    (fun _ _ cfg' hP hmem hf => hP <| by
      rw [ProbComp.support_eval, runRand]
      exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨cfg', hmem, by simpa only [ProbComp.support_eval] using hf⟩)
    (fun _ s o hP hpc => by
      cases heval : o.eval w s.data with
      | none =>
        exact absurd (by simp [runRand, stepRand, step, hpc, heval, runRand_faulted]) hP
      | some _ => exact ⟨o.mapSimulates φ, rfl, Op.eval_mapSimulates_of_some φ heval⟩)
    (fun _ => rfl) (fun _ _ => rfl) rfl (fun _ _ => rfl) T (.next s) hff

/-- Translating a program along a basis simulation leaves a fault-free `T`-step outcome
distribution unchanged. -/
theorem evalRand_mapSimulates [DecidableEq ι] {w T : ℕ} {p : Program σ B r}
    {s : State ι r} (hff : .fault ∉ (evalRand w p T s).support) (φ : B.Simulates B') :
    evalRand w (p.mapSimulates φ) T s = evalRand w p T s :=
  congrArg ProbComp.eval (runRand_mapSimulates hff φ)

/-- Translating a fault-free program along a basis simulation preserves `expectedTime`. -/
theorem RandFaultFree.expectedTime_mapSimulates [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} (hff : RandFaultFree w p s) (φ : B.Simulates B') :
    expectedTime w (p.mapSimulates φ) s = expectedTime w p s :=
  tsum_congr fun t => by rw [evalRand_mapSimulates (hff t) φ]

/-- Finite expected running time implies almost-sure halting. -/
theorem almostSurelyHalts_of_expectedTime_ne_top [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {s : State ι r} (hfin : expectedTime w p s ≠ ⊤) :
    (⨆ t : ℕ, (evalRand w p t s).toOuterMeasure (Outcome.haltedSet ι r)) = 1 := by
  refine le_antisymm (iSup_le fun _ => Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
    (tsub_eq_zero_iff_le.mp <| by_contra fun hne => hfin <| top_unique ?_)
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hne]
  refine tsum_le_tsum fun t => tsub_le_iff_right.mpr ?_
  have hpart := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
    (evalRand w p t s) (Outcome.haltedSet ι r)
  rw [add_comm] at hpart
  exact hpart.ge.trans (add_le_add le_rfl (le_iSup (fun k =>
    (evalRand w p k s).toOuterMeasure (Outcome.haltedSet ι r)) t))

/-- Program `p` solves `spec` at CPU width `w` within expected time `time` when, from every bounded
address space store `s` meeting `spec.pre s`, execution has expected time at most `time s`, halts
almost surely, and emits only halting address space stores satisfying `spec.post s`. Fault freedom
follows via `Program.SolvesRandAt.faultFree`. -/
@[expose] def Program.SolvesRandAt [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (spec : ProblemSpec σ) (time : AddressSpaceStore ι → ℝ≥0∞) : Prop :=
  ∀ s, s.Bounded → spec.pre s →
    expectedTime w p (.init s) ≤ time s ∧
    (⨆ t : ℕ, (evalRand w p t (.init s)).toOuterMeasure (Outcome.haltedSet ι r)) = 1 ∧
    ∀ (t : ℕ) (fin : AddressSpaceStore ι),
      .halt fin ∈ (evalRand w p t (.init s)).support → spec.post s fin

/-- Almost-sure halting implies every execution of a `Program.SolvesRandAt` witness is fault-free,
even on inputs where `time s = ⊤`. -/
theorem Program.SolvesRandAt.faultFree [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {spec : ProblemSpec σ} {time : AddressSpaceStore ι → ℝ≥0∞}
    (h : p.SolvesRandAt w spec time) {s : AddressSpaceStore ι} (hb : s.Bounded)
    (hpre : spec.pre s) :
    RandFaultFree w p (.init s) := by
  obtain ⟨-, has, -⟩ := h s hb hpre
  intro t₀
  exact not_mem_support_of_iSup_haltedIn_eq_one
    (Outcome.haltedIn_univ ι r ▸ has) (runRand_faulted w p) fun ⟨_, _, heq⟩ => by cases heq

/-- `CPUModel` `M` solves `spec` in randomized expected time `time` if some program over its basis
and register count satisfies `Program.SolvesRandAt` at `M.wordWidth`. -/
@[expose] def CPUModel.SolvesRand [DecidableEq ι] (M : CPUModel)
    (spec : ProblemSpec σ) (time : AddressSpaceStore ι → ℝ≥0∞) : Prop :=
  ∃ p : Program σ M.basis M.regs, p.SolvesRandAt M.wordWidth spec time

/-- Every bounded address space store meeting `spec.pre` admits at least one CPU width under
`allowed`, and a single program over basis `B` and `r` registers solves `spec` in randomized
expected time `time w s` on all admitted `(w, s)` pairs. -/
@[expose] def UniformSolvesRand [DecidableEq ι] (B : Basis) (r : ℕ)
    (allowed : ℕ → AddressSpaceStore ι → Prop) (spec : ProblemSpec σ)
    (time : ℕ → AddressSpaceStore ι → ℝ≥0∞) : Prop :=
  (∀ s, s.Bounded → spec.pre s → ∃ w, allowed w s) ∧
    ∃ p : Program σ B r,
      ∀ w, p.SolvesRandAt w ⟨fun s => allowed w s ∧ spec.pre s, spec.post⟩ (time w)

/-- Certify `Program.SolvesRandAt` when every execution halts cleanly within `bound s` steps with an
address space store satisfying `spec.post s`. -/
theorem Program.SolvesRandAt.of_haltedWithin [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {spec : ProblemSpec σ} {bound : AddressSpaceStore ι → ℕ}
    (h : ∀ s, s.Bounded → spec.pre s → ∀ cfg : Outcome ι r,
      cfg ∈ (evalRand w p (bound s) (.init s)).support →
      ∃ fin, cfg = .halt fin ∧ spec.post s fin) :
    p.SolvesRandAt w spec (fun s => (bound s : ℝ≥0∞)) := by
  intro s hb hpre
  have hhalt : ∀ cfg, cfg ∈ (evalRand w p (bound s) (.init s)).support →
      ∃ fin, cfg = .halt fin := fun cfg hc =>
    let ⟨fin, hfin, _⟩ := h s hb hpre cfg hc
    ⟨fin, hfin⟩
  have htime : expectedTime w p (.init s) ≤ bound s := expectedTime_le_of_halted hhalt
  have hne : expectedTime w p (.init s) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) htime
  refine ⟨htime, almostSurelyHalts_of_expectedTime_ne_top hne, fun t fin hfin => ?_⟩
  have hat : .halt fin ∈ (evalRand w p (bound s) (.init s)).support := by
    rcases le_total t (bound s) with hle | hle
    · obtain ⟨k, hk⟩ : ∃ k, bound s = t + k := ⟨bound s - t, by omega⟩
      rw [evalRand, ProbComp.support_eval, hk, runRand_add]
      exact OracleComp.mem_supportWith_bind_iff.mpr
        ⟨.halt fin, by simpa [evalRand, ProbComp.support_eval] using hfin, by simp⟩
    · rwa [evalRand, runRand_eq_of_halted_at hhalt hle] at hfin
  obtain ⟨fin', hfin', hpost⟩ := h s hb hpre _ hat
  cases hfin'
  exact hpost

/-- Lift a deterministic `Program.SolvesAt` witness directly into `Program.SolvesRandAt` without
altering the specification or numerical time bound. -/
theorem Program.SolvesAt.toSolvesRandAt [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {spec : ProblemSpec σ} {time : AddressSpaceStore ι → ℕ}
    (h : p.SolvesAt w spec time) :
    p.SolvesRandAt w spec (fun s => (time s : ℝ≥0∞)) :=
  Program.SolvesRandAt.of_haltedWithin fun s hb hpre cfg hcfg => by
    obtain ⟨fin, hpost, hrun⟩ := runRand_eq_pure_halted_iff.mpr (h s hb hpre)
    rw [evalRand, hrun, ProbComp.eval_pure] at hcfg
    exact ⟨fin, (PMF.mem_support_pure_iff _ _).mp hcfg, hpost⟩

/-- Transport `Program.SolvesRandAt` along a basis simulation with the same spec and time bound.
-/
theorem Program.SolvesRandAt.mapSimulates [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {spec : ProblemSpec σ} {time : AddressSpaceStore ι → ℝ≥0∞}
    (h : p.SolvesRandAt w spec time) (φ : B.Simulates B') :
    (p.mapSimulates φ).SolvesRandAt w spec time := by
  intro s hb hpre
  have hff := h.faultFree hb hpre
  obtain ⟨htime, has, hpost⟩ := h s hb hpre
  exact ⟨hff.expectedTime_mapSimulates φ ▸ htime,
    (iSup_congr fun t => by rw [evalRand_mapSimulates (hff t) φ]).trans has,
    fun t fin hfin => hpost t fin (evalRand_mapSimulates (hff t) φ ▸ hfin)⟩

/-- Transport `CPUModel.SolvesRand` along a basis simulation with the same spec and time bound.
-/
theorem CPUModel.SolvesRand.mapSimulates [DecidableEq ι] {M : CPUModel}
    {spec : ProblemSpec σ} {time : AddressSpaceStore ι → ℝ≥0∞}
    (h : M.SolvesRand spec time) (φ : M.basis.Simulates B') :
    (⟨B', M.wordWidth, M.regs⟩ : CPUModel).SolvesRand spec time :=
  match h with
  | ⟨p, hp⟩ => ⟨p.mapSimulates φ, hp.mapSimulates φ⟩

/-- Transport `UniformSolvesRand` along a basis simulation with the same spec and time bound. -/
theorem UniformSolvesRand.mapSimulates [DecidableEq ι] {allowed : ℕ → AddressSpaceStore ι → Prop}
    {spec : ProblemSpec σ} {time : ℕ → AddressSpaceStore ι → ℝ≥0∞}
    (h : UniformSolvesRand B r allowed spec time) (φ : B.Simulates B') :
    UniformSolvesRand B' r allowed spec time :=
  match h with
  | ⟨hadm, p, hp⟩ => ⟨hadm, p.mapSimulates φ, fun w => (hp w).mapSimulates φ⟩

/-- Transport `Program.SolvesRandAt` along address-space-capability weakening without altering `pre`
or `post`. -/
theorem Program.SolvesRandAt.weaken [DecidableEq ι] {w : ℕ} {p : Program σ₁ B r}
    {spec : ProblemSpec σ₁} {time : AddressSpaceStore ι → ℝ≥0∞}
    (h : p.SolvesRandAt w spec time) (hσ : σ₁ ≤ σ₂) :
    (p.weaken hσ).SolvesRandAt w ⟨spec.pre, spec.post⟩ time := by
  simpa only [Program.SolvesRandAt, expectedTime, evalRand, runRand_weaken] using h

/-- Transport `CPUModel.SolvesRand` along address-space-capability weakening without altering `pre`
or `post`. -/
theorem CPUModel.SolvesRand.weaken [DecidableEq ι] {M : CPUModel}
    {spec : ProblemSpec σ₁} {time : AddressSpaceStore ι → ℝ≥0∞}
    (h : M.SolvesRand spec time) (hσ : σ₁ ≤ σ₂) :
    M.SolvesRand (⟨spec.pre, spec.post⟩ : ProblemSpec σ₂) time :=
  match h with
  | ⟨p, hp⟩ => ⟨p.weaken hσ, hp.weaken hσ⟩

/-- Transport `UniformSolvesRand` along address-space-capability weakening without altering `pre` or
`post`. -/
theorem UniformSolvesRand.weaken [DecidableEq ι] {allowed : ℕ → AddressSpaceStore ι → Prop}
    {spec : ProblemSpec σ₁} {time : ℕ → AddressSpaceStore ι → ℝ≥0∞}
    (h : UniformSolvesRand B r allowed spec time) (hσ : σ₁ ≤ σ₂) :
    UniformSolvesRand B r allowed (⟨spec.pre, spec.post⟩ : ProblemSpec σ₂) time :=
  match h with
  | ⟨hadm, p, hp⟩ => ⟨hadm, p.weaken hσ, fun w => (hp w).weaken hσ⟩

end Cslib.WordRAM.AddressSpace

end
