/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.ClockedDist
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Coupled `(c, q)` step-by-step simulation for address-space word RAMs

This module defines a universe-polymorphic, state-relational `(c, q)` step-by-step simulation
between flat `Cslib.WordRAM.AddressSpace.Program` executions, its composition operators, and its
deterministic worst-case transfer theorems. Every non-faulting, non-halting deterministic source
step (`step w₁ p₁ s₁ = .next s₁'`) is simulated by `1 ≤ k ≤ c` deterministic target steps
(`DetReach`), and every non-faulting `Instr.rand` step is simulated by a zero-bias geometric-retry
loop (`GeomExec`) whose rounds each take `1 ≤ k ≤ c` target steps (represented as a tagged finite
stopping-time tree `ReachTree`), retry with state-dependent probability `q_u ≤ q < 1`, and accept
sample `a` with probability `(1 - q_u) * μ a`. Halting source steps (`Instr.halt`) are handled
separately by `StepSim.halt_step` (a `HaltsPeak` derivation within `cHalt` steps, with no
`cHalt ≤ c` requirement) or `SubprogSim.exit_step` (`0 ≤ k ≤ cExit` deterministic steps to a
designated exit program counter, allowing `0` steps).

Only non-faulting source transitions are simulated. Requiring `1 ≤ k` on every continuing
deterministic step and every `GeomExec` round rules out vacuous stuttering and supports randomized
fault-freedom and peak-frontier transfer even for diverging source programs. The companion module
`CslibFrontier.Computability.WordRAM.AddressSpace.StepSimRand` proves the randomized safety,
peak-frontier, expected-time, limiting halting-distribution, and `Program.SolvesRandAt` transfers.

Two composition regimes close inside `StepSim`: a strict right pass (`q₂ = 0`, arbitrary `q₁ < 1`)
via `StepSim.compStrictRight`, and a single-`rand` left pass (`StepSimCore.IsSingleRand`,
arbitrary `q₂ < 1`) via `StepSim.compSingleRandLeft`. General pairs with `q₁ > 0` and `q₂ > 0`,
as well as a multi-`rand` left pass followed by `q₂ > 0`, do not close into a single `GeomExec`
because an adaptive second draw can correlate the accepted outcome with the retry count; compose
those passes by chaining the transfer theorems in this module and
`CslibFrontier.Computability.WordRAM.AddressSpace.StepSimRand` directly.

This module is original library infrastructure; it does not formalize a cited theorem.

## Main definitions

* `Cslib.WordRAM.AddressSpace.ReachExit`, `Cslib.WordRAM.AddressSpace.ReachTree`: tagged finite
  stopping-time trees of non-halting, non-faulting `stepRand` transitions within a peak bound.
* `Cslib.WordRAM.AddressSpace.GeomExec`: zero-bias `(c, q)` geometric-retry execution of a target
  `PMF` with per-round step bounds in `[1, c]`.
* `Cslib.WordRAM.AddressSpace.StepSimCore`, `Cslib.WordRAM.AddressSpace.StepSim`,
  `Cslib.WordRAM.AddressSpace.SubprogSim`, `Cslib.WordRAM.AddressSpace.WrappedSim`: relational
  `(c, q)` simulation certificates for continuing steps, halting programs, subprograms exiting to a
  fixed program counter, and programs preceded by a deterministic prologue.
* `Cslib.WordRAM.AddressSpace.StepSimCore.IsSingleRand`: predicate asserting each `Instr.rand` is
  lowered to a deterministic prefix, one `Instr.rand` of the same bound, and a deterministic
  suffix.
* `Cslib.WordRAM.AddressSpace.StepSimCore.compStrictRight`,
  `Cslib.WordRAM.AddressSpace.StepSimCore.compSingleRandLeft`,
  `Cslib.WordRAM.AddressSpace.StepSim.compStrictRight`,
  `Cslib.WordRAM.AddressSpace.StepSim.compSingleRandLeft`,
  `Cslib.WordRAM.AddressSpace.SubprogSim.compStrictRight`,
  `Cslib.WordRAM.AddressSpace.WrappedSim.compStrictRight`,
  `Cslib.WordRAM.AddressSpace.WrappedSim.compSingleRandLeft`: simulation composition operators.
* `Cslib.WordRAM.AddressSpace.SubprogSim.toStepSim`,
  `Cslib.WordRAM.AddressSpace.StepSim.toWrappedSim`: epilogue attachment and trivial-prologue
  embedding.

## Main results

* `Cslib.WordRAM.AddressSpace.ReachTree.safeWithin`,
  `Cslib.WordRAM.AddressSpace.ReachTree.expectedStepsWithin_le`,
  `Cslib.WordRAM.AddressSpace.ReachTree.le_toOuterMeasure`: discrete strong-Markov inequalities for
  `ReachTree` at arbitrary finite horizons, including branches exceeding the horizon.
* `Cslib.WordRAM.AddressSpace.GeomExec.of_strict`,
  `Cslib.WordRAM.AddressSpace.GeomExec.of_setup_teardown`,
  `Cslib.WordRAM.AddressSpace.GeomExec.of_singleRand`: constructors for strict,
  setup/teardown-wrapped, and single-`rand` geometric-retry executions.
* `Cslib.WordRAM.AddressSpace.StepSimCore.IsSingleRand.comp`: closure of `IsSingleRand` under
  composition.
* `Cslib.WordRAM.AddressSpace.StepSim.haltsPeak`,
  `Cslib.WordRAM.AddressSpace.SubprogSim.haltsPeak_cont`,
  `Cslib.WordRAM.AddressSpace.WrappedSim.haltsPeak`,
  `Cslib.WordRAM.AddressSpace.WrappedSim.solvesAt`: deterministic worst-case halting and
  `Program.SolvesAt` transfer (for arbitrary `q`, without invoking `rand_step`).
-/

public section

open scoped ENNReal
open Cslib (ProbComp)
open Cslib.Probability.PMF (bind_congr_on_support tsum_bind_mul tsum_map_mul
  tsum_mul_add_of_support tsum_mul_mono_support tsum_pure_mul)

namespace Cslib.WordRAM.AddressSpace

private theorem exists_fun_on_support {α β : Type*} (μ : PMF α) {P : α → β → Prop}
    (h : ∀ a ∈ μ.support, ∃ b, P a b) : ∃ f : α → β, ∀ a ∈ μ.support, P a (f a) := by
  classical
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  obtain ⟨b₀, _⟩ := h a₀ ha₀
  refine ⟨fun a => if ha : a ∈ μ.support then (h a ha).choose else b₀, fun a ha => ?_⟩
  simpa only [dite_eq_left ha] using (h a ha).choose_spec

section HaltsPeakHelpers

variable {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}
  {w : ℕ} {p : Program σ B r}

private theorem haltsPeak_and {s : State ι r} {T : ℕ}
    {post₁ post₂ : AddressSpaceStore ι → (ι → ℕ) → Prop}
    (h₁ : HaltsPeak w p s post₁ T) (h₂ : HaltsPeak w p s post₂ T) :
    HaltsPeak w p s (fun fin q => post₁ fin q ∧ post₂ fin q) T := by
  induction T generalizing s post₁ post₂ with
  | zero => cases h₁
  | succ T ih =>
    rcases h₁.step_cases with ⟨hh₁, hp₁⟩ | ⟨s₁, hs₁, hr₁⟩ <;>
      rcases h₂.step_cases with ⟨hh₂, hp₂⟩ | ⟨s₂, hs₂, hr₂⟩
    · exact .halt (step_eq_halt_iff.mp hh₁).1 ⟨hp₁, hp₂⟩
    · simp [hh₁] at hs₂
    · simp [hs₁] at hh₂
    · obtain rfl := Outcome.next.inj (hs₁.symm.trans hs₂)
      obtain ⟨pk_sub, hlo, _, hhi, hgo⟩ :=
        (DetReach.step (pk := frontierOf s ⊔ frontierOf s₁) le_sup_left hs₁
          (.refl le_sup_right)).haltsPeak
      refine (hgo (ih hr₁ hr₂).le_peak).mono (fun _ _ ⟨q', ⟨hp, hq'⟩, heq⟩ => ?_) (by omega)
      have hpk : pk_sub ⊔ q' = frontierOf s ⊔ q' :=
        le_antisymm (sup_le (hhi.trans (sup_le le_sup_left
          ((show frontierOf s₁ ≤ q' from fun t => (hq' t).1).trans le_sup_right)))
          le_sup_right) (sup_le_sup_right hlo q')
      exact heq ▸ hpk ▸ hp

private theorem haltsPeak_exists_detReach {s : State ι r} {T : ℕ}
    {post : AddressSpaceStore ι → (ι → ℕ) → Prop} (h : HaltsPeak w p s post (T + 1)) :
    ∃ s' fin q k, k ≤ T ∧ DetReach w p q s s' k ∧ step w p s' = .halt fin ∧ post fin q := by
  induction T generalizing s post with
  | zero =>
    rcases h.step_cases with ⟨hh, hp⟩ | ⟨_, _, hrest⟩
    · exact ⟨s, _, frontierOf s, 0, le_rfl, .refl le_rfl, hh, hp⟩
    · cases hrest
  | succ T ih =>
    rcases h.step_cases with ⟨hh, hp⟩ | ⟨s₁, hs, hrest⟩
    · exact ⟨s, _, frontierOf s, 0, Nat.zero_le _, .refl le_rfl, hh, hp⟩
    · obtain ⟨s', fin, q, k, hk, hdr, hh, hp⟩ := ih hrest
      exact ⟨s', fin, frontierOf s ⊔ q, k + 1, Nat.succ_le_succ hk,
        .step le_sup_left hs (hdr.mono_peak le_sup_right), hh, hp⟩

end HaltsPeakHelpers

/-! ## Tagged stopping-time trees `ReachTree` -/

/-- Tagged stopping outcome of a `ReachTree`: a branch label, the reached machine state, and the
exact number of executed `stepRand` transitions. -/
@[ext]
structure ReachExit (ι : Type*) (r : ℕ) (β : Type*) where
  /-- Caller-chosen label distinguishing exit branches. -/
  tag : β
  /-- Non-halting, non-faulting machine state reached when stopping. -/
  state : State ι r
  /-- Exact number of `stepRand` transitions executed to reach `state`. -/
  steps : ℕ

/-- Finite stopping-time tree of non-halting, non-faulting `stepRand` transitions from `s` staying
pointwise within `pk`, yielding a joint law `γ` over tagged exit states and exact step counts. -/
inductive ReachTree {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}
    (w : ℕ) (p : Program σ B r) (pk : ι → ℕ) {β : Type*} :
    State ι r → PMF (ReachExit ι r β) → Prop where
  /-- Stop immediately at `s` with tag `b` and `0` steps. -/
  | stop {s : State ι r} (b : β) :
      frontierOf s ≤ pk → ReachTree w p pk s (PMF.pure ⟨b, s, 0⟩)
  /-- Take one non-halting, non-faulting `stepRand` step and continue with `κ` on each supported
  successor state, incrementing every continuation step count by `1`. -/
  | step {s : State ι r} {κ : Outcome ι r → PMF (ReachExit ι r β)} :
      frontierOf s ≤ pk →
      (∀ cfg ∈ (stepRand w p (.next s)).eval.support, ∃ s', cfg = .next s') →
      (∀ s', Outcome.next s' ∈ (stepRand w p (.next s)).eval.support →
        ReachTree w p pk s' (κ (.next s'))) →
      ReachTree w p pk s
        ((stepRand w p (.next s)).eval.bind fun cfg =>
          (κ cfg).map fun z => ⟨z.tag, z.state, z.steps + 1⟩)

section ReachTree

variable {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}
  {w : ℕ} {p : Program σ B r} {pk pk' : ι → ℕ}

/-- The starting state of a `ReachTree` satisfies its pointwise peak-frontier bound. -/
theorem ReachTree.frontier_le_start {β : Type*} {s : State ι r}
    {γ : PMF (ReachExit ι r β)} (h : ReachTree w p pk s γ) : frontierOf s ≤ pk := by
  cases h with
  | stop _ hfr | step hfr _ _ => exact hfr

private theorem ReachTree.frontier_le_of_mem_support {β : Type*} {s : State ι r}
    {γ : PMF (ReachExit ι r β)} (h : ReachTree w p pk s γ) :
    ∀ z ∈ γ.support, frontierOf z.state ≤ pk := by
  induction h with
  | stop _ hfr =>
    intro z hz
    rw [PMF.mem_support_pure_iff] at hz
    exact hz ▸ hfr
  | step _ hnext _ ih =>
    intro z hz
    supp_cases hz with ⟨cfg, hcfg, y, hy, rfl⟩
    obtain ⟨s', rfl⟩ := hnext cfg hcfg
    exact ih s' hcfg y hy

/-- Enlarge the pointwise peak-frontier bound of a `ReachTree`. -/
theorem ReachTree.mono_peak {β : Type*} {s : State ι r} {γ : PMF (ReachExit ι r β)}
    (h : ReachTree w p pk s γ) (hpk : pk ≤ pk') : ReachTree w p pk' s γ := by
  induction h with
  | stop b hfr => exact .stop b (hfr.trans hpk)
  | step hfr hnext _ ih => exact .step (hfr.trans hpk) hnext ih

/-- Sequence a `ReachTree` with a continuation `ReachTree` at every supported tagged exit, adding
the first stage's step count to the continuation's step count. -/
theorem ReachTree.bind {β₁ β₂ : Type*} {s : State ι r} {γ : PMF (ReachExit ι r β₁)}
    {κ : ReachExit ι r β₁ → PMF (ReachExit ι r β₂)}
    (h : ReachTree w p pk s γ)
    (hκ : ∀ z ∈ γ.support, ReachTree w p pk z.state (κ z)) :
    ReachTree w p pk s
      (γ.bind fun z => (κ z).map fun y => ⟨y.tag, y.state, z.steps + y.steps⟩) := by
  induction h generalizing κ with
  | @stop s b _ =>
    rw [PMF.pure_bind]
    simp only [Nat.zero_add]
    exact (PMF.map_id (κ ⟨b, s, 0⟩)).symm ▸ hκ ⟨b, s, 0⟩ (by simp)
  | @step s κ₀ hfr hnext _ ih =>
    let κ' : Outcome ι r → PMF (ReachExit ι r β₂) := fun cfg =>
      (κ₀ cfg).bind fun z =>
        (κ ⟨z.tag, z.state, z.steps + 1⟩).map fun y => ⟨y.tag, y.state, z.steps + y.steps⟩
    have hrt := ReachTree.step (κ := κ') hfr hnext fun s' hs' =>
      ih s' hs' fun z hz => hκ ⟨z.tag, z.state, z.steps + 1⟩ (by
        simp only [supp_norm]
        exact ⟨Outcome.next s', hs', z, hz, rfl⟩)
    convert hrt using 1
    simp only [κ', pmf_norm, Nat.succ_add, Nat.add_succ]

/-- Relabel the exit tags of a `ReachTree` without changing states or step counts. -/
theorem ReachTree.mapTag {β₁ β₂ : Type*} {s : State ι r} {γ : PMF (ReachExit ι r β₁)}
    (f : β₁ → β₂) (h : ReachTree w p pk s γ) :
    ReachTree w p pk s (γ.map fun z => ⟨f z.tag, z.state, z.steps⟩) := by
  have hb := h.bind (κ := fun z => PMF.pure ⟨f z.tag, z.state, 0⟩) fun z hz =>
    .stop (f z.tag) (h.frontier_le_of_mem_support z hz)
  simpa only [PMF.map, Function.comp_def, PMF.pure_bind, Nat.add_zero] using hb

/-- Embed a deterministic `DetReach` trace as a point-mass `ReachTree` carrying tag `b`. -/
theorem ReachTree.of_detReach {β : Type*} {s s' : State ι r} {k : ℕ}
    (b : β) (h : DetReach w p pk s s' k) :
    ReachTree w p pk s (PMF.pure ⟨b, s', k⟩) := by
  induction h with
  | refl hfr => exact .stop b hfr
  | @step s s₁ s' k hfr hs _ ih =>
    have hsr : (stepRand w p (.next s)).eval = PMF.pure (.next s₁) := by
      rw [stepRand_of_step_ne_fault hs (by simp), ProbComp.eval_pure]
    have hrt := ReachTree.step (w := w) (p := p)
      (κ := fun _ => PMF.pure (⟨b, s', k⟩ : ReachExit ι r β)) hfr
      (fun cfg hcfg => ⟨s₁, by simpa [hsr] using hcfg⟩)
      (fun u hu => (show u = s₁ by simpa [hsr] using hu) ▸ ih)
    simpa only [hsr, PMF.pure_bind, PMF.pure_map] using hrt

/-- Prepend a deterministic `DetReach` trace of length `k` to a `ReachTree`, adding `k` to every
exit's step count. -/
theorem ReachTree.prepend_detReach {β : Type*} {s s' : State ι r} {k : ℕ}
    {γ : PMF (ReachExit ι r β)} (hdr : DetReach w p pk s s' k) (h : ReachTree w p pk s' γ) :
    ReachTree w p pk s (γ.map fun y => ⟨y.tag, y.state, k + y.steps⟩) := by
  have hb := (ReachTree.of_detReach () hdr).bind (κ := fun _ => γ) fun z hz => by
    rw [PMF.mem_support_pure_iff] at hz
    exact hz ▸ h
  simpa only [PMF.pure_bind] using hb

/-- A single non-faulting `Instr.rand` step forms a `1`-step `ReachTree` tagged by the drawn
`Fin (s.data.regs src + 1)` value. -/
theorem ReachTree.of_rand {s : State ι r} {dst src : Fin r}
    (hfr : frontierOf s ≤ pk) (hpc : p[s.pc]? = some (.rand dst src))
    (hfit : Fits w (s.data.regs src)) :
    ReachTree w p pk s
      ((ProbComp.unifFin (s.data.regs src)).eval.map fun j =>
        ⟨j, ⟨s.pc + 1, s.data.set dst j.val⟩, 1⟩) := by
  let κ : Outcome ι r → PMF (ReachExit ι r (Fin (s.data.regs src + 1))) := fun cfg =>
    match cfg with
    | .next s' =>
      if h : s'.data.regs dst < s.data.regs src + 1 then
        PMF.pure ⟨⟨s'.data.regs dst, h⟩, s', 0⟩
      else PMF.pure ⟨0, s', 0⟩
    | _ => PMF.pure ⟨0, s, 0⟩
  have hsr : (stepRand w p (.next s)).eval =
      (ProbComp.unifFin (s.data.regs src)).eval.map fun j =>
        .next ⟨s.pc + 1, s.data.set dst j.val⟩ :=
    eval_stepRand_rand (pc := s.pc) (x := s.data) hpc hfit
  have hκ (j : Fin (s.data.regs src + 1)) :
      κ (.next ⟨s.pc + 1, s.data.set dst j.val⟩) =
        PMF.pure ⟨j, ⟨s.pc + 1, s.data.set dst j.val⟩, 0⟩ := by
    dsimp only [κ, Data.set]
    simp only [Function.update_self, dite_eq_left j.isLt]
  have hrt := ReachTree.step (κ := κ) hfr
    (fun cfg hcfg => by
      obtain ⟨j, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp (hsr ▸ hcfg)
      exact ⟨_, rfl⟩)
    (fun s' hs' => by
      obtain ⟨j, _, hj⟩ := (PMF.mem_support_map_iff _ _ _).mp (hsr ▸ hs')
      cases hj
      exact hκ j ▸ .stop j hfr)
  convert hrt using 1
  rw [hsr, PMF.bind_map]
  simp only [PMF.map, Function.comp_def, hκ, PMF.pure_bind, Nat.zero_add]

/-- Discrete strong-Markov safety transfer for `ReachTree` at any horizon `N`, including branches
with `z.steps > N`. -/
theorem ReachTree.safeWithin {β : Type*} {s : State ι r} {γ : PMF (ReachExit ι r β)}
    (h : ReachTree w p pk s γ) {N : ℕ}
    (hcont : ∀ z ∈ γ.support, z.steps ≤ N → SafeWithin w p z.state pk (N - z.steps)) :
    SafeWithin w p s pk N := by
  induction h generalizing N with
  | stop b _ => simpa using hcont ⟨b, _, 0⟩ (by simp) (Nat.zero_le N)
  | step hfr hnext _ ih =>
    rintro (_ | t) ht cfg hcfg
    · exact (by simpa [evalRand, runRand] using hcfg : cfg = .next _) ▸ hfr
    · cases N with
      | zero => omega
      | succ N =>
        rw [evalRand, runRand, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hcfg
        obtain ⟨cfg', hcfg', hrest⟩ := hcfg
        obtain ⟨s', rfl⟩ := hnext cfg' hcfg'
        refine ih s' hcfg' (fun z hz hle => ?_) t (Nat.le_of_succ_le_succ ht) cfg hrest
        simpa only [Nat.add_sub_add_right] using hcont ⟨z.tag, z.state, z.steps + 1⟩ (by
          simp only [supp_norm]
          exact ⟨Outcome.next s', hcfg', z, hz, rfl⟩)
          (Nat.succ_le_succ hle)

/-- Discrete strong-Markov expected-step upper bound for `ReachTree` at any horizon `N`. -/
theorem ReachTree.expectedStepsWithin_le {β : Type*} {s : State ι r}
    {γ : PMF (ReachExit ι r β)} (h : ReachTree w p pk s γ) (N : ℕ) :
    expectedStepsWithin w p N (.next s) ≤
      ∑' z, γ z * ((z.steps : ℝ≥0∞) + expectedStepsWithin w p (N - z.steps) (.next z.state)) := by
  induction h generalizing N with
  | stop _ _ => simp
  | @step s κ _ hnext _ ih =>
    cases N with
    | zero => simp
    | succ N =>
      rw [expectedStepsWithin_next_succ, tsum_bind_mul,
        ← tsum_mul_add_of_support (stepRand w p (.next s)).eval (g := fun _ => 1)
          (fun _ _ => rfl)]
      refine tsum_mul_mono_support _ fun cfg hcfg => ?_
      obtain ⟨s', rfl⟩ := hnext cfg hcfg
      rw [tsum_map_mul]
      simp_rw [Nat.add_sub_add_right, Nat.cast_add, Nat.cast_one,
        add_comm (_ : ℝ≥0∞) 1, add_assoc]
      rw [tsum_mul_add_of_support (κ (.next s')) (g := fun _ => 1) fun _ _ => rfl]
      exact add_le_add le_rfl (ih s' hcfg N)

/-- Discrete strong-Markov lower bound on `N`-step event probability across a `ReachTree`. -/
theorem ReachTree.le_toOuterMeasure {β : Type*} {s : State ι r} {γ : PMF (ReachExit ι r β)}
    (h : ReachTree w p pk s γ) (N : ℕ) (E : Set (Outcome ι r)) :
    (∑' z, γ z *
        if z.steps ≤ N then (evalRand w p (N - z.steps) z.state).toOuterMeasure E else 0) ≤
      (evalRand w p N s).toOuterMeasure E := by
  induction h generalizing N with
  | stop _ _ =>
    rw [tsum_pure_mul]
    simp
  | step _ hnext _ ih =>
    cases N with
    | zero =>
      rw [tsum_bind_mul]
      simp_rw [tsum_map_mul]
      simp
    | succ N =>
      rw [evalRand, runRand, ProbComp.eval_bind, PMF.toOuterMeasure_bind_apply, tsum_bind_mul]
      refine tsum_mul_mono_support _ fun cfg hcfg => ?_
      obtain ⟨s', rfl⟩ := hnext cfg hcfg
      rw [tsum_map_mul]
      simpa only [Nat.add_le_add_iff_right, Nat.add_sub_add_right, evalRand] using ih s' hcfg N

end ReachTree

/-! ## Zero-bias geometric-retry execution `GeomExec` -/

/-- Zero-bias `(c, q)` geometric-retry execution of `μ : PMF α` from `s` within peak profile `pk`.
There is a loop invariant `I` holding at `s` such that from every `u` with `I u`, one round runs a
`ReachTree` of `1 ≤ k ≤ c` steps within `pk`, retries into `I` (tag `none`) with probability
`q_u ≤ q`, and accepts `a` into `post a` (tag `some a`) with probability `(1 - q_u) * μ a`. The
strict bound `q < 1` is imposed externally (for example by `StepSimCore.q_lt_one`); when `q ≥ 1`,
`GeomExec` admits trivial non-terminating retries with `q_u = 1`. -/
@[expose] def GeomExec {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}
    (w : ℕ) (p : Program σ B r) (s : State ι r) (pk : ι → ℕ) (c : ℕ) (q : ℝ≥0∞)
    {α : Type*} (μ : PMF α) (post : α → State ι r → Prop) : Prop :=
  ∃ I : State ι r → Prop, I s ∧ ∀ u, I u →
    ∃ (q_u : ℝ≥0∞) (γ : PMF (ReachExit ι r (Option α))),
      q_u ≤ q ∧ ReachTree w p pk u γ ∧
      (∀ z ∈ γ.support, 1 ≤ z.steps ∧ z.steps ≤ c ∧
        match z.tag with
        | none => I z.state
        | some a => post a z.state) ∧
      (γ.map ReachExit.tag) none = q_u ∧
      ∀ a, (γ.map ReachExit.tag) (some a) = (1 - q_u) * μ a

section GeomExec

variable {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}
  {w : ℕ} {p : Program σ B r} {α : Type*}

/-- Enlarge the pointwise peak-frontier bound of a `GeomExec`. -/
theorem GeomExec.mono_peak {s : State ι r} {pk pk' : ι → ℕ} {c : ℕ} {q : ℝ≥0∞}
    {μ : PMF α} {post : α → State ι r → Prop}
    (h : GeomExec w p s pk c q μ post) (hpk : pk ≤ pk') :
    GeomExec w p s pk' c q μ post := by
  obtain ⟨I, hs, hround⟩ := h
  refine ⟨I, hs, fun u hu => ?_⟩
  obtain ⟨q_u, γ, hqu, hrt, hsupp, hnone, hsome⟩ := hround u hu
  exact ⟨q_u, γ, hqu, hrt.mono_peak hpk, hsupp, hnone, hsome⟩

/-- Relax the per-round step bound, retry probability bound, and postcondition of a `GeomExec`. -/
theorem GeomExec.mono {s : State ι r} {pk : ι → ℕ} {c c' : ℕ} {q q' : ℝ≥0∞}
    {μ : PMF α} {post post' : α → State ι r → Prop}
    (h : GeomExec w p s pk c q μ post) (hc : c ≤ c') (hq : q ≤ q')
    (hpost : ∀ a v, post a v → post' a v) :
    GeomExec w p s pk c' q' μ post' := by
  obtain ⟨I, hs, hround⟩ := h
  refine ⟨I, hs, fun u hu => ?_⟩
  obtain ⟨q_u, γ, hqu, hrt, hsupp, hnone, hsome⟩ := hround u hu
  refine ⟨q_u, γ, hqu.trans hq, hrt, fun z hz => ?_, hnone, hsome⟩
  obtain ⟨h1, h2, h3⟩ := hsupp z hz
  refine ⟨h1, h2.trans hc, ?_⟩
  cases ht : z.tag with
  | none => simpa [ht] using h3
  | some a => exact hpost a z.state (by simpa [ht] using h3)

/-- Build a strict (`q = 0`) `GeomExec` from one tagged `ReachTree` taking `1 ≤ k ≤ c` steps. -/
theorem GeomExec.of_strict {s : State ι r} {pk : ι → ℕ} {c : ℕ} {μ : PMF α}
    {post : α → State ι r → Prop} {γ : PMF (ReachExit ι r α)}
    (hrt : ReachTree w p pk s γ) (hmap : γ.map ReachExit.tag = μ)
    (hsupp : ∀ z ∈ γ.support, 1 ≤ z.steps ∧ z.steps ≤ c ∧ post z.tag z.state) :
    GeomExec w p s pk c 0 μ post := by
  refine ⟨fun u => u = s, rfl, fun u hu => ?_⟩
  subst hu
  have htag : (γ.map fun z => (⟨some z.tag, z.state, z.steps⟩ : ReachExit ι r (Option α))).map
      ReachExit.tag = μ.map some := by
    rw [← hmap, PMF.map_comp, PMF.map_comp]
    rfl
  refine ⟨0, _, le_rfl, hrt.mapTag some, fun z hz => ?_, ?_, fun a => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact hsupp y hy
  · rw [htag, PMF.map_apply]
    simp
  · rw [htag, PMF.map_apply, tsub_zero, one_mul, tsum_eq_single a (fun b hb => by simp [hb.symm])]
    simp

private theorem GeomExec.exists_reachTree_of_zero {s : State ι r} {pk : ι → ℕ} {c : ℕ}
    {μ : PMF α} {post : α → State ι r → Prop} (h : GeomExec w p s pk c 0 μ post) :
    ∃ γ : PMF (ReachExit ι r α),
      ReachTree w p pk s γ ∧ γ.map ReachExit.tag = μ ∧
      ∀ z ∈ γ.support, 1 ≤ z.steps ∧ z.steps ≤ c ∧ post z.tag z.state := by
  obtain ⟨_, hs, hround⟩ := h
  obtain ⟨q_u, γ, hqu, hrt, hsupp, hnone, hsome⟩ := hround s hs
  have hq0 : q_u = 0 := nonpos_iff_eq_zero.mp hqu
  subst hq0
  obtain ⟨a₀, _⟩ := μ.support_nonempty
  have hnot_none : ∀ z ∈ γ.support, z.tag ≠ none := fun z hz ht =>
    (PMF.mem_support_iff _ _).mp
      ((PMF.mem_support_map_iff ReachExit.tag γ none).mpr ⟨z, hz, ht⟩) hnone
  refine ⟨_, hrt.mapTag (·.getD a₀), ?_, fun z hz => ?_⟩
  · ext a
    have hcomp : (γ.map fun z =>
          (⟨z.tag.getD a₀, z.state, z.steps⟩ : ReachExit ι r α)).map ReachExit.tag =
        (γ.map ReachExit.tag).map (·.getD a₀) := by
      rw [PMF.map_comp, PMF.map_comp]
      rfl
    rw [hcomp, PMF.map_apply, Cslib.Probability.tsum_option_eq, hnone, ite_self, zero_add]
    rw [tsum_eq_single a (fun b hb => by simp [hb.symm])]
    simpa using hsome a
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    obtain ⟨h1, h2, h3⟩ := hsupp y hy
    cases ht : y.tag with
    | none => exact (hnot_none y hy ht).elim
    | some a => exact ⟨h1, h2, by simpa [ht] using h3⟩

/-- Wrap a `GeomExec` with a deterministic setup trace of `k_pre` steps and a deterministic
per-outcome teardown of at most `c_post` steps, without requiring the loop invariant and `mid` to
be disjoint. -/
theorem GeomExec.of_setup_teardown {s u₀ : State ι r} {pk : ι → ℕ}
    {k_pre c_try c_post c : ℕ} {q : ℝ≥0∞} {μ : PMF α}
    {mid post : α → State ι r → Prop}
    (hpre : DetReach w p pk s u₀ k_pre)
    (hloop : GeomExec w p u₀ pk c_try q μ mid)
    (hpost : ∀ a v, mid a v →
      ∃ v' k_post, k_post ≤ c_post ∧ DetReach w p pk v v' k_post ∧ post a v')
    (hc : k_pre + c_try + c_post ≤ c) :
    GeomExec w p s pk c q μ post := by
  obtain ⟨I₀, hu₀, hround⟩ := hloop
  refine ⟨fun u => u = s ∨ I₀ u, Or.inl rfl, fun u hu => ?_⟩
  obtain ⟨u', k, hk, hdr, hu'⟩ :
      ∃ u' k, k ≤ k_pre ∧ DetReach w p pk u u' k ∧ I₀ u' := by
    rcases hu with rfl | hu
    · exact ⟨u₀, k_pre, le_rfl, hpre, hu₀⟩
    · obtain ⟨_, _, _, hrt, _, _, _⟩ := hround u hu
      exact ⟨u, 0, Nat.zero_le _, .refl hrt.frontier_le_start, hu⟩
  obtain ⟨q_u, γ₀, hqu, hrt, hsupp, hnone, hsome⟩ := hround u' hu'
  obtain ⟨f, hf⟩ := exists_fun_on_support γ₀
    (P := fun z (vk : State ι r × ℕ) =>
      vk.2 ≤ c_post ∧ DetReach w p pk z.state vk.1 vk.2 ∧
        match z.tag with | none => vk.1 = s ∨ I₀ vk.1 | some a => post a vk.1)
    fun z hz => by
      obtain ⟨_, _, htag⟩ := hsupp z hz
      cases ht : z.tag with
      | none =>
        exact ⟨(z.state, 0), Nat.zero_le _, .refl (hrt.frontier_le_of_mem_support z hz),
          Or.inr (by simpa [ht] using htag)⟩
      | some a =>
        obtain ⟨v', kp, hkp, hdr', hp⟩ := hpost a z.state (by simpa [ht] using htag)
        exact ⟨(v', kp), hkp, hdr', hp⟩
  have hrt₁ := (hrt.bind (κ := fun z => PMF.pure ⟨z.tag, (f z).1, (f z).2⟩) fun z hz =>
    .of_detReach z.tag (hf z hz).2.1).prepend_detReach hdr
  have hmap : ((γ₀.bind fun z =>
        (PMF.pure (ReachExit.mk z.tag (f z).1 (f z).2)).map fun y =>
          ReachExit.mk y.tag y.state (z.steps + y.steps)).map fun y =>
        ReachExit.mk y.tag y.state (k + y.steps)).map ReachExit.tag = γ₀.map ReachExit.tag := by
    simp only [pmf_norm]
    rfl
  refine ⟨q_u, _, hqu, hrt₁, fun z' hz' => ?_, hmap ▸ hnone, fun a => hmap ▸ hsome a⟩
  supp_cases hz' with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨h1, h2, _⟩ := hsupp z hz
  obtain ⟨hfk, _, hft⟩ := hf z hz
  dsimp only
  exact ⟨by omega, by omega, hft⟩

/-- Build a strict (`q = 0`) `GeomExec` for a deterministic prefix, one `Instr.rand` of bound `b`,
and a deterministic outcome-dependent suffix fitting in `c` total steps. -/
theorem GeomExec.of_singleRand {s s_a : State ι r} {pk : ι → ℕ} {k_a c b : ℕ}
    {dst src : Fin r} {post : Fin (b + 1) → State ι r → Prop}
    (hpre : DetReach w p pk s s_a k_a)
    (hpc : p[s_a.pc]? = some (.rand dst src))
    (hbound : s_a.data.regs src = b)
    (hfit : Fits w (s_a.data.regs src))
    (hpost : ∀ j : Fin (b + 1), ∃ s' k_b, k_a + 1 + k_b ≤ c ∧
      DetReach w p pk ⟨s_a.pc + 1, s_a.data.set dst j.val⟩ s' k_b ∧ post j s') :
    GeomExec w p s pk c 0 (ProbComp.unifFin b).eval post := by
  subst hbound
  obtain ⟨_, _, hk0, _, _⟩ := hpost 0
  have hmid : GeomExec w p s_a pk 1 0 (ProbComp.unifFin (s_a.data.regs src)).eval
      (fun j v => v = ⟨s_a.pc + 1, s_a.data.set dst j.val⟩) := by
    refine GeomExec.of_strict (ReachTree.of_rand hpre.frontier_le_end hpc hfit) ?_ fun z hz => ?_
    · rw [PMF.map_comp]
      exact PMF.map_id _
    · obtain ⟨j, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      exact ⟨le_rfl, le_rfl, rfl⟩
  refine GeomExec.of_setup_teardown (c_post := c - (k_a + 1)) hpre hmid
    (fun j v hv => ?_) (by omega)
  subst hv
  obtain ⟨s', k_b, hkb, hdr, hp⟩ := hpost j
  exact ⟨s', k_b, by omega, hdr, hp⟩

end GeomExec

/-! ## Simulation structures: `StepSimCore`, `StepSim`, `SubprogSim`, `WrappedSim` -/

/-- Core `(c, q)` step-by-step simulation of non-faulting, non-halting transitions from `p₁` at
width `w₁` to `p₂` at width `w₂`. -/
structure StepSimCore {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ : ℕ}
    (w₁ w₂ : ℕ) (p₁ : Program σ₁ B₁ r₁) (p₂ : Program σ₂ B₂ r₂) where
  /-- State-level simulation relation (allowing multiple target program counters per source PC). -/
  Rel : State ι₁ r₁ → State ι₂ r₂ → Prop
  /-- Admissible source peak-frontier profiles (typically target headroom conditions). -/
  peakOk : (ι₁ → ℕ) → Prop
  /-- `peakOk` is downward-closed under the pointwise order. -/
  peakOk_anti : ∀ {f g}, f ≤ g → peakOk g → peakOk f
  /-- Map from source peak-frontier profiles to target peak-frontier bounds. -/
  peakMap : (ι₁ → ℕ) → (ι₂ → ℕ)
  /-- `peakMap` is pointwise monotone. -/
  peakMap_mono : Monotone peakMap
  /-- Per-step (and per-retry-round) worst-case target step-count bound. -/
  c : ℕ
  /-- Every simulated step and retry round takes at least one target step, so `1 ≤ c`. -/
  c_pos : 1 ≤ c
  /-- Uniform upper bound on the per-round retry probability of simulated `Instr.rand` steps. -/
  q : ℝ≥0∞
  /-- Strict sub-unit retry bound ensuring almost-sure termination (and finite expected rounds) of
  each geometric-retry loop. -/
  q_lt_one : q < 1
  /-- Related states obey the mapped frontier bound. -/
  frontier_le : ∀ {s₁ s₂}, Rel s₁ s₂ → frontierOf s₂ ≤ peakMap (frontierOf s₁)
  /-- Every continuing deterministic source step is simulated by `1 ≤ k ≤ c` target steps. -/
  det_step : ∀ {s₁ s₁' s₂}, Rel s₁ s₂ → step w₁ p₁ s₁ = .next s₁' →
    peakOk (frontierOf s₁ ⊔ frontierOf s₁') →
    ∃ s₂' k, 1 ≤ k ∧ k ≤ c ∧
      DetReach w₂ p₂ (peakMap (frontierOf s₁ ⊔ frontierOf s₁')) s₂ s₂' k ∧ Rel s₁' s₂'
  /-- Every non-faulting `Instr.rand` step is simulated by a zero-bias `(c, q)` `GeomExec`. -/
  rand_step : ∀ {s₁ s₂ dst src}, Rel s₁ s₂ →
    p₁[s₁.pc]? = some (.rand dst src) → Fits w₁ (s₁.data.regs src) →
    peakOk (frontierOf s₁) →
    GeomExec w₂ p₂ s₂ (peakMap (frontierOf s₁)) c q
      (ProbComp.unifFin (s₁.data.regs src)).eval
      (fun j s₂' => Rel ⟨s₁.pc + 1, s₁.data.set dst j.val⟩ s₂')

/-- Whole-program `(c, q)` step-by-step simulation sending halting source steps to halting target
traces of at most `cHalt` steps. -/
structure StepSim {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ : ℕ}
    (w₁ w₂ : ℕ) (p₁ : Program σ₁ B₁ r₁) (p₂ : Program σ₂ B₂ r₂)
    extends StepSimCore w₁ w₂ p₁ p₂ where
  /-- Upper bound on target steps used to simulate a source `halt` (including any epilogue and the
  target `halt` itself). -/
  cHalt : ℕ
  /-- Relation between final source and target address space stores upon halting. -/
  ExitRel : AddressSpaceStore ι₁ → AddressSpaceStore ι₂ → Prop
  /-- Every halting source step is simulated by a `HaltsPeak` derivation within `cHalt` steps. -/
  halt_step : ∀ {s₁ s₂ fin₁}, Rel s₁ s₂ → step w₁ p₁ s₁ = .halt fin₁ →
    peakOk (frontierOf s₁) →
    ∃ fin₂, HaltsPeak w₂ p₂ s₂ (fun fin' q => fin' = fin₂ ∧ q ≤ peakMap (frontierOf s₁)) cHalt ∧
      ExitRel fin₁ fin₂

/-- Subprogram `(c, q)` step-by-step simulation sending halting source steps to target states at a
designated continuation program counter `exitPc` in `0 ≤ k ≤ cExit` steps. -/
structure SubprogSim {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ : ℕ}
    (w₁ w₂ : ℕ) (p₁ : Program σ₁ B₁ r₁) (p₂ : Program σ₂ B₂ r₂) (exitPc : ℕ)
    extends StepSimCore w₁ w₂ p₁ p₂ where
  /-- Upper bound on target steps used to reach `exitPc` when the source halts (`0` is allowed). -/
  cExit : ℕ
  /-- Relation between final source and target machine data at `exitPc`. -/
  ExitRel : Data ι₁ r₁ → Data ι₂ r₂ → Prop
  /-- Every halting source step reaches `exitPc` in at most `cExit` deterministic target steps. -/
  exit_step : ∀ {s₁ s₂ fin₁}, Rel s₁ s₂ → step w₁ p₁ s₁ = .halt fin₁ →
    peakOk (frontierOf s₁) →
    ∃ y₂ k, k ≤ cExit ∧
      DetReach w₂ p₂ (peakMap (frontierOf s₁)) s₂ ⟨exitPc, y₂⟩ k ∧ ExitRel s₁.data y₂

/-- Whole-call `(c, q)` simulation preceded by a deterministic target prologue from `s₂₀` of at most
`cPre` steps and independent peak-frontier bound `pkPre`. -/
structure WrappedSim {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ : ℕ}
    (w₁ w₂ : ℕ) (p₁ : Program σ₁ B₁ r₁) (p₂ : Program σ₂ B₂ r₂)
    (s₁ : State ι₁ r₁) (s₂₀ : State ι₂ r₂) where
  /-- Underlying step-by-step simulation entered after the prologue. -/
  sim : StepSim w₁ w₂ p₁ p₂
  /-- Upper bound on deterministic prologue steps. -/
  cPre : ℕ
  /-- Peak-frontier bound during the prologue (may exceed `sim.peakMap`). -/
  pkPre : ι₂ → ℕ
  /-- Deterministic prologue establishing `sim.Rel s₁ s₂` within `cPre` steps and `pkPre`. -/
  prologue : ∃ s₂ k, k ≤ cPre ∧ DetReach w₂ p₂ pkPre s₂₀ s₂ k ∧ sim.Rel s₁ s₂

section SimBasics

variable {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
  {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ : ℕ}
  {w₁ w₂ : ℕ} {p₁ : Program σ₁ B₁ r₁} {p₂ : Program σ₂ B₂ r₂}

/-- Every non-faulting source `Instr.rand` is simulated by a deterministic prefix, a single target
`Instr.rand` with the identical bound, and a deterministic outcome-dependent suffix, all within
`S.c` total steps. -/
@[expose] def StepSimCore.IsSingleRand (S : StepSimCore w₁ w₂ p₁ p₂) : Prop :=
  ∀ {s₁ s₂ dst src}, S.Rel s₁ s₂ →
    p₁[s₁.pc]? = some (.rand dst src) → Fits w₁ (s₁.data.regs src) →
    S.peakOk (frontierOf s₁) →
    ∃ s₂_a k_a dst' src',
      DetReach w₂ p₂ (S.peakMap (frontierOf s₁)) s₂ s₂_a k_a ∧
      p₂[s₂_a.pc]? = some (.rand dst' src') ∧
      s₂_a.data.regs src' = s₁.data.regs src ∧
      Fits w₂ (s₂_a.data.regs src') ∧
      ∀ j : Fin (s₁.data.regs src + 1), ∃ s₂' k_b,
        k_a + 1 + k_b ≤ S.c ∧
        DetReach w₂ p₂ (S.peakMap (frontierOf s₁))
          ⟨s₂_a.pc + 1, s₂_a.data.set dst' j.val⟩ s₂' k_b ∧
        S.Rel ⟨s₁.pc + 1, s₁.data.set dst j.val⟩ s₂'

/-- Attach a deterministic halting epilogue of at most `cEpi` steps at `exitPc` to turn a
`SubprogSim` into a `StepSim` with `cHalt = S.cExit + cEpi`. -/
@[expose] def SubprogSim.toStepSim {exitPc : ℕ} (S : SubprogSim w₁ w₂ p₁ p₂ exitPc)
    (cEpi : ℕ) (exitRel : AddressSpaceStore ι₁ → AddressSpaceStore ι₂ → Prop)
    (hepi : ∀ {y₁ y₂}, S.ExitRel y₁ y₂ →
      S.peakOk (fun t => (y₁.addressSpaces t).frontier) →
      frontierOf (⟨exitPc, y₂⟩ : State ι₂ r₂) ≤
        S.peakMap (fun t => (y₁.addressSpaces t).frontier) →
      ∃ fin₂, HaltsPeak w₂ p₂ ⟨exitPc, y₂⟩
          (fun fin' q => fin' = fin₂ ∧ q ≤ S.peakMap fun t => (y₁.addressSpaces t).frontier) cEpi ∧
        exitRel y₁.addressSpaces fin₂) :
    StepSim w₁ w₂ p₁ p₂ where
  toStepSimCore := S.toStepSimCore
  cHalt := S.cExit + cEpi
  ExitRel := exitRel
  halt_step hrel hs hok := by
    obtain ⟨_, rfl⟩ := step_eq_halt_iff.mp hs
    obtain ⟨y₂, k₁, hk₁, hdr, hexit⟩ := S.exit_step hrel hs hok
    obtain ⟨fin₂, hhp, hfin⟩ := hepi hexit hok hdr.frontier_le_end
    obtain ⟨_, _, _, hsub, hgo⟩ := hdr.haltsPeak
    exact ⟨fin₂, (hgo hhp).mono (fun _ _ ⟨_, ⟨hf, hq⟩, heq⟩ => ⟨hf, heq ▸ sup_le hsub hq⟩)
      (Nat.add_le_add_right hk₁ cEpi), hfin⟩

/-- View a `StepSim` starting from already-related states as a `WrappedSim` with zero prologue. -/
@[expose] def StepSim.toWrappedSim (S : StepSim w₁ w₂ p₁ p₂)
    {s₁ : State ι₁ r₁} {s₂ : State ι₂ r₂} (hrel : S.Rel s₁ s₂) :
    WrappedSim w₁ w₂ p₁ p₂ s₁ s₂ where
  sim := S
  cPre := 0
  pkPre := frontierOf s₂
  prologue := ⟨s₂, 0, le_rfl, .refl le_rfl, hrel⟩

/-- Lift a `k`-step deterministic `DetReach` trace along `S` to a `k₂`-step target `DetReach` trace
with `k ≤ k₂ ≤ S.c * k`, bounding target frontiers by `S.peakMap pk₁` and preserving `S.Rel`. -/
theorem StepSimCore.lift_detReach (S : StepSimCore w₁ w₂ p₁ p₂)
    {pk₁ : ι₁ → ℕ} {s₁ s₁' : State ι₁ r₁} {s₂ : State ι₂ r₂} {k : ℕ}
    (h : DetReach w₁ p₁ pk₁ s₁ s₁' k) (hrel : S.Rel s₁ s₂) (hok : S.peakOk pk₁) :
    ∃ s₂' k₂, k ≤ k₂ ∧ k₂ ≤ S.c * k ∧
      DetReach w₂ p₂ (S.peakMap pk₁) s₂ s₂' k₂ ∧ S.Rel s₁' s₂' := by
  induction h generalizing s₂ with
  | refl hfr =>
    exact ⟨s₂, 0, le_rfl, Nat.zero_le _, .refl ((S.frontier_le hrel).trans (S.peakMap_mono hfr)),
      hrel⟩
  | step hfr hs hrest ih =>
    have hsup : frontierOf _ ⊔ frontierOf _ ≤ pk₁ := sup_le hfr hrest.frontier_le_start
    obtain ⟨s₂m, ka, hka1, hka2, hdra, hrelm⟩ := S.det_step hrel hs (S.peakOk_anti hsup hok)
    obtain ⟨s₂', kb, hkb1, hkb2, hdrb, hrel'⟩ := ih hrelm
    refine ⟨s₂', ka + kb, by omega, ?_,
      (hdra.mono_peak (S.peakMap_mono hsup)).trans hdrb, hrel'⟩
    rw [Nat.mul_succ]
    omega

private theorem StepSimCore.lift_reachTree (S : StepSimCore w₁ w₂ p₁ p₂) (hq : S.q = 0)
    {β : Type*} {pk₁ : ι₁ → ℕ} {s₁ : State ι₁ r₁} {s₂ : State ι₂ r₂}
    {γ₁ : PMF (ReachExit ι₁ r₁ β)} (h : ReachTree w₁ p₁ pk₁ s₁ γ₁)
    (hrel : S.Rel s₁ s₂) (hok : S.peakOk pk₁) :
    ∃ γ₂ : PMF (ReachExit ι₂ r₂ (ReachExit ι₁ r₁ β)),
      ReachTree w₂ p₂ (S.peakMap pk₁) s₂ γ₂ ∧ γ₂.map ReachExit.tag = γ₁ ∧
      ∀ z ∈ γ₂.support, z.tag.steps ≤ z.steps ∧ z.steps ≤ S.c * z.tag.steps ∧
        S.Rel z.tag.state z.state := by
  induction h generalizing s₂ with
  | @stop s₁ b hfr =>
    refine ⟨PMF.pure ⟨⟨b, s₁, 0⟩, s₂, 0⟩,
      .stop _ ((S.frontier_le hrel).trans (S.peakMap_mono hfr)), by simp, fun z hz => ?_⟩
    rw [PMF.mem_support_pure_iff] at hz
    exact hz ▸ ⟨le_rfl, Nat.zero_le _, hrel⟩
  | @step s₁ κ₁ hfr hnext hcont ih =>
    have h1 : ∃ γs : PMF (ReachExit ι₂ r₂ (State ι₁ r₁)),
        ReachTree w₂ p₂ (S.peakMap pk₁) s₂ γs ∧
        γs.map (fun z => Outcome.next z.tag) = (stepRand w₁ p₁ (.next s₁)).eval ∧
        ∀ z ∈ γs.support, 1 ≤ z.steps ∧ z.steps ≤ S.c ∧ S.Rel z.tag z.state := by
      rcases stepRand_next_cases w₁ p₁ s₁ with hf | ⟨fin, _, hsr⟩ | ⟨s₁', hs, hsr⟩ |
          ⟨dst, src, hpc, hfit⟩
      · obtain ⟨_, h⟩ := hnext .fault (by simp [hf])
        cases h
      · obtain ⟨_, h⟩ := hnext (.halt fin) (by simp [hsr])
        cases h
      · have hsup := sup_le hfr (hcont s₁' (by simp [hsr])).frontier_le_start
        obtain ⟨s₂m, ka, hka1, hka2, hdra, hrelm⟩ := S.det_step hrel hs (S.peakOk_anti hsup hok)
        refine ⟨PMF.pure ⟨s₁', s₂m, ka⟩, .of_detReach s₁' (hdra.mono_peak (S.peakMap_mono hsup)),
          by simp [hsr], fun z hz => ?_⟩
        exact (PMF.mem_support_pure_iff _ _).mp hz ▸ ⟨hka1, hka2, hrelm⟩
      · have hg := (S.rand_step hrel hpc hfit (S.peakOk_anti hfr hok)).mono_peak
          (S.peakMap_mono hfr)
        rw [hq] at hg
        obtain ⟨γr, hrtr, hmapr, hsuppr⟩ := hg.exists_reachTree_of_zero
        have hsr : (stepRand w₁ p₁ (.next s₁)).eval = _ := eval_stepRand_rand hpc hfit
        refine ⟨_, hrtr.mapTag (fun j => ⟨s₁.pc + 1, s₁.data.set dst j.val⟩), ?_, fun z hz => ?_⟩
        · rw [hsr, ← hmapr, PMF.map_comp, PMF.map_comp]
          rfl
        · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
          exact hsuppr y hy
    obtain ⟨γs, hrts, hmaps, hsupps⟩ := h1
    let bump : ReachExit ι₁ r₁ β → ReachExit ι₁ r₁ β := fun u => ⟨u.tag, u.state, u.steps + 1⟩
    obtain ⟨κ₂, hκ₂⟩ := exists_fun_on_support γs fun z hz =>
      ih z.tag (hmaps ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩) (hsupps z hz).2.2
    refine ⟨_, (hrts.bind fun z hz => (hκ₂ z hz).1).mapTag bump, ?_, fun z' hz' => ?_⟩
    · rw [PMF.map_comp, PMF.map_bind, ← hmaps, PMF.bind_map]
      refine bind_congr_on_support γs _ _ fun z hz => ?_
      dsimp only [Function.comp_def]
      rw [PMF.map_comp, ← (hκ₂ z hz).2.1, PMF.map_comp]
      rfl
    · supp_cases hz' with ⟨_, ⟨z, hz, y, hy, rfl⟩, rfl⟩
      obtain ⟨hz1, hz2, _⟩ := hsupps z hz
      obtain ⟨hy1, hy2, hr⟩ := (hκ₂ z hz).2.2 y hy
      dsimp only [bump]
      refine ⟨by omega, ?_, hr⟩
      rw [Nat.mul_succ]
      omega

private theorem StepSimCore.lift_geomExec (S : StepSimCore w₁ w₂ p₁ p₂) (hq : S.q = 0)
    {α : Type*} {pk₁ : ι₁ → ℕ} {s₁ : State ι₁ r₁} {s₂ : State ι₂ r₂} {c₁ : ℕ} {q₁ : ℝ≥0∞}
    {μ : PMF α} {post₁ : α → State ι₁ r₁ → Prop}
    (h : GeomExec w₁ p₁ s₁ pk₁ c₁ q₁ μ post₁) (hrel : S.Rel s₁ s₂) (hok : S.peakOk pk₁) :
    GeomExec w₂ p₂ s₂ (S.peakMap pk₁) (c₁ * S.c) q₁ μ
      (fun a s₂' => ∃ s₁', post₁ a s₁' ∧ S.Rel s₁' s₂') := by
  obtain ⟨I₁, hs₁, hround⟩ := h
  refine ⟨fun u₂ => ∃ u₁, I₁ u₁ ∧ S.Rel u₁ u₂, ⟨s₁, hs₁, hrel⟩, fun u₂ ⟨u₁, hu₁, hru⟩ => ?_⟩
  obtain ⟨q_u, γ₁, hqu, hrt₁, hsupp₁, hnone, hsome⟩ := hround u₁ hu₁
  obtain ⟨γ₂, hrt₂, hmap₂, hsupp₂⟩ := S.lift_reachTree hq hrt₁ hru hok
  have htag : (γ₂.map fun z =>
        (⟨z.tag.tag, z.state, z.steps⟩ : ReachExit ι₂ r₂ (Option α))).map ReachExit.tag =
      γ₁.map ReachExit.tag := by
    rw [← hmap₂, PMF.map_comp, PMF.map_comp]
    rfl
  refine ⟨q_u, _, hqu, hrt₂.mapTag ReachExit.tag, fun z hz => ?_, htag ▸ hnone,
    fun a => htag ▸ hsome a⟩
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
  obtain ⟨hy1, hy2, hr⟩ := hsupp₂ y hy
  have hyt : y.tag ∈ γ₁.support :=
    hmap₂ ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩
  obtain ⟨ht1, ht2, htp⟩ := hsupp₁ y.tag hyt
  refine ⟨ht1.trans hy1, hy2.trans ((Nat.mul_le_mul_left S.c ht2).trans_eq (Nat.mul_comm _ _)), ?_⟩
  cases hcase : y.tag.tag <;> exact ⟨y.tag.state, by simpa [hcase] using htp, hr⟩

end SimBasics

/-! ## Deterministic worst-case transfers -/

section DetTransfers

variable {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
  {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ : ℕ}
  {w₁ w₂ : ℕ} {p₁ : Program σ₁ B₁ r₁} {p₂ : Program σ₂ B₂ r₂}

/-- Deterministic worst-case halting and peak-frontier transfer for any `StepSim` (valid for
arbitrary `S.q`, without invoking `rand_step`). -/
theorem StepSim.haltsPeak (S : StepSim w₁ w₂ p₁ p₂)
    {s₁ : State ι₁ r₁} {s₂ : State ι₂ r₂}
    {post₁ : AddressSpaceStore ι₁ → (ι₁ → ℕ) → Prop} {T : ℕ}
    (hrel : S.Rel s₁ s₂) (h : HaltsPeak w₁ p₁ s₁ post₁ (T + 1))
    (hok : ∀ fin₁ pk₁, post₁ fin₁ pk₁ → S.peakOk pk₁) :
    HaltsPeak w₂ p₂ s₂
      (fun fin₂ pk₂ => ∃ fin₁ pk₁, post₁ fin₁ pk₁ ∧ S.ExitRel fin₁ fin₂ ∧ pk₂ ≤ S.peakMap pk₁)
      (S.c * T + S.cHalt) := by
  obtain ⟨s₁', fin₁, pk₁, k₁, hk₁, hdr₁, hh₁, hpost₁⟩ := haltsPeak_exists_detReach h
  have hok₁ := hok fin₁ pk₁ hpost₁
  obtain ⟨s₂', k₂, _, hk₂, hdr₂, hrel'⟩ := S.lift_detReach hdr₁ hrel hok₁
  have hfr' := hdr₁.frontier_le_end
  obtain ⟨fin₂, hhp₂, hex⟩ := S.halt_step hrel' hh₁ (S.peakOk_anti hfr' hok₁)
  obtain ⟨_, _, _, hsub, hgo⟩ := hdr₂.haltsPeak
  refine (hgo hhp₂).mono (fun _ _ ⟨_, ⟨hf, hq⟩, heq⟩ =>
    ⟨fin₁, pk₁, hpost₁, hf ▸ hex, heq ▸ sup_le hsub (hq.trans (S.peakMap_mono hfr'))⟩) ?_
  exact Nat.add_le_add_right (hk₂.trans (Nat.mul_le_mul_left S.c hk₁)) S.cHalt

/-- Continuation-passing deterministic `HaltsPeak` transfer for a `SubprogSim` to `exitPc`. The
continuation `hcont` receives a profile `pk_sub` outside `HaltsPeak` satisfying the interval bounds
`frontierOf s₂ ≤ pk_sub`, `frontierOf ⟨exitPc, y₂⟩ ≤ pk_sub`, and `pk_sub ≤ S.peakMap pk₁`, and
must establish `post₂ fin₂ (pk_sub ⊔ pk_c)` for the continuation's peak `pk_c`. -/
theorem SubprogSim.haltsPeak_cont {exitPc : ℕ} (S : SubprogSim w₁ w₂ p₁ p₂ exitPc)
    {s₁ : State ι₁ r₁} {s₂ : State ι₂ r₂}
    {post₁ : AddressSpaceStore ι₁ → (ι₁ → ℕ) → Prop}
    {post₂ : AddressSpaceStore ι₂ → (ι₂ → ℕ) → Prop} {T T_cont : ℕ}
    (hrel : S.Rel s₁ s₂) (h : HaltsPeak w₁ p₁ s₁ post₁ (T + 1))
    (hok : ∀ fin₁ pk₁, post₁ fin₁ pk₁ → S.peakOk pk₁)
    (hcont : ∀ y₁ y₂ pk₁ pk_sub, post₁ y₁.addressSpaces pk₁ → S.ExitRel y₁ y₂ →
      frontierOf s₂ ≤ pk_sub → frontierOf (⟨exitPc, y₂⟩ : State ι₂ r₂) ≤ pk_sub →
      pk_sub ≤ S.peakMap pk₁ →
      HaltsPeak w₂ p₂ ⟨exitPc, y₂⟩ (fun fin₂ pk_c => post₂ fin₂ (pk_sub ⊔ pk_c)) T_cont) :
    HaltsPeak w₂ p₂ s₂ post₂ (S.c * T + S.cExit + T_cont) := by
  obtain ⟨s₁', fin₁, pk₁, k₁, hk₁, hdr₁, hh₁, hpost₁⟩ := haltsPeak_exists_detReach h
  obtain ⟨_, rfl⟩ := step_eq_halt_iff.mp hh₁
  have hok₁ := hok _ pk₁ hpost₁
  obtain ⟨s₂', k₂, _, hk₂, hdr₂, hrel'⟩ := S.lift_detReach hdr₁ hrel hok₁
  have hfr' := hdr₁.frontier_le_end
  obtain ⟨y₂, k₃, hk₃, hdr₃, hex⟩ := S.exit_step hrel' hh₁ (S.peakOk_anti hfr' hok₁)
  obtain ⟨pk_sub, hs₂, hend, hsub, hgo⟩ :=
    (hdr₂.trans (hdr₃.mono_peak (S.peakMap_mono hfr'))).haltsPeak
  refine (hgo (hcont s₁'.data y₂ pk₁ pk_sub hpost₁ hex hs₂ hend hsub)).mono
    (fun _ _ ⟨_, hp, heq⟩ => heq ▸ hp) ?_
  exact Nat.add_le_add_right
    (Nat.add_le_add (hk₂.trans (Nat.mul_le_mul_left S.c hk₁)) hk₃) T_cont

/-- Deterministic worst-case `HaltsPeak` transfer through a `WrappedSim`. -/
theorem WrappedSim.haltsPeak {s₁ : State ι₁ r₁} {s₂₀ : State ι₂ r₂}
    (W : WrappedSim w₁ w₂ p₁ p₂ s₁ s₂₀)
    {post₁ : AddressSpaceStore ι₁ → (ι₁ → ℕ) → Prop} {T : ℕ}
    (h : HaltsPeak w₁ p₁ s₁ post₁ (T + 1))
    (hok : ∀ fin₁ pk₁, post₁ fin₁ pk₁ → W.sim.peakOk pk₁) :
    HaltsPeak w₂ p₂ s₂₀
      (fun fin₂ pk₂ => ∃ fin₁ pk₁, post₁ fin₁ pk₁ ∧ W.sim.ExitRel fin₁ fin₂ ∧
        pk₂ ≤ W.pkPre ⊔ W.sim.peakMap pk₁)
      (W.cPre + W.sim.c * T + W.sim.cHalt) := by
  obtain ⟨s₂, k, hk, hdr, hrel⟩ := W.prologue
  obtain ⟨_, _, _, hsub, hgo⟩ := hdr.haltsPeak
  refine (hgo (W.sim.haltsPeak hrel h hok)).mono ?_ (by omega)
  rintro fin₂ _ ⟨pk', ⟨fin₁, pk₁, hp, hex, hle'⟩, rfl⟩
  exact ⟨fin₁, pk₁, hp, hex, sup_le_sup hsub hle'⟩

/-- Transport `Program.SolvesAt` across a per-input family of `WrappedSim` witnesses, taking a
purely deterministic `HaltsPeak` certificate for `W.sim.peakOk`. -/
theorem WrappedSim.solvesAt {spec₁ : ProblemSpec σ₁} {spec₂ : ProblemSpec σ₂}
    {time₁ : AddressSpaceStore ι₁ → ℕ} {time₂ : AddressSpaceStore ι₂ → ℕ}
    (h : p₁.SolvesAt w₁ spec₁ time₁)
    (hinit : ∀ st₂, st₂.Bounded → spec₂.pre st₂ →
      ∃ (st₁ : AddressSpaceStore ι₁) (W : WrappedSim w₁ w₂ p₁ p₂ (.init st₁) (.init st₂)),
        st₁.Bounded ∧ spec₁.pre st₁ ∧
        HaltsPeak w₁ p₁ (.init st₁) (fun _ q => W.sim.peakOk q) (time₁ st₁) ∧
        W.cPre + W.sim.c * (time₁ st₁ - 1) + W.sim.cHalt ≤ time₂ st₂ ∧
        ∀ fin₁ fin₂, spec₁.post st₁ fin₁ → W.sim.ExitRel fin₁ fin₂ → spec₂.post st₂ fin₂) :
    p₂.SolvesAt w₂ spec₂ time₂ := by
  intro st₂ hb₂ hpre₂
  obtain ⟨st₁, W, hb₁, hpre₁, hok, htime, hpost⟩ := hinit st₂ hb₂ hpre₂
  have hh := haltsPeak_and (h st₁ hb₁ hpre₁) hok
  cases ht : time₁ st₁ with
  | zero =>
    rw [ht] at hh
    cases hh
  | succ T =>
    rw [ht] at hh htime
    refine (W.haltsPeak hh fun _ _ ⟨_, hq⟩ => hq).mono ?_
      (by simpa only [Nat.add_sub_cancel] using htime)
    rintro fin₂ _ ⟨f₁, _, ⟨hp, _⟩, hex, _⟩
    exact hpost f₁ fin₂ hp hex

end DetTransfers

/-! ## Composition -/

section Composition

variable {ι₁ ι₂ ι₃ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
  {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {σ₃ : AddressSpaceSig ι₃}
  {B₁ B₂ B₃ : Basis} {r₁ r₂ r₃ : ℕ} {w₁ w₂ w₃ : ℕ}
  {p₁ : Program σ₁ B₁ r₁} {p₂ : Program σ₂ B₂ r₂} {p₃ : Program σ₃ B₃ r₃}

private theorem comp_det_step (S₁ : StepSimCore w₁ w₂ p₁ p₂) (S₂ : StepSimCore w₂ w₃ p₂ p₃)
    {s₁ s₁' : State ι₁ r₁} {s₃ : State ι₃ r₃}
    (hrel : ∃ s₂, S₁.Rel s₁ s₂ ∧ S₂.Rel s₂ s₃) (hs : step w₁ p₁ s₁ = .next s₁')
    (hok : S₁.peakOk (frontierOf s₁ ⊔ frontierOf s₁') ∧
      S₂.peakOk (S₁.peakMap (frontierOf s₁ ⊔ frontierOf s₁'))) :
    ∃ s₃' k, 1 ≤ k ∧ k ≤ S₁.c * S₂.c ∧
      DetReach w₃ p₃ (S₂.peakMap (S₁.peakMap (frontierOf s₁ ⊔ frontierOf s₁'))) s₃ s₃' k ∧
      ∃ s₂', S₁.Rel s₁' s₂' ∧ S₂.Rel s₂' s₃' := by
  obtain ⟨s₂, hr₁, hr₂⟩ := hrel
  obtain ⟨s₂', k₁, hk₁1, hk₁2, hdr₁, hr₁'⟩ := S₁.det_step hr₁ hs hok.1
  obtain ⟨s₃', k₂, hk₂1, hk₂2, hdr₂, hr₂'⟩ := S₂.lift_detReach hdr₁ hr₂ hok.2
  exact ⟨s₃', k₂, hk₁1.trans hk₂1,
    hk₂2.trans ((Nat.mul_le_mul_left S₂.c hk₁2).trans_eq (Nat.mul_comm _ _)), hdr₂, s₂', hr₁', hr₂'⟩

/-- Compose `S₁` (any `q₁ < 1`) with a strict `S₂` (`S₂.q = 0`), yielding a `(S₁.c * S₂.c, S₁.q)`
simulation core. -/
@[expose] def StepSimCore.compStrictRight (S₁ : StepSimCore w₁ w₂ p₁ p₂)
    (S₂ : StepSimCore w₂ w₃ p₂ p₃) (hq₂ : S₂.q = 0) : StepSimCore w₁ w₃ p₁ p₃ where
  Rel s₁ s₃ := ∃ s₂, S₁.Rel s₁ s₂ ∧ S₂.Rel s₂ s₃
  peakOk f := S₁.peakOk f ∧ S₂.peakOk (S₁.peakMap f)
  peakOk_anti hfg hg := ⟨S₁.peakOk_anti hfg hg.1, S₂.peakOk_anti (S₁.peakMap_mono hfg) hg.2⟩
  peakMap := S₂.peakMap ∘ S₁.peakMap
  peakMap_mono := S₂.peakMap_mono.comp S₁.peakMap_mono
  c := S₁.c * S₂.c
  c_pos := Nat.mul_pos S₁.c_pos S₂.c_pos
  q := S₁.q
  q_lt_one := S₁.q_lt_one
  frontier_le := fun ⟨_, hr₁, hr₂⟩ =>
    (S₂.frontier_le hr₂).trans (S₂.peakMap_mono (S₁.frontier_le hr₁))
  det_step := by exact comp_det_step S₁ S₂
  rand_step := fun ⟨_, hr₁, hr₂⟩ hpc hfit hok => by
    exact S₂.lift_geomExec hq₂ (S₁.rand_step hr₁ hpc hfit hok.1) hr₂ hok.2

private theorem comp_singleRand_step (S₁ : StepSimCore w₁ w₂ p₁ p₂)
    (S₂ : StepSimCore w₂ w₃ p₂ p₃) (h₁ : S₁.IsSingleRand)
    {s₁ : State ι₁ r₁} {s₃ : State ι₃ r₃} {dst src : Fin r₁}
    (hrel : ∃ s₂, S₁.Rel s₁ s₂ ∧ S₂.Rel s₂ s₃)
    (hpc : p₁[s₁.pc]? = some (.rand dst src)) (hfit : Fits w₁ (s₁.data.regs src))
    (hok : S₁.peakOk (frontierOf s₁) ∧ S₂.peakOk (S₁.peakMap (frontierOf s₁))) :
    GeomExec w₃ p₃ s₃ (S₂.peakMap (S₁.peakMap (frontierOf s₁))) (S₁.c * S₂.c) S₂.q
      (ProbComp.unifFin (s₁.data.regs src)).eval
      (fun j s₃' => ∃ s₂', S₁.Rel ⟨s₁.pc + 1, s₁.data.set dst j.val⟩ s₂' ∧ S₂.Rel s₂' s₃') := by
  obtain ⟨s₂, hr₁, hr₂⟩ := hrel
  obtain ⟨s₂a, ka, dst', src', hpre₁, hpc', hb, hfit', hpost₁⟩ := h₁ hr₁ hpc hfit hok.1
  obtain ⟨s₃a, ka', _, hka', hpre₂, hra⟩ := S₂.lift_detReach hpre₁ hr₂ hok.2
  have hfr_a := hpre₁.frontier_le_end
  have hloop₀ := (S₂.rand_step hra hpc' hfit' (S₂.peakOk_anti hfr_a hok.2)).mono_peak
    (S₂.peakMap_mono hfr_a)
  have hloop : GeomExec w₃ p₃ s₃a (S₂.peakMap (S₁.peakMap (frontierOf s₁))) S₂.c S₂.q
      (ProbComp.unifFin (s₁.data.regs src)).eval
      (fun j s₃' => S₂.Rel ⟨s₂a.pc + 1, s₂a.data.set dst' j.val⟩ s₃') := by
    generalize s₂a.data.regs src' = b at hloop₀ hb
    exact hb ▸ hloop₀
  obtain ⟨_, _, hk0, _, _⟩ := hpost₁ 0
  refine GeomExec.of_setup_teardown (c_post := S₂.c * (S₁.c - 1 - ka)) hpre₂ hloop
    (fun j v hv => ?_) ?_
  · obtain ⟨s₂', kb, hkb, hdr₁, hr₁'⟩ := hpost₁ j
    obtain ⟨s₃', kb', _, hkb', hdr₂, hr₂'⟩ := S₂.lift_detReach hdr₁ hv hok.2
    exact ⟨s₃', kb', hkb'.trans (Nat.mul_le_mul_left S₂.c (by omega)), hdr₂, s₂', hr₁', hr₂'⟩
  · have hsum : ka + 1 + (S₁.c - 1 - ka) = S₁.c := by omega
    calc ka' + S₂.c + S₂.c * (S₁.c - 1 - ka)
        ≤ S₂.c * ka + S₂.c * 1 + S₂.c * (S₁.c - 1 - ka) := by
          rw [Nat.mul_one]
          omega
      _ = S₂.c * (ka + 1 + (S₁.c - 1 - ka)) := by simp only [Nat.mul_add]
      _ = S₁.c * S₂.c := by rw [hsum, Nat.mul_comm]

/-- Compose a single-`rand` `S₁` with an arbitrary `S₂` (any `q₂ < 1`), yielding a
`(S₁.c * S₂.c, S₂.q)` simulation core. -/
@[expose] def StepSimCore.compSingleRandLeft (S₁ : StepSimCore w₁ w₂ p₁ p₂)
    (S₂ : StepSimCore w₂ w₃ p₂ p₃) (h₁ : S₁.IsSingleRand) : StepSimCore w₁ w₃ p₁ p₃ where
  Rel s₁ s₃ := ∃ s₂, S₁.Rel s₁ s₂ ∧ S₂.Rel s₂ s₃
  peakOk f := S₁.peakOk f ∧ S₂.peakOk (S₁.peakMap f)
  peakOk_anti hfg hg := ⟨S₁.peakOk_anti hfg hg.1, S₂.peakOk_anti (S₁.peakMap_mono hfg) hg.2⟩
  peakMap := S₂.peakMap ∘ S₁.peakMap
  peakMap_mono := S₂.peakMap_mono.comp S₁.peakMap_mono
  c := S₁.c * S₂.c
  c_pos := Nat.mul_pos S₁.c_pos S₂.c_pos
  q := S₂.q
  q_lt_one := S₂.q_lt_one
  frontier_le := fun ⟨_, hr₁, hr₂⟩ =>
    (S₂.frontier_le hr₂).trans (S₂.peakMap_mono (S₁.frontier_le hr₁))
  det_step := by exact comp_det_step S₁ S₂
  rand_step := by exact comp_singleRand_step S₁ S₂ h₁

/-- `IsSingleRand` is closed under composition (and shares the same proposition as
`(S₁.compStrictRight S₂ hq₂).IsSingleRand` when `S₂.q = 0`). -/
theorem StepSimCore.IsSingleRand.comp {S₁ : StepSimCore w₁ w₂ p₁ p₂}
    {S₂ : StepSimCore w₂ w₃ p₂ p₃} (h₁ : S₁.IsSingleRand) (h₂ : S₂.IsSingleRand) :
    (S₁.compSingleRandLeft S₂ h₁).IsSingleRand := by
  rintro s₁ s₃ dst src ⟨s₂, hr₁, hr₂⟩ hpc hfit ⟨hok₁, hok₂⟩
  obtain ⟨s₂a, ka₁, dst₁, src₁, hpre₁, hpc₁, hb₁, hfit₁, hpost₁⟩ := h₁ hr₁ hpc hfit hok₁
  obtain ⟨s₃m, ka₁', _, hka₁', hpre₁', hrm⟩ := S₂.lift_detReach hpre₁ hr₂ hok₂
  have hfr_a := hpre₁.frontier_le_end
  obtain ⟨s₃a, ka₂, dst₂, src₂, hpre₂, hpc₂, hb₂, hfit₂, hpost₂⟩ :=
    h₂ hrm hpc₁ hfit₁ (S₂.peakOk_anti hfr_a hok₂)
  refine ⟨s₃a, ka₁' + ka₂, dst₂, src₂,
    hpre₁'.trans (hpre₂.mono_peak (S₂.peakMap_mono hfr_a)), hpc₂, hb₂.trans hb₁, hfit₂, fun j => ?_⟩
  obtain ⟨s₂', kb₁, hkb₁, hdr₁, hr₁'⟩ := hpost₁ j
  obtain ⟨s₃m', kb₂, hkb₂, hdr₂, hrm'⟩ := hpost₂ (j.cast (by omega))
  obtain ⟨s₃', kb₁', _, hkb₁', hdr₁', hr₂'⟩ := S₂.lift_detReach hdr₁ hrm' hok₂
  refine ⟨s₃', kb₂ + kb₁', ?_,
    (hdr₂.mono_peak (S₂.peakMap_mono hfr_a)).trans hdr₁', s₂', hr₁', hr₂'⟩
  calc ka₁' + ka₂ + 1 + (kb₂ + kb₁')
      ≤ S₂.c * ka₁ + S₂.c * 1 + S₂.c * kb₁ := by
        rw [Nat.mul_one]
        omega
    _ = S₂.c * (ka₁ + 1 + kb₁) := by simp only [Nat.mul_add]
    _ ≤ S₂.c * S₁.c := Nat.mul_le_mul_left S₂.c hkb₁
    _ = S₁.c * S₂.c := Nat.mul_comm _ _

private theorem comp_halt_step (S₁ : StepSim w₁ w₂ p₁ p₂) (S₂ : StepSim w₂ w₃ p₂ p₃)
    {s₁ : State ι₁ r₁} {s₃ : State ι₃ r₃} {fin₁ : AddressSpaceStore ι₁}
    (hrel : ∃ s₂, S₁.Rel s₁ s₂ ∧ S₂.Rel s₂ s₃) (hs : step w₁ p₁ s₁ = .halt fin₁)
    (hok : S₁.peakOk (frontierOf s₁) ∧ S₂.peakOk (S₁.peakMap (frontierOf s₁))) :
    ∃ fin₃, HaltsPeak w₃ p₃ s₃
        (fun fin' q => fin' = fin₃ ∧ q ≤ S₂.peakMap (S₁.peakMap (frontierOf s₁)))
        (S₂.c * (S₁.cHalt - 1) + S₂.cHalt) ∧
      ∃ fin₂, S₁.ExitRel fin₁ fin₂ ∧ S₂.ExitRel fin₂ fin₃ := by
  obtain ⟨s₂, hr₁, hr₂⟩ := hrel
  obtain ⟨fin₂, hh₁, hex₁⟩ := S₁.halt_step hr₁ hs hok.1
  cases hc : S₁.cHalt with
  | zero =>
    rw [hc] at hh₁
    cases hh₁
  | succ m =>
    rw [hc] at hh₁
    have hh₃ := S₂.haltsPeak hr₂ hh₁ fun _ _ ⟨_, hq⟩ => S₂.peakOk_anti hq hok.2
    obtain ⟨fin₃, hex₂, hrun⟩ := runRand_eq_pure_halted_iff.mpr
      (hh₃.mono (fun _ _ ⟨_, _, ⟨hf, _⟩, hx, _⟩ => hf ▸ hx) le_rfl)
    have heq : Halts w₃ p₃ s₃ (· = fin₃) _ := runRand_eq_pure_halted_iff.mp ⟨fin₃, rfl, hrun⟩
    refine ⟨fin₃, (haltsPeak_and heq hh₃).mono ?_ (by simp), fin₂, hex₁, hex₂⟩
    rintro _ _ ⟨hf, _, _, ⟨_, hq₂⟩, _, hq₃⟩
    exact ⟨hf, hq₃.trans (S₂.peakMap_mono hq₂)⟩

/-- Compose `S₁` (any `q₁ < 1`) with a strict `S₂` (`S₂.q = 0`). -/
@[expose] def StepSim.compStrictRight (S₁ : StepSim w₁ w₂ p₁ p₂)
    (S₂ : StepSim w₂ w₃ p₂ p₃) (hq₂ : S₂.q = 0) : StepSim w₁ w₃ p₁ p₃ where
  toStepSimCore := S₁.toStepSimCore.compStrictRight S₂.toStepSimCore hq₂
  cHalt := S₂.c * (S₁.cHalt - 1) + S₂.cHalt
  ExitRel fin₁ fin₃ := ∃ fin₂, S₁.ExitRel fin₁ fin₂ ∧ S₂.ExitRel fin₂ fin₃
  halt_step := by exact comp_halt_step S₁ S₂

/-- Compose a single-`rand` `S₁` with an arbitrary `S₂` (any `q₂ < 1`). -/
@[expose] def StepSim.compSingleRandLeft (S₁ : StepSim w₁ w₂ p₁ p₂)
    (S₂ : StepSim w₂ w₃ p₂ p₃) (h₁ : S₁.IsSingleRand) : StepSim w₁ w₃ p₁ p₃ where
  toStepSimCore := S₁.toStepSimCore.compSingleRandLeft S₂.toStepSimCore h₁
  cHalt := S₂.c * (S₁.cHalt - 1) + S₂.cHalt
  ExitRel fin₁ fin₃ := ∃ fin₂, S₁.ExitRel fin₁ fin₂ ∧ S₂.ExitRel fin₂ fin₃
  halt_step := by exact comp_halt_step S₁ S₂

/-- Compose two subprogram simulations when `S₂` is strict (`S₂.q = 0`) and the intermediate
program halts at `exit₁`. -/
@[expose] def SubprogSim.compStrictRight {exit₁ exit₂ : ℕ}
    (S₁ : SubprogSim w₁ w₂ p₁ p₂ exit₁) (S₂ : SubprogSim w₂ w₃ p₂ p₃ exit₂)
    (hq₂ : S₂.q = 0) (hexit₁ : p₂[exit₁]? = some .halt) :
    SubprogSim w₁ w₃ p₁ p₃ exit₂ where
  toStepSimCore := S₁.toStepSimCore.compStrictRight S₂.toStepSimCore hq₂
  cExit := S₂.c * S₁.cExit + S₂.cExit
  ExitRel y₁ y₃ := ∃ y₂, S₁.ExitRel y₁ y₂ ∧ S₂.ExitRel y₂ y₃
  exit_step := fun ⟨_, hr₁, hr₂⟩ hs ⟨hok₁, hok₂⟩ => by
    obtain ⟨y₂, k₁, hk₁, hdr₁, hex₁⟩ := S₁.exit_step hr₁ hs hok₁
    obtain ⟨s₃m, k₂, _, hk₂, hdr₂, hrm⟩ := S₂.lift_detReach hdr₁ hr₂ hok₂
    have hfr := hdr₁.frontier_le_end
    have hh : step w₂ p₂ ⟨exit₁, y₂⟩ = .halt y₂.addressSpaces := step_eq_halt_iff.mpr ⟨hexit₁, rfl⟩
    obtain ⟨y₃, k₃, hk₃, hdr₃, hex₂⟩ := S₂.exit_step hrm hh (S₂.peakOk_anti hfr hok₂)
    exact ⟨y₃, k₂ + k₃, Nat.add_le_add (hk₂.trans (Nat.mul_le_mul_left S₂.c hk₁)) hk₃,
      hdr₂.trans (hdr₃.mono_peak (S₂.peakMap_mono hfr)), y₂, hex₁, hex₂⟩

private theorem comp_prologue {s₁ : State ι₁ r₁} {s₂₀ : State ι₂ r₂} {s₃₀ : State ι₃ r₃}
    (W₁ : WrappedSim w₁ w₂ p₁ p₂ s₁ s₂₀) (W₂ : WrappedSim w₂ w₃ p₂ p₃ s₂₀ s₃₀)
    (hok : W₂.sim.peakOk W₁.pkPre) :
    ∃ s₃ k, k ≤ W₂.cPre + W₂.sim.c * W₁.cPre ∧
      DetReach w₃ p₃ (W₂.pkPre ⊔ W₂.sim.peakMap W₁.pkPre) s₃₀ s₃ k ∧
      ∃ s₂, W₁.sim.Rel s₁ s₂ ∧ W₂.sim.Rel s₂ s₃ := by
  obtain ⟨s₃m, k₂, hk₂, hdr₂, hr₂⟩ := W₂.prologue
  obtain ⟨s₂, k₁, hk₁, hdr₁, hr₁⟩ := W₁.prologue
  obtain ⟨s₃, k₁', _, hk₁', hdr₁', hr₂'⟩ := W₂.sim.lift_detReach hdr₁ hr₂ hok
  exact ⟨s₃, k₂ + k₁', Nat.add_le_add hk₂ (hk₁'.trans (Nat.mul_le_mul_left W₂.sim.c hk₁)),
    (hdr₂.mono_peak le_sup_left).trans (hdr₁'.mono_peak le_sup_right), s₂, hr₁, hr₂'⟩

/-- Compose `W₁` with a strict `W₂` (`W₂.sim.q = 0`) when `W₂.sim.peakOk` admits `W₁.pkPre`. -/
@[expose] def WrappedSim.compStrictRight {s₁ : State ι₁ r₁} {s₂₀ : State ι₂ r₂}
    {s₃₀ : State ι₃ r₃} (W₁ : WrappedSim w₁ w₂ p₁ p₂ s₁ s₂₀)
    (W₂ : WrappedSim w₂ w₃ p₂ p₃ s₂₀ s₃₀) (hq₂ : W₂.sim.q = 0)
    (hok : W₂.sim.peakOk W₁.pkPre) : WrappedSim w₁ w₃ p₁ p₃ s₁ s₃₀ where
  sim := W₁.sim.compStrictRight W₂.sim hq₂
  cPre := W₂.cPre + W₂.sim.c * W₁.cPre
  pkPre := W₂.pkPre ⊔ W₂.sim.peakMap W₁.pkPre
  prologue := by exact comp_prologue W₁ W₂ hok

/-- Compose a single-`rand` `W₁` with an arbitrary `W₂` when `W₂.sim.peakOk` admits `W₁.pkPre`. -/
@[expose] def WrappedSim.compSingleRandLeft {s₁ : State ι₁ r₁} {s₂₀ : State ι₂ r₂}
    {s₃₀ : State ι₃ r₃} (W₁ : WrappedSim w₁ w₂ p₁ p₂ s₁ s₂₀)
    (W₂ : WrappedSim w₂ w₃ p₂ p₃ s₂₀ s₃₀) (h₁ : W₁.sim.IsSingleRand)
    (hok : W₂.sim.peakOk W₁.pkPre) : WrappedSim w₁ w₃ p₁ p₃ s₁ s₃₀ where
  sim := W₁.sim.compSingleRandLeft W₂.sim h₁
  cPre := W₂.cPre + W₂.sim.c * W₁.cPre
  pkPre := W₂.pkPre ⊔ W₂.sim.peakMap W₁.pkPre
  prologue := by exact comp_prologue W₁ W₂ hok

end Composition

/-! ## Non-vacuity and falsifiability witnesses -/

section Examples

private abbrev exFullSig : AddressSpaceSig Unit := fun _ => .readWrite .full

private example :
    let p₁ : Program exFullSig Basis.standard 1 := [.halt]
    let p₂ : Program exFullSig Basis.standard 1 :=
      [.op (.grow 0 () rfl), .op (.shrink () rfl), .halt]
    let st : AddressSpaceStore Unit := fun _ => AddressSpace.empty 4
    ∃ W : WrappedSim 4 4 p₁ p₂ (.init st) (.init st),
      0 < W.cPre ∧ W.sim.peakMap (fun _ => 0) () < W.pkPre () ∧
      HaltsPeak 4 p₂ (.init st) (fun fin pk => fin = st ∧ pk () ≤ 1) 3 := by
  intro p₁ p₂ st
  let S : StepSim 4 4 p₁ p₂ :=
    { Rel := fun s₁ s₂ => s₁.pc = 0 ∧ s₂.pc = 2 ∧ s₁.data.addressSpaces = s₂.data.addressSpaces
      peakOk := fun _ => True, peakOk_anti := fun _ _ => trivial
      peakMap := id, peakMap_mono := monotone_id
      c := 1, c_pos := le_rfl, q := 0, q_lt_one := zero_lt_one, cHalt := 1, ExitRel := Eq
      frontier_le := fun ⟨_, _, ha⟩ t => by simp [frontierOf, ha]
      det_step := fun ⟨h1, _, _⟩ hs _ => by simp [step, p₁, h1] at hs
      rand_step := fun ⟨h1, _, _⟩ hpc _ _ => by simp [p₁, h1] at hpc
      halt_step := fun ⟨_, h2, ha⟩ hs _ => by
        obtain ⟨_, rfl⟩ := step_eq_halt_iff.mp hs
        exact ⟨_, .halt (by simp [p₂, h2]) ⟨rfl, fun t => by simp [frontierOf, ha]⟩, ha⟩ }
  let s1 : State Unit 1 := ⟨1, ⟨Function.update (fun _ => 0) 0 0,
    Function.update st () ⟨4, 1, Function.update (fun _ => 0) 0 0⟩⟩⟩
  let s2 : State Unit 1 := ⟨2, ⟨Function.update (fun _ => 0) 0 0,
    Function.update s1.data.addressSpaces ()
      ⟨4, 0, Function.update (Function.update (fun _ => 0) 0 0) 0 0⟩⟩⟩
  have hst : st = s2.data.addressSpaces := by
    funext ()
    ext <;> simp [st, s1, s2, AddressSpace.empty]
  have hs0 : step 4 p₂ (.init st) = .next s1 := by
    simp [step, p₂, st, s1, State.init, Data.init, Op.eval, AddressSpace.empty,
      AddressSpace.push?, Data.setAddressSpace, Data.set, Fits]
  have hs1 : step 4 p₂ s1 = .next s2 := by
    simp [step, p₂, s1, s2, Op.eval, AddressSpace.pop?, Data.setAddressSpace]
  have hdr : DetReach 4 p₂ (fun _ => 1) (.init st) s2 2 :=
    .step (fun () => by simp [frontierOf, State.init, Data.init, st, AddressSpace.empty]) hs0
      (.step (fun () => by simp [frontierOf, s1]) hs1
        (.refl (fun () => by simp [frontierOf, s2])))
  let W : WrappedSim 4 4 p₁ p₂ (.init st) (.init st) :=
    { sim := S, cPre := 2, pkPre := fun _ => 1, prologue := ⟨s2, 2, le_rfl, hdr, rfl, rfl, hst⟩ }
  refine ⟨W, Nat.zero_lt_succ 1, Nat.zero_lt_one, ?_⟩
  have hh : HaltsPeak 4 p₁ (.init st) (fun fin pk => fin = st ∧ pk = fun _ => 0) 1 :=
    .halt rfl ⟨rfl, rfl⟩
  refine (W.haltsPeak hh fun _ _ _ => trivial).mono ?_ le_rfl
  rintro fin pk ⟨_, _, ⟨rfl, rfl⟩, rfl, hle⟩
  exact ⟨rfl, by simpa [W, S] using hle ()⟩

private theorem ex_jump0_stays {β : Type*} {pk : Unit → ℕ} {s₀ s : State Unit 1}
    {γ : PMF (ReachExit Unit 1 β)}
    (h : ReachTree (σ := exFullSig) (B := Basis.standard) 4 [.jump 0] pk s γ)
    (hs : s = s₀) (hpc : s₀.pc = 0) : ∀ z ∈ γ.support, z.state = s₀ := by
  induction h with
  | stop _ _ =>
    intro z hz
    exact ((PMF.mem_support_pure_iff _ _).mp hz) ▸ hs
  | @step s _ _ _ _ ih =>
    intro z hz
    subst s
    supp_cases hz with ⟨cfg, hcfg, y, hy, rfl⟩
    have hsr : (stepRand (σ := exFullSig) (B := Basis.standard) 4 [.jump 0] (.next s₀)).eval =
        PMF.pure (.next s₀) := by
      cases s₀
      simp_all [stepRand, step]
    have hce : cfg = .next s₀ := (PMF.mem_support_pure_iff _ _).mp (hsr ▸ hcfg)
    subst hce
    exact ih s₀ hcfg rfl y hy

private example (pk : Unit → ℕ) (c : ℕ) {q : ℝ≥0∞} (hq : q < 1) :
    ¬ GeomExec (σ := exFullSig) (B := Basis.standard) (r := 1) 4 [.jump 0]
      (.init fun _ => AddressSpace.empty 4) pk c q
      (ProbComp.unifFin 1).eval (fun j s' => s'.data.regs 0 = j.val) := by
  rintro ⟨_, hs, hround⟩
  obtain ⟨q_u, γ, hqu, hrt, hsupp, _, hsome⟩ := hround _ hs
  have hne : (γ.map ReachExit.tag) (some 1) ≠ 0 := by
    rw [hsome 1]
    exact mul_ne_zero (tsub_pos_of_lt (hqu.trans_lt hq)).ne'
      ((PMF.mem_support_iff _ _).mp (ProbComp.support_eval _ ▸ ProbComp.mem_support_unifFin 1 1))
  obtain ⟨z, hz, hzt⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hne)
  have hreg : z.state.data.regs 0 = 1 := by simpa [hzt] using (hsupp z hz).2.2
  have hst := ex_jump0_stays hrt rfl rfl z hz
  simp [hst, State.init, Data.init] at hreg

private example :
    let s : State Unit 1 := .init fun _ => AddressSpace.empty 4
    ¬ ∃ S : StepSim (σ₁ := exFullSig) (σ₂ := exFullSig) (B₁ := Basis.standard)
        (B₂ := Basis.standard) 4 4 [.jump 0] [],
      S.Rel s s ∧ S.peakOk (frontierOf s) := by
  intro s ⟨S, hrel, hok⟩
  have hs : step (σ := exFullSig) (B := Basis.standard) 4 [.jump 0] s = .next s := rfl
  obtain ⟨_, k, hk, _, hdr, _⟩ := S.det_step hrel hs (by simpa using hok)
  cases hdr with
  | refl _ => omega
  | step _ hstep _ => simp [step] at hstep

private example :
    let st₀ : AddressSpaceStore Unit := fun _ => AddressSpace.ofList 4 [0]
    let p₂ : Program exFullSig Basis.standard 2 :=
      [.op (.const 0 1), .op (.store () rfl 1 0), .halt]
    ¬ ∃ S : StepSim (σ₁ := exFullSig) (B₁ := Basis.standard) (r₁ := 2) 4 4 [.halt] p₂,
      S.Rel (.init st₀) (.init st₀) ∧ S.peakOk (frontierOf (State.init (r := 2) st₀)) ∧
        S.ExitRel = Eq := by
  intro st₀ p₂ ⟨S, hrel, hok, hex⟩
  obtain ⟨fin₂, hhp, hfin⟩ := S.halt_step (fin₁ := st₀) hrel rfl hok
  rw [hex] at hfin
  subst hfin
  generalize S.cHalt = B at hhp
  change HaltsPeak 4 p₂ ⟨0, Data.init st₀⟩ _ B at hhp
  cases hhp with
  | op h0 hev0 h1 =>
    simp only [p₂, List.getElem?_cons_zero, Option.some.injEq, Instr.op.injEq] at h0
    subst h0
    simp only [Data.init, Op.eval, Data.put, Fits, show 1 < 2 ^ 4 by decide,
      ↓reduceIte, Option.some.injEq] at hev0
    subst hev0
    cases h1 with
    | op h1' hev1 h2 =>
      simp only [p₂, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Instr.op.injEq] at h1'
      subst h1'
      simp only [Op.eval, Data.set, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), st₀, AddressSpace.ofList,
        AddressSpace.write?, List.length_singleton, Nat.zero_lt_one, Fits,
        show 1 < 2 ^ 4 by decide, and_self, ↓reduceIte, Option.map_some, Option.some.injEq] at hev1
      subst hev1
      cases h2 with
      | halt _ hp =>
        have hm := congrArg (fun f : AddressSpaceStore Unit => (f ()).mem 0) hp.1
        simp [Data.setAddressSpace, st₀, AddressSpace.ofList] at hm
      | op h _ _ | jump h _ | branch h _ => simp [p₂] at h
    | halt h _ | jump h _ | branch h _ => simp [p₂] at h
  | halt h _ | jump h _ | branch h _ => simp [p₂] at h

private example :
    let p₁ : Program exFullSig Basis.standard 1 := [.halt]
    let p₃ : Program exFullSig Basis.standard 1 := [.jump 1, .halt]
    let st : AddressSpaceStore Unit := fun _ => AddressSpace.ofList 4 [7]
    let s : State Unit 1 := .init st
    ∃ (S₁ : SubprogSim 4 4 p₁ p₁ 0) (S₂ : SubprogSim 4 4 p₁ p₃ 1) (S : StepSim 4 4 p₁ p₃),
      S₁.cExit = 0 ∧ S₂.cExit = 1 ∧ S.cHalt = 2 ∧ S.Rel s s ∧
      HaltsPeak 4 p₃ s (fun fin pk => fin = st ∧ pk () = 1) 2 := by
  intro p₁ p₃ st s
  let mkCore (p : Program exFullSig Basis.standard 1) : StepSimCore 4 4 p₁ p :=
    { Rel := fun a b => a.pc = 0 ∧ b.pc = 0 ∧ a.data = b.data
      peakOk := fun _ => True, peakOk_anti := fun _ _ => trivial
      peakMap := id, peakMap_mono := monotone_id
      c := 1, c_pos := le_rfl, q := 0, q_lt_one := zero_lt_one
      frontier_le := fun ⟨_, _, hd⟩ t => by simp [frontierOf, hd]
      det_step := fun ⟨h1, _, _⟩ hs _ => by simp [step, p₁, h1] at hs
      rand_step := fun ⟨h1, _, _⟩ hpc _ _ => by simp [p₁, h1] at hpc }
  let S₁ : SubprogSim 4 4 p₁ p₁ 0 :=
    { mkCore p₁ with
      cExit := 0, ExitRel := Eq
      exit_step := fun {s₁ s₂ _} ⟨_, h2, hd⟩ _ _ => by
        cases s₂
        dsimp only at h2 hd
        subst h2
        subst hd
        exact ⟨s₁.data, 0, le_rfl, .refl le_rfl, rfl⟩ }
  let S₂ : SubprogSim 4 4 p₁ p₃ 1 :=
    { mkCore p₃ with
      cExit := 1, ExitRel := Eq
      exit_step := fun {_ s₂ _} ⟨_, h2, hd⟩ _ _ =>
        ⟨s₂.data, 1, le_rfl,
          .step (fun t => by simp [mkCore, frontierOf, hd]) (by simp [step, p₃, h2])
            (.refl fun t => by simp [mkCore, frontierOf, hd]), hd⟩ }
  let S₁₂ := S₁.compStrictRight S₂ rfl rfl
  let Sfull : StepSim 4 4 p₁ p₃ := S₁₂.toStepSim 1 Eq fun {_ y₂} ⟨_, h1, h2⟩ _ hfr =>
    ⟨y₂.addressSpaces, .halt rfl ⟨rfl, hfr⟩, by rw [h1, h2]⟩
  have hrel : S₁₂.Rel s s := ⟨s, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  have hh : HaltsPeak 4 p₁ s (fun fin pk => fin = st ∧ pk = fun _ => 1) 1 :=
    .halt rfl ⟨rfl, funext fun () => rfl⟩
  refine ⟨S₁, S₂, Sfull, rfl, rfl, rfl, hrel,
    S₁₂.haltsPeak_cont (T := 0) (T_cont := 1) hrel hh (fun _ _ _ => ⟨trivial, trivial⟩)
      fun _ y₂ _ pk_sub ⟨hf, hpk⟩ ⟨_, h1, h2⟩ hs₂ _ hsub => .halt rfl ?_⟩
  subst h1
  subst h2
  have hlo : 1 ≤ pk_sub () := hs₂ ()
  have hhi : pk_sub () ≤ 1 := by
    simpa [S₁₂, S₁, S₂, mkCore, SubprogSim.compStrictRight, StepSimCore.compStrictRight, hpk]
      using hsub ()
  exact ⟨hf, by simp [Pi.sup_apply, le_antisymm hhi hlo, hf, st, AddressSpace.ofList]⟩

private example :
    let p₂ : Program exFullSig Basis.standard 1 := [.jump 1, .op (.grow 0 () rfl), .jump 3, .halt]
    let spec : ProblemSpec exFullSig :=
      { pre := fun st => st = fun _ => AddressSpace.empty 4
        post := fun _ fin => (fin ()).frontier = 1 ∧ (fin ()).mem 0 = 0 }
    p₂.SolvesAt 4 spec (fun _ => 4) ∧
      HaltsPeak 4 p₂ (.init fun _ => AddressSpace.empty 4)
        (fun fin pk => (fin ()).frontier = 1 ∧ (fin ()).mem 0 = 0 ∧ pk () ≤ 1) 4 := by
  intro p₂ spec
  let p₁ : Program exFullSig Basis.standard 1 := [.op (.grow 0 () rfl), .halt]
  let S : StepSim 4 4 p₁ p₂ :=
    { Rel := fun s₁ s₂ => s₂ = ⟨2 * s₁.pc, s₁.data⟩
      peakOk := fun _ => True, peakOk_anti := fun _ _ => trivial
      peakMap := id, peakMap_mono := monotone_id
      c := 2, c_pos := by decide, q := 0, q_lt_one := zero_lt_one, cHalt := 2, ExitRel := Eq
      frontier_le := fun h => h ▸ le_rfl
      det_step := fun {s₁ _ _} hrel hs _ => by
        subst hrel
        rcases hpc : s₁.pc with _ | _ | _
        · simp only [step, p₁, hpc, List.getElem?_cons_zero] at hs
          cases hev : (Op.grow (σ := exFullSig) (B := Basis.standard) (r := 1) 0 () rfl).eval 4
              s₁.data with
          | none => simp [hev] at hs
          | some x =>
            simp only [hev] at hs
            cases hs
            exact ⟨⟨2, x⟩, 2, by decide, le_rfl,
              .step (s' := ⟨1, s₁.data⟩) le_sup_left (by simp [step, p₂])
                (.step le_sup_left (by simp [step, p₂, hev]) (.refl le_sup_right)), rfl⟩
        all_goals simp [step, p₁, hpc] at hs
      rand_step := fun {s₁ _ _ _} _ hpc _ _ => by
        rcases h : s₁.pc with _ | _ | _ <;> simp [p₁, h] at hpc
      halt_step := fun {s₁ _ _} hrel hs _ => by
        subst hrel
        obtain ⟨hpc, rfl⟩ := step_eq_halt_iff.mp hs
        rcases h : s₁.pc with _ | _ | _
        · simp [p₁, h] at hpc
        · exact ⟨s₁.data.addressSpaces, .jump rfl (.halt rfl ⟨rfl, le_rfl⟩), rfl⟩
        · simp [p₁, h] at hpc }
  let st₀ : AddressSpaceStore Unit := fun _ => AddressSpace.empty 4
  have hhp : HaltsPeak 4 p₁ (.init st₀)
      (fun fin pk => (fin ()).frontier = 1 ∧ (fin ()).mem 0 = 0 ∧ pk () ≤ 1) 2 := by
    refine .op rfl (x := ⟨Function.update (fun _ => 0) 0 0,
      Function.update st₀ () ⟨4, 1, Function.update (fun _ => 0) 0 0⟩⟩) ?_ (.halt rfl ?_)
    · simp [Op.eval, State.init, Data.init, st₀, AddressSpace.empty, AddressSpace.push?,
        Data.setAddressSpace, Data.set, Fits]
    · simp [st₀, State.init, Data.init, AddressSpace.empty]
  have hsol : p₁.SolvesAt 4 spec (fun _ => 2) := fun st _ hpre =>
    hpre ▸ hhp.mono (fun _ _ ⟨h1, h2, _⟩ => ⟨h1, h2⟩) le_rfl
  refine ⟨WrappedSim.solvesAt hsol fun st hb hpre =>
    ⟨st, S.toWrappedSim rfl, hb, hpre, (hsol st hb hpre).mono (fun _ _ _ => trivial) le_rfl,
      le_rfl, fun _ _ hp heq => heq ▸ hp⟩,
    (S.haltsPeak rfl hhp fun _ _ _ => trivial).mono
      (fun _ _ ⟨_, _, ⟨h1, h2, h3⟩, rfl, hle⟩ => ⟨h1, h2, (hle ()).trans h3⟩) (by decide)⟩

private theorem ex_third_geom (d : Data Unit 2) (hd0 : d.regs 0 = 0) (hd1 : d.regs 1 = 2) :
    let p : Program exFullSig Basis.standard 2 :=
      [.jump 1, .rand 0 1, .branch (.eq 0 1) 1, .op (.const 0 0), .halt]
    GeomExec 4 p ⟨1, d⟩ (fun t => (d.addressSpaces t).frontier) 3 (1 / 3) (ProbComp.unifFin 0).eval
      (fun _ s' => s' = ⟨4, d⟩) := by
  intro p
  let I (u : State Unit 2) : Prop :=
    u.pc = 1 ∧ u.data.regs 1 = 2 ∧ u.data.addressSpaces = d.addressSpaces
  refine ⟨I, ⟨rfl, hd1, rfl⟩, fun u ⟨hup, hu1, hua⟩ => ?_⟩
  have hfr : ∀ {u' : State Unit 2}, u'.data.addressSpaces = d.addressSpaces →
      frontierOf u' ≤ fun t => (d.addressSpaces t).frontier :=
    fun hv t => by simp [frontierOf, hv]
  have hrt0 : ReachTree 4 p (fun t => (d.addressSpaces t).frontier) u
      ((ProbComp.unifFin 2).eval.map fun j => ⟨j, ⟨u.pc + 1, u.data.set 0 j.val⟩, 1⟩) := by
    have h := ReachTree.of_rand (w := 4) (p := p) (dst := 0) (src := 1) (hfr hua)
      (by simp [p, hup]) (by simp [hu1, Fits])
    generalize u.data.regs 1 = b at h hu1
    exact hu1 ▸ h
  let exitOf (j : Fin 3) : ReachExit Unit 2 (Option (Fin 1)) :=
    if j.val < 2 then ⟨some 0, ⟨4, d⟩, 2⟩ else ⟨none, ⟨1, u.data.set 0 2⟩, 1⟩
  have hrt := hrt0.bind (κ := fun z => PMF.pure (exitOf z.tag)) fun z hz => by
    obtain ⟨j, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    dsimp only
    by_cases hj : j.val < 2
    · have hset : (u.data.set 0 j.val).set 0 0 = d :=
        Data.ext (funext fun i => by fin_cases i <;> simp [Data.set, hd0, hd1, hu1]) hua
      simp only [exitOf, ite_eq_left hj]
      refine .of_detReach _ (.step (s' := ⟨3, u.data.set 0 j.val⟩) (hfr hua)
          (by simp [step, p, hup, Cond.Holds, Data.set, hu1, show j.val ≠ 2 by omega])
        (.step (s' := ⟨4, d⟩) (hfr hua) (by simp [step, p, Op.eval, Data.put, Fits, hset])
          (.refl le_rfl)))
    · have hj2 : j.val = 2 := by omega
      simp only [exitOf, ite_eq_right hj]
      exact .of_detReach _ (.step (s' := ⟨1, u.data.set 0 2⟩) (hfr hua)
        (by simp [step, p, hup, Cond.Holds, Data.set, hu1, hj2]) (.refl (hfr hua)))
  have htag : (((ProbComp.unifFin 2).eval.map fun j =>
          (⟨j, ⟨u.pc + 1, u.data.set 0 j.val⟩, 1⟩ : ReachExit Unit 2 (Fin 3))).bind fun z =>
        (PMF.pure (exitOf z.tag)).map fun y => ⟨y.tag, y.state, z.steps + y.steps⟩).map
      ReachExit.tag = (ProbComp.unifFin 2).eval.map fun j => (exitOf j).tag := by
    simp only [pmf_norm]
    rfl
  refine ⟨1 / 3, _, le_rfl, hrt, fun z hz => ?_, ?_, fun a => ?_⟩
  · supp_cases hz with ⟨_, ⟨j, rfl⟩, rfl⟩
    by_cases hj : j.val < 2
    · simp only [exitOf, ite_eq_left hj, Nat.reduceAdd, Nat.one_le_ofNat, le_rfl, true_and]
    · simp only [exitOf, ite_eq_right hj, Nat.reduceAdd, Nat.one_le_ofNat, Nat.reduceLeDiff,
        true_and]
      exact ⟨rfl, by simp [Data.set, hu1], hua⟩
  · rw [htag, ProbComp.eval_unifFin, PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
    simp [exitOf, one_div]
  · fin_cases a
    have h23 : (1 : ℝ≥0∞) - 1 / 3 = (3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹ :=
      ENNReal.sub_eq_of_eq_add (by norm_num) <| by
        rw [one_div, add_assoc, ← two_mul, show (3 : ℝ≥0∞)⁻¹ + 2 * 3⁻¹ = 3 * 3⁻¹ by ring,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    rw [htag, ProbComp.eval_unifFin, ProbComp.eval_unifFin, PMF.map_apply, tsum_fintype,
      Fin.sum_univ_three, h23]
    simp [exitOf]

private def exPreRel (a b : State Unit 2) : Prop :=
  a.data = b.data ∧ ((a.pc = 0 ∧ b.pc = 0) ∨ (a.pc = 1 ∧ b.pc = 2))

private theorem exPre_singleRand {a b : State Unit 2} {dst src : Fin 2}
    (hr : exPreRel a b)
    (hg : ([.rand 0 0, .halt] : Program exFullSig Basis.standard 2)[a.pc]? = some (.rand dst src))
    (hf : Fits 4 (a.data.regs src)) :
    let p₁ : Program exFullSig Basis.standard 2 := [.jump 1, .rand 0 0, .halt]
    ∃ s₂a ka dst' src', DetReach 4 p₁ (frontierOf a) b s₂a ka ∧
      p₁[s₂a.pc]? = some (.rand dst' src') ∧ s₂a.data.regs src' = a.data.regs src ∧
      Fits 4 (s₂a.data.regs src') ∧ ∀ j : Fin (a.data.regs src + 1), ∃ s₂' kb, ka + 1 + kb ≤ 2 ∧
        DetReach 4 p₁ (frontierOf a) ⟨s₂a.pc + 1, s₂a.data.set dst' j.val⟩ s₂' kb ∧
        exPreRel ⟨a.pc + 1, a.data.set dst j.val⟩ s₂' := by
  rcases hr with ⟨hd, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
  · simp only [h1, List.getElem?_cons_zero, Option.some.injEq, Instr.rand.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    exact ⟨⟨1, b.data⟩, 1, 0, 0,
      .step (fun t => by simp [frontierOf, hd]) (by simp [step, h2])
        (.refl fun t => by simp [frontierOf, hd]), rfl, by simp [hd], by simpa [hd] using hf,
      fun j => ⟨⟨2, b.data.set 0 j.val⟩, 0, le_rfl,
        .refl fun t => by simp [frontierOf, Data.set, hd], by simp [hd],
        Or.inr ⟨by simp [h1], rfl⟩⟩⟩
  · simp [h1] at hg

private def exPreSim :
    StepSim (σ₁ := exFullSig) (σ₂ := exFullSig) (B₁ := Basis.standard) (B₂ := Basis.standard)
      (r₁ := 2) (r₂ := 2) 4 4 [.rand 0 0, .halt] [.jump 1, .rand 0 0, .halt] :=
  { Rel := exPreRel, peakOk := fun _ => True, peakOk_anti := fun _ _ => trivial, peakMap := id
    peakMap_mono := monotone_id, c := 2, c_pos := by decide, q := 0, q_lt_one := zero_lt_one
    cHalt := 1, ExitRel := Eq, frontier_le := fun ⟨hd, _⟩ t => by simp [frontierOf, hd]
    det_step := fun {a _ _} ⟨_, hpc⟩ hs _ => by
      rcases hpc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [step, h1] at hs
    rand_step := fun hr hg hf _ => by
      obtain ⟨_, _, _, _, x₁, x₂, x₃, x₄, x₅⟩ := exPre_singleRand hr hg hf
      exact GeomExec.of_singleRand x₁ x₂ x₃ x₄ x₅
    halt_step := fun ⟨hd, hpc⟩ hs _ => by
      obtain ⟨hg, rfl⟩ := step_eq_halt_iff.mp hs
      rcases hpc with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp [h1] at hg
      · exact ⟨_, .halt (by simp [h2]) ⟨rfl, fun t => by simp [frontierOf, hd]⟩,
          congrArg Data.addressSpaces hd⟩ }

private example :
    let p₀ : Program exFullSig Basis.standard 2 := [.rand 0 0, .halt]
    let p₂ : Program exFullSig Basis.standard 2 := [.jump 1, .rand 0 0, .jump 3, .halt]
    let s₀ : State Unit 2 := ⟨0, Data.init fun _ => AddressSpace.empty 4⟩
    ∃ S : StepSimCore 4 4 p₀ p₂, S.IsSingleRand ∧ S.c = 4 ∧ S.Rel s₀ s₀ := by
  intro _ p₂ s₀
  let p₁ : Program exFullSig Basis.standard 2 := [.jump 1, .rand 0 0, .halt]
  let hS₂ : ∀ {a b : State Unit 2} {dst src}, a = b → p₁[a.pc]? = some (.rand dst src) →
      Fits 4 (a.data.regs src) → ∃ s₂a ka dst' src', DetReach 4 p₂ (frontierOf a) b s₂a ka ∧
        p₂[s₂a.pc]? = some (.rand dst' src') ∧ s₂a.data.regs src' = a.data.regs src ∧
        Fits 4 (s₂a.data.regs src') ∧ ∀ j : Fin (a.data.regs src + 1), ∃ s₂' kb, ka + 1 + kb ≤ 2 ∧
          DetReach 4 p₂ (frontierOf a) ⟨s₂a.pc + 1, s₂a.data.set dst' j.val⟩ s₂' kb ∧
          ⟨a.pc + 1, a.data.set dst j.val⟩ = s₂' := by
    rintro ⟨ap, ad⟩ _ dst src rfl hg hf
    dsimp only at hg hf ⊢
    rcases ap with _ | _ | _ | _
    · simp [p₁] at hg
    · obtain ⟨rfl, rfl⟩ : 0 = dst ∧ 0 = src := by simpa [p₁] using hg
      exact ⟨⟨1, ad⟩, 0, 0, 0, .refl le_rfl, rfl, rfl, hf,
        fun j => ⟨⟨2, ad.set 0 j.val⟩, 0, by decide, .refl le_rfl, rfl⟩⟩
    all_goals simp [p₁] at hg
  let S₂ : StepSimCore 4 4 p₁ p₂ :=
    { Rel := Eq, peakOk := fun _ => True, peakOk_anti := fun _ _ => trivial, peakMap := id
      peakMap_mono := monotone_id, c := 2, c_pos := by decide, q := 0, q_lt_one := zero_lt_one
      frontier_le := fun h => h ▸ le_rfl
      det_step := fun {a a' _} hr hs _ => by
        subst hr
        rcases h : a.pc with _ | _ | _ | _
        · have ha' : ⟨1, a.data⟩ = a' := by simpa [step, p₁, h] using hs
          subst ha'
          exact ⟨⟨1, a.data⟩, 1, le_rfl, by decide,
            .step le_sup_left (by simp [step, p₂, h]) (.refl le_sup_right), rfl⟩
        all_goals simp [step, p₁, h] at hs
      rand_step := fun hr hg hf _ => by
        obtain ⟨_, _, _, _, x₁, x₂, x₃, x₄, x₅⟩ := hS₂ hr hg hf
        exact GeomExec.of_singleRand x₁ x₂ x₃ x₄ x₅ }
  exact ⟨exPreSim.toStepSimCore.compSingleRandLeft S₂ fun hr hg hf _ => exPre_singleRand hr hg hf,
    StepSimCore.IsSingleRand.comp (fun hr hg hf _ => exPre_singleRand hr hg hf)
      (fun hr hg hf _ => hS₂ hr hg hf), rfl, s₀, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩

private def exThirdRel (a b : State Unit 2) : Prop :=
  a.data = b.data ∧ a.data.regs 0 = 0 ∧ a.data.regs 1 = 2 ∧
    ((a.pc = 0 ∧ b.pc = 0) ∨ (a.pc = 1 ∧ b.pc = 1) ∨ (a.pc = 2 ∧ b.pc = 4))

private theorem exThird_rand_step {a b : State Unit 2} {dst src : Fin 2} (hr : exThirdRel a b)
    (hg : ([.jump 1, .rand 0 0, .halt] : Program exFullSig Basis.standard 2)[a.pc]? =
      some (.rand dst src)) :
    GeomExec (σ := exFullSig) (B := Basis.standard) 4
      [.jump 1, .rand 0 1, .branch (.eq 0 1) 1, .op (.const 0 0), .halt]
      b (frontierOf a) 3 (1 / 3) (ProbComp.unifFin (a.data.regs src)).eval
      (fun j s' => exThirdRel ⟨a.pc + 1, a.data.set dst j.val⟩ s') := by
  obtain ⟨hd, hd0, hd1, ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩⟩ := hr
  · simp [h1] at hg
  · obtain ⟨rfl, rfl⟩ : 0 = dst ∧ 0 = src := by simpa [h1] using hg
    have hge : GeomExec (σ := exFullSig) (B := Basis.standard) 4
        [.jump 1, .rand 0 1, .branch (.eq 0 1) 1, .op (.const 0 0), .halt]
        ⟨1, a.data⟩ (frontierOf a) 3 (1 / 3) (ProbComp.unifFin 0).eval
        fun j s' => exThirdRel ⟨a.pc + 1, a.data.set 0 j.val⟩ s' :=
      (ex_third_geom a.data hd0 hd1).mono le_rfl le_rfl fun _ _ heq =>
        ⟨Data.ext (by simp [heq, Data.set, hd0]) (by simp [heq, Data.set]),
          by simp [Data.set], by simp [Data.set, hd1],
          Or.inr (Or.inr ⟨by simp [h1], by simp [heq]⟩)⟩
    have hb : b = ⟨1, a.data⟩ := by
      cases b
      simp_all
    subst hb
    generalize a.data.regs 0 = k at hd0 ⊢
    exact hd0 ▸ hge
  · simp [h1] at hg

private noncomputable def exThirdSim :
    StepSim (σ₁ := exFullSig) (σ₂ := exFullSig) (B₁ := Basis.standard) (B₂ := Basis.standard)
      (r₁ := 2) (r₂ := 2) 4 4
      [.jump 1, .rand 0 0, .halt]
      [.jump 1, .rand 0 1, .branch (.eq 0 1) 1, .op (.const 0 0), .halt] :=
  { Rel := exThirdRel, peakOk := fun _ => True, peakOk_anti := fun _ _ => trivial, peakMap := id
    peakMap_mono := monotone_id, c := 3, c_pos := by decide, q := 1 / 3, cHalt := 1, ExitRel := Eq
    q_lt_one := (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
      (by norm_num)
    frontier_le := fun ⟨hd, _⟩ t => by simp [frontierOf, hd]
    det_step := fun {a a' _} ⟨hd, hd0, hd1, hpc⟩ hs _ => by
      rcases hpc with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · have ha' : a' = ⟨1, a.data⟩ := by simpa [step, h1] using hs.symm
        subst ha'
        exact ⟨⟨1, a.data⟩, 1, le_rfl, by decide,
          .step (fun t => by simp [frontierOf, ← hd]) (by simp [step, h2, ← hd])
            (.refl le_sup_right), rfl, hd0, hd1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      all_goals simp [step, h1] at hs
    rand_step := fun hr hg _ _ => exThird_rand_step hr hg
    halt_step := fun ⟨hd, _, _, hpc⟩ hs _ => by
      obtain ⟨hg, rfl⟩ := step_eq_halt_iff.mp hs
      rcases hpc with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
      · simp [h1] at hg
      · simp [h1] at hg
      · exact ⟨_, .halt (by simp [h2]) ⟨rfl, fun t => by simp [frontierOf, hd]⟩,
          congrArg Data.addressSpaces hd⟩ }

private example :
    let p₀ : Program exFullSig Basis.standard 2 := [.rand 0 0, .halt]
    let p₁ : Program exFullSig Basis.standard 2 := [.jump 1, .rand 0 0, .halt]
    let p₂ : Program exFullSig Basis.standard 2 :=
      [.jump 1, .rand 0 1, .branch (.eq 0 1) 1, .op (.const 0 0), .halt]
    let p₃ : Program exFullSig Basis.standard 2 :=
      [.jump 1, .rand 0 1, .branch (.eq 0 1) 1, .op (.const 0 0), .jump 5, .halt]
    let s₀ : State Unit 2 := ⟨0, (Data.init fun _ => AddressSpace.empty 4).set 1 2⟩
    (∃ S : StepSim 4 4 p₁ p₃, S.c = 6 ∧ S.q = 1 / 3 ∧ S.cHalt = 2 ∧ S.Rel s₀ s₀) ∧
    (∃ S : StepSim 4 4 p₀ p₂, S.c = 6 ∧ S.q = 1 / 3 ∧ S.cHalt = 1 ∧ S.Rel s₀ s₀) := by
  intro _ _ p₂ p₃ s₀
  let S₃ : StepSim 4 4 p₂ p₃ :=
    { Rel := Eq, peakOk := fun _ => True, peakOk_anti := fun _ _ => trivial, peakMap := id
      peakMap_mono := monotone_id, c := 2, c_pos := by decide, q := 0, q_lt_one := zero_lt_one
      cHalt := 2, ExitRel := Eq, frontier_le := fun h => h ▸ le_rfl
      det_step := fun {a a' _} hr hs _ => by
        subst hr
        have hstep : step 4 p₃ a = .next a' := by
          rcases h : a.pc with _ | _ | _ | _ | _ | _ <;> simp [step, p₂, h] at hs
          all_goals simpa [step, p₃, h] using hs
        exact ⟨a', 1, le_rfl, by decide, .step le_sup_left hstep (.refl le_sup_right), rfl⟩
      rand_step := fun {a _ dst src} hr hg hf _ => by
        subst hr
        cases a with
        | mk ap ad =>
          dsimp only at hg hf ⊢
          rcases ap with _ | _ | _ | _ | _ | _
          · simp [p₂] at hg
          · obtain ⟨rfl, rfl⟩ : 0 = dst ∧ 1 = src := by simpa [p₂] using hg
            exact GeomExec.of_singleRand (s_a := ⟨1, ad⟩) (.refl le_rfl) rfl rfl hf
              fun j => ⟨⟨2, ad.set 0 j.val⟩, 0, by decide, .refl le_rfl, rfl⟩
          all_goals simp [p₂] at hg
      halt_step := fun {a _ _} hr hs _ => by
        subst hr
        obtain ⟨hg, rfl⟩ := step_eq_halt_iff.mp hs
        rcases h : a.pc with _ | _ | _ | _ | _ | _ <;> simp [p₂, h] at hg
        exact ⟨_, .jump (target := 5) (by simp [p₃, h]) (.halt rfl ⟨rfl, le_rfl⟩), rfl⟩ }
  have hr2 : exThirdSim.Rel s₀ s₀ :=
    ⟨rfl, by simp [s₀, Data.set, Data.init], by simp [s₀, Data.set], Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨⟨exThirdSim.compStrictRight S₃ rfl, rfl, rfl, rfl, s₀, hr2, rfl⟩,
    ⟨exPreSim.compSingleRandLeft exThirdSim fun hr hg hf _ => exPre_singleRand hr hg hf,
      rfl, rfl, rfl, s₀, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, hr2⟩⟩

end Examples

end Cslib.WordRAM.AddressSpace

end
