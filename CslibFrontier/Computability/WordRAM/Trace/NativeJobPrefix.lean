/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BinaryJobs
public import CslibFrontier.Computability.WordRAM.Randomized.Structured
public import CslibFrontier.Computability.WordRAM.Randomized.SampleBits
public import CslibFrontier.Computability.WordRAM.Trace.BinaryPathCount
import CslibFrontier.Languages.Probabilistic.QueriesWith
import all CslibFrontier.Computability.WordRAM.Trace.BinaryJobs
import all CslibFrontier.Computability.WordRAM.Randomized.Structured

/-! # Exact native prefix composition for job-issuing public programs -/

public section

/-- Fetch an instruction at a fixed offset inside a contained program block. -/
theorem Cslib.Program.Contains.fetch {α : Type*} {program block : List α} {pc : ℕ}
    (h : Cslib.Program.Contains program pc block) (i : ℕ) (hi : i < block.length := by simp) :
    program[pc + i]? = some block[i] := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

namespace Cslib.WordRAM.RegisterTrace.BinaryChoice

open Jobs Cslib.Probability

private theorem getElem?_erase_native {B : Basis} {r : ℕ}
    {p : List (Instruction B r)} {pc : ℕ} {i : Instr B r}
    (h : p[pc]? = some (.native i)) : (erase p)[pc]? = some i := by
  simp only [getElem?_erase, h, Option.map_some, Instruction.erase_native]

private abbrev jobFlatMachine (w : ℕ) (B : Basis) (r : ℕ) :
    Cslib.Program.FlatMachine (instructionSet w B r) where
  Instr := Instruction B r
  op
    | .inl o => .native (.op o)
    | .inr (d, s) => .native (.rand d s)
  goto i := .native (.jump i)
  jumpIf t i := .native (.branch t i)
  Step p s t := Next w (erase p) ⟨s.1, s.2⟩ ⟨t.1, t.2⟩
  step_op := by
    intro p pc op x y hp h
    cases op with
    | inl op => exact step_op (s := ⟨pc, x⟩) (getElem?_erase_native hp) h
    | inr args => cases h
  step_goto hp := step_jump (getElem?_erase_native hp)
  step_jumpIf_pos := by
    intro p pc target cond x hp h
    change cond.Holds x at h
    simpa only [Next, h, ↓reduceIte] using
      step_branch (w := w) (s := ⟨pc, x⟩) (getElem?_erase_native hp)
  step_jumpIf_neg := by
    intro p pc target cond x hp h
    change ¬cond.Holds x at h
    simpa only [Next, h, ↓reduceIte] using
      step_branch (w := w) (s := ⟨pc, x⟩) (getElem?_erase_native hp)

private theorem nativeJobs_native_bind {B : Basis} {r w pc length : ℕ}
    {p : List (Jobs.Instruction B r)}
    {x : Data r} {i : Instr B r} (hi : p[pc]? = some (.native i)) :
    nativeJobs w p (length + 1) (.running ⟨pc, x⟩) =
      (stepRand w (Jobs.erase p) (.running ⟨pc, x⟩) >>= nativeJobs w p length) := by
  simp only [nativeJobs, view, emitAt, Jobs.emit, hi, bind_pure_comp]
  have he : Option.map (@prepend r []) = id := by
    funext z
    cases z with
    | none => rfl
    | some x => cases x; rfl
  rw [he]
  simp only [id_map]

private theorem nativeJobs_native_pure {B : Basis} {r w pc length : ℕ}
    {p : List (Jobs.Instruction B r)}
    {x : Data r} {i : Instr B r} {next : RandCfg r} (hi : p[pc]? = some (.native i))
    (hn : stepRand w (Jobs.erase p) (.running ⟨pc, x⟩) = pure next) :
    nativeJobs w p (length + 1) (.running ⟨pc, x⟩) = nativeJobs w p length next := by
  rw [nativeJobs_native_bind hi, hn, pure_bind]

private theorem nativeJobs_halted_empty {B : Basis} {r : ℕ} (w : ℕ)
    (p : List (Jobs.Instruction B r)) (length result : ℕ) (data : Data r) :
    nativeJobs w p length (.halted result data) = pure (some ⟨.halt result, []⟩) := by
  induction length with
  | zero => rfl
  | succ length ih =>
    simp only [nativeJobs, view, emitAt, stepRand_halted, pure_bind, ih, Option.map_some,
      prepend, List.nil_append]

/-! ### Weights of native paths

The total is a sum over paths, without normalizing by the number of random
choices. A deterministic step preserves that sum and a fair bit adds two sums.
The following rules apply to both register and multiword multiplicities. -/

section
variable {r w pc entry : ℕ} {program : List (Instruction .exact r)}
  {draw one zero ptr : Fin r} {M : Type*} [AddCommMonoid M]

/-- The total weight of all paths from a running native job program. -/
@[expose] noncomputable def jobMass (w : ℕ) (p : List (Instruction .exact r))
    (f : Option (JobPath r) → M) (t pc : ℕ) (x : Data r) : M :=
  ((OracleComp.interpret (spec := unifSpec) answers
    (nativeJobs w p t (.running ⟨pc, x⟩))).map f).sum

namespace jobMass

/-- Execute a fixed prefix while keeping enough fuel for its continuation. -/
theorem split_fuel {budget cost fuel : ℕ} (h : budget + cost ≤ fuel) :
    ∃ t, fuel = t + cost ∧ budget ≤ t :=
  ⟨fuel - cost, by omega, by omega⟩

/-- One iteration of a fixed-cost loop leaves the same exit and continuation budgets. -/
theorem loop_fuel {budget cost remaining exit fuel : ℕ}
    (h : budget + cost * (remaining + 1) + exit ≤ fuel) :
    ∃ t, fuel = t + cost ∧ budget + cost * remaining + exit ≤ t := by
  rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm _ cost] at h
  exact split_fuel h

theorem op (f : Option (JobPath r) → M) (x : Data r) (t : ℕ) {o : Op .exact r} {y : Data r}
    (h : program[pc]? = some (.native (.op o))) (he : o.eval w x = some y) :
    jobMass w program f (t + 1) pc x = jobMass w program f t (pc + 1) y := by
  unfold jobMass
  rw [nativeJobs_native_pure h (stepRand_op (s := ⟨pc, x⟩) (getElem?_erase_native h) he)]

theorem exactBin (f : Option (JobPath r) → M) (x : Data r) (t : ℕ)
    {bin : BinOp} {dst i j : Fin r} {a : ℕ}
    (h : program[pc]? = some (.native (.op (.exactBin bin dst i j))))
    (he : bin.evalExact (x.regs i) (x.regs j) = some a) (hf : Fits w a) :
    jobMass w program f (t + 1) pc x = jobMass w program f t (pc + 1) (x.set dst a) := by
  apply op f x t h
  rw [Op.eval_exactBin, he]
  exact Data.put_of_fits hf

theorem branch (f : Option (JobPath r) → M) (x : Data r) (t : ℕ) {c : Cond r}
    (h : program[pc]? = some (.native (.branch c entry))) :
    jobMass w program f (t + 1) pc x =
      jobMass w program f t (if c.Holds x then entry else pc + 1) x := by
  unfold jobMass
  rw [nativeJobs_native_bind h, stepRand_branch (s := ⟨pc, x⟩) (getElem?_erase_native h),
    pure_bind]

theorem branch_lt {i j : Fin r} (f : Option (JobPath r) → M) (x : Data r) (t : ℕ)
    (h : program[pc]? = some (.native (.branch (.lt i j) entry))) :
    jobMass w program f (t + 1) pc x =
      jobMass w program f t (if x.regs i < x.regs j then entry else pc + 1) x :=
  branch f x t h

theorem branch_eq {i j : Fin r} (f : Option (JobPath r) → M) (x : Data r) (t : ℕ)
    (h : program[pc]? = some (.native (.branch (.eq i j) entry))) :
    jobMass w program f (t + 1) pc x =
      jobMass w program f t (if x.regs i = x.regs j then entry else pc + 1) x :=
  branch f x t h

theorem jump (f : Option (JobPath r) → M) (x : Data r) (t : ℕ)
    (h : program[pc]? = some (.native (.jump entry))) :
    jobMass w program f (t + 1) pc x = jobMass w program f t entry x := by
  unfold jobMass
  rw [nativeJobs_native_pure h (stepRand_jump (s := ⟨pc, x⟩) (getElem?_erase_native h))]

theorem coin (f : Option (JobPath r) → M) (x : Data r) (t : ℕ)
    (h : program[pc]? = some (.native (.rand draw one)))
    (hu : x.regs one = 1) (hw : Fits w 1) :
    jobMass w program f (t + 1) pc x =
      jobMass w program f t (pc + 1) (x.set draw 0) +
      jobMass w program f t (pc + 1) (x.set draw 1) := by
  have hc : stepRand w (erase program) (.running ⟨pc, x⟩) = (do
      let b ← ProbComp.unifFin 1
      pure (.running ⟨pc + 1, x.set draw b.val⟩)) := by
    rw [stepRand_rand_of_fits (s := ⟨pc, x⟩) (getElem?_erase_native h) (hu.symm ▸ hw)]
    generalize he : x.regs one = upper
    rw [he.symm.trans hu]
  unfold jobMass
  rw [nativeJobs_native_bind h, hc]
  simp only [bind_assoc, pure_bind, OracleComp.interpret_bind, ProbComp.unifFin,
    OracleComp.interpret_query, answers_one, List.bind_eq_flatMap, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_append, List.sum_append]
  rfl

/-- Draw a bit and branch on it. The zero path falls through and the one path jumps. -/
theorem coin_branch (f : Option (JobPath r) → M) (x : Data r) (t : ℕ)
    (h : program[pc]? = some (.native (.rand draw one)))
    (hb : program[pc + 1]? = some (.native (.branch (.lt zero draw) entry)))
    (hu : x.regs one = 1) (hz : x.regs zero = 0) (hzd : zero ≠ draw) (hw : Fits w 1) :
    jobMass w program f (t + 2) pc x =
      jobMass w program f t (pc + 2) (x.set draw 0) +
      jobMass w program f t entry (x.set draw 1) := by
  rw [coin _ _ _ h hu hw, branch_lt _ _ _ hb, branch_lt _ _ _ hb]
  simp only [Data.set_regs, Function.update_self, Function.update_of_ne hzd, hz,
    lt_self_iff_false, ↓reduceIte, Nat.zero_lt_one]

theorem halt (f : Option (JobPath r) → M) (x : Data r) (t : ℕ)
    (h : program[pc]? = some (.native (.halt zero))) (hz : x.regs zero = 0)
    (hr : f (some ⟨.halt 0, []⟩) = 0) :
    jobMass w program f (t + 1) pc x = 0 := by
  unfold jobMass
  rw [nativeJobs_native_bind h, stepRand_halt (s := ⟨pc, x⟩) (getElem?_erase_native h),
    pure_bind, nativeJobs_halted_empty, hz]
  simp [OracleComp.interpret_pure, hr]

theorem increment_jump (f : Option (JobPath r) → M) (x : Data r) (t : ℕ)
    (h : program[pc]? = some (.native (.op (.exactBin .add ptr ptr one))))
    (hj : program[pc + 1]? = some (.native (.jump entry)))
    (hu : x.regs one = 1) (hf : Fits w (x.regs ptr + 1)) :
    jobMass w program f (t + 2) pc x =
      jobMass w program f t entry (x.set ptr (x.regs ptr + 1)) := by
  rw [exactBin f x _ h (by simp [hu, BinOp.evalExact]) hf, jump f _ _ hj]

end jobMass
end

private abbrev JobConfig (r : ℕ) := RandCfg r × Option (List Command)

private def jobStep {B : Basis} {r : ℕ} (w : ℕ) (p : List (Instruction B r)) :
    JobConfig r → ProbComp (JobConfig r)
  | (c, none) => pure (c, none)
  | (c, some prev) =>
    match emitAt p (view c) with
    | none => pure (c, none)
    | some now => (fun d => (d, some (prev ++ now))) <$> stepRand w (erase p) c

private theorem jobStep_native {B : Basis} {r w pc : ℕ}
    {p : List (Instruction B r)} {i : Instr B r} (x : Data r)
    (hi : p[pc]? = some (.native i)) :
    jobStep w p (.running ⟨pc, x⟩, some []) =
      (fun d => (d, some [])) <$> stepRand w (erase p) (.running ⟨pc, x⟩) := by
  simp only [jobStep, view, emitAt, emit, hi, List.nil_append]

private abbrev jobRandMachine (w : ℕ) (B : Basis) (r : ℕ) :
    Cslib.Program.RandomizedFlatMachine (evalGenericOp w) (jobFlatMachine w B r) where
  Config := JobConfig r
  running pc x := (.running ⟨pc, x⟩, some [])
  step := jobStep w
  step_op := by
    intro p pc op x m hp h
    cases op with
    | inl op =>
      cases he : op.eval w x with
      | none => simp [evalGenericOp, he] at h
      | some y =>
        simp only [evalGenericOp, he, Option.map_some, Option.some.injEq] at h
        subst m
        rw [jobStep_native x hp, stepRand_op (s := ⟨pc, x⟩) (getElem?_erase_native hp) he]
        simp only [map_pure]
    | inr regs =>
      obtain ⟨dst, src⟩ := regs
      by_cases hfit : Fits w (x.regs src)
      · simp only [evalGenericOp, hfit, ↓reduceIte, Option.some.injEq] at h
        subst m
        rw [jobStep_native x hp, stepRand_rand_of_fits (s := ⟨pc, x⟩)
          (getElem?_erase_native hp) hfit]
        simp only [← bind_pure_comp, bind_assoc, pure_bind]
      · simp [evalGenericOp, hfit] at h
  step_goto := by
    intro p pc label x hp
    rw [jobStep_native x hp, stepRand_jump (s := ⟨pc, x⟩) (getElem?_erase_native hp)]
    simp only [map_pure]
  step_jumpIf_pos := by
    intro p pc label t x hp h
    change t.Holds x at h
    rw [jobStep_native x hp, stepRand_branch (s := ⟨pc, x⟩) (getElem?_erase_native hp)]
    simp only [h, ↓reduceIte, map_pure]
  step_jumpIf_neg := by
    intro p pc label t x hp h
    change ¬t.Holds x at h
    rw [jobStep_native x hp, stepRand_branch (s := ⟨pc, x⟩) (getElem?_erase_native hp)]
    simp only [h, ↓reduceIte, map_pure]

private def jobFinish {r : ℕ} (c : JobConfig r) : Option (JobPath r) :=
  c.2.map fun es => ⟨view c.1, es⟩

private theorem jobRun_failed {B : Basis} {r : ℕ} (w : ℕ) (p : List (Instruction B r))
    (t : ℕ) (c : RandCfg r) :
    (jobRandMachine w B r).run p t (c, none) = pure (c, none) := by
  induction t with
  | zero => exact Cslib.Program.RandomizedFlatMachine.run_zero ..
  | succ t ih =>
    rw [Cslib.Program.RandomizedFlatMachine.run_succ]
    change (pure (c, none) >>= _) = _
    rwa [pure_bind]

private theorem jobRun_finish {B : Basis} {r : ℕ} (w : ℕ) (p : List (Instruction B r))
    (t : ℕ) (c : RandCfg r) (before : List Command) :
    jobFinish <$> (jobRandMachine w B r).run p t (c, some before) =
      (Option.map (prepend before)) <$> nativeJobs w p t c := by
  induction t generalizing c before with
  | zero =>
    simp only [Cslib.Program.RandomizedFlatMachine.run_zero, nativeJobs, map_pure, jobFinish,
      Option.map_some, prepend, List.append_nil]
  | succ t ih =>
    rw [Cslib.Program.RandomizedFlatMachine.run_succ, nativeJobs]
    change jobFinish <$> (jobStep w p (c, some before) >>= _) = _
    unfold jobStep
    cases he : emitAt p (view c) with
    | none => simp only [he, pure_bind, jobRun_failed, jobFinish, Option.map_none, map_pure]
    | some now =>
      simp only [he, ← bind_pure_comp, bind_assoc, pure_bind]
      apply congrArg (fun f => stepRand w (erase p) c >>= f)
      funext d
      rw [bind_pure_comp, ih]
      simp only [← bind_pure_comp, Option.map_map]
      have heq : @prepend r (before ++ now) = prepend before ∘ prepend now := by
        funext z
        cases z
        simp only [prepend, Function.comp_apply, List.append_assoc]
      rw [heq]

private theorem nativeJobs_via_run {B : Basis} {r : ℕ} (w : ℕ)
    (p : List (Instruction B r)) (t : ℕ) (c : RandCfg r) :
    nativeJobs w p t c = jobFinish <$> (jobRandMachine w B r).run p t (c, some []) := by
  rw [jobRun_finish]
  have h : Option.map (@prepend r []) = id := by
    funext o
    cases o with
    | none => rfl
    | some z =>
      cases z
      rfl
  rw [h, id_map]

private theorem assemble_jobs_eq {B : Basis} {r : ℕ} (w : ℕ) (c : Code B r) (pc : ℕ) :
    Cslib.Program.Code.assemble (jobFlatMachine w B r) c pc =
      (c.assemble pc).map Instruction.native := by
  induction c generalizing pc <;>
    simp only [Cslib.Program.Code.assemble, Code.assemble, List.map_cons,
      List.map_nil, List.map_append, *]

/-- A literal native prefix executes with its exact structured time on every path.
The job-bearing suffix starts in the resulting physical data, and only the suffix
emits private job commands. The remaining clock is charged per prefix path. -/
theorem nativeJobs_assemble_prefix {B : Basis} {r w pc T : ℕ} {c : Code B r}
    {x : Data r} {m : ProbComp (Data r × ℕ)} {p : List (Instruction B r)}
    (h : ExecRand w c x m)
    (hp : Cslib.Program.Contains p pc ((c.assemble pc).map Instruction.native))
    (hT : ∀ z ∈ m.support, z.2 ≤ T) :
    nativeJobs w p T (.running ⟨pc, x⟩) = (do
      let z ← m
      nativeJobs w p (T - z.2) (.running ⟨pc + c.size, z.1⟩)) := by
  have hasm : Cslib.Program.Contains p pc
      (Cslib.Program.Code.assemble (jobFlatMachine w B r) c pc) := by
    rwa [assemble_jobs_eq]
  have he := Cslib.Program.ExecRand.runRand_assemble (jobRandMachine w B r) h hasm hT
  rw [nativeJobs_via_run]
  change jobFinish <$> (jobRandMachine w B r).run p T
    ((jobRandMachine w B r).running pc x) = _
  rw [he]
  simp only [← bind_pure_comp, bind_assoc]
  apply congrArg (fun f => m >>= f)
  funext z
  rw [bind_pure_comp]
  exact (nativeJobs_via_run w p _ _).symm

/-- Count a job-bearing continuation over exactly one occurrence of each uniform prefix
assignment. The continuation can count private jobs or carry signed weights. Its fuel
is the remaining public clock after the actual native prefix. -/
theorem nativeJobs_sum_uniform_prefix {B : Basis} {α : Type} {M : Type*}
    [Fintype α] [Nonempty α] [AddCommMonoid M] {r w pc T d : ℕ} {c : Code B r}
    {x : Data r} {draw : ProbComp α} {p : List (Instruction B r)}
    (state : α → Data r × ℕ) (h : ExecRand w c x (state <$> draw))
    (hp : Cslib.Program.Contains p pc ((c.assemble pc).map Instruction.native))
    (hT : ∀ a ∈ draw.support, (state a).2 ≤ T)
    (hd : AtDepth d draw)
    (hlaw : draw.eval = PMF.uniformOfFintype α) (hc : Fintype.card α = 2 ^ d)
    (observe : JobPath r → M) (weight : α → M)
    (hTail : ∀ a ∈ draw.support,
      ((OracleComp.interpret (spec := unifSpec) answers
        (nativeJobs w p (T - (state a).2) (.running ⟨pc + c.size, (state a).1⟩))).map
          (fun o => o.elim 0 observe)).sum = weight a) :
    ((OracleComp.interpret (spec := unifSpec) answers (nativeJobs w p T (.running ⟨pc, x⟩))).map
      (fun o => o.elim 0 observe)).sum = ∑ a, weight a := by
  have hTime : ∀ z ∈ (state <$> draw).support, z.2 ≤ T := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
    exact hT a ha
  rw [nativeJobs_assemble_prefix h hp hTime]
  simp only [← bind_pure_comp, bind_assoc, pure_bind, OracleComp.interpret_bind,
    List.bind_eq_flatMap, List.flatMap_def, List.map_flatten, List.map_map,
    List.sum_flatten, Function.comp_def]
  rw [List.map_congr_left fun a ha =>
    hTail a (OracleComp.interpret_list_mem_supportWith (fun _ _ _ => trivial) ha)]
  exact hd.sum_map_interpret_eq_sum
    (fun a => by rw [hlaw, PMF.uniformOfFintype_apply, hc, Nat.cast_pow, Nat.cast_ofNat]) weight

end Cslib.WordRAM.RegisterTrace.BinaryChoice
