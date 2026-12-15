/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeJobPrefix
public import CslibFrontier.Computability.WordRAM.Trace.JobEmission
import all CslibFrontier.Computability.WordRAM.Trace.NativeJobPrefix
import all CslibFrontier.Computability.WordRAM.Trace.JobIssuance

/-! # Exact native entry counts after public job emission -/

public section

namespace Cslib.WordRAM.RegisterTrace.BinaryChoice

open Jobs Cslib.Probability

/-- Give each accepted path the weight of its decoded jobs. Failure and rejection have
weight zero. -/
@[expose] def pathWeight {r : ℕ} {M : Type*} [Zero M] (cap : ℕ) (weight : List (List Bool) → M)
    (z : Option (JobPath r)) : M :=
  z.elim 0 (fun y => (y.accepted cap).elim 0 weight)

/-- A rejecting halt contributes nothing, even if some jobs have already been issued. -/
theorem pathWeight_halt_zero {r : ℕ} {M : Type*} [Zero M] (cap : ℕ)
    (weight : List (List Bool) → M) (cs : List Command) :
    pathWeight (r := r) cap weight (some ⟨.halt 0, cs⟩) = 0 := by
  simp [pathWeight, JobPath.accepted]

private theorem nativeJobs_halt_after_code {B : Basis} {r w pc fuel : ℕ}
    {p : List (Instruction B r)} {c : Code B r} {x : Data r} {out : Fin r}
    {m : ProbComp (Data r × ℕ)}
    (hRun : ExecRand w c x m)
    (hCode : Cslib.Program.Contains p pc ((c.assemble pc).map Instruction.native))
    (hHalt : p[pc + c.size]? = some (.native (.halt out)))
    (hFuel : ∀ z ∈ m.support, z.2 + 1 ≤ fuel) :
    nativeJobs w p fuel (.running ⟨pc, x⟩) =
      (fun z => some (⟨.halt (z.1.regs out), []⟩ : JobPath r)) <$> m := by
  rw [nativeJobs_assemble_prefix hRun hCode (fun z hz => (Nat.le_succ _).trans (hFuel z hz))]
  rw [← bind_pure_comp]
  apply OracleComp.bind_congr_on_support
  intro z hz
  have he : (erase p)[pc + c.size]? = some (.halt out) := getElem?_erase_native hHalt
  have hs : stepRand w (erase p) (.running ⟨pc + c.size, z.1⟩) =
      pure (.halted (z.1.regs out) z.1) := stepRand_halt he
  have ht : fuel - z.2 = (fuel - z.2 - 1) + 1 := by have := hFuel z hz; omega
  rw [ht, nativeJobs_native_pure hHalt hs, nativeJobs_halted_empty]

private theorem sum_true_weight {M : Type*} [AddCommMonoid M] (k : M) (xs : List Bool) :
    (xs.map fun b => if b then k else 0).sum = xs.count true • k := by
  induction xs with
  | nil => simp
  | cons b xs ih => cases b <;> simp [ih, add_nsmul, add_comm]

/-- An ordinary native evaluator at its real label contributes its exact fair-choice
count with the given already-issued commands. -/
theorem sum_nativeJobs_with_issued {B : Basis} {M : Type*} [AddCommMonoid M]
    {r w pc fuel T d cap n : ℕ} {p : List (Instruction B r)}
    {y : Data r} {entry : Code B r} {out : Fin r} {ok : Data r → Prop} {law : PMF Bool}
    (jobs : List (List Bool)) (weight : List (List Bool) → M)
    (hCap : ∀ j ∈ jobs, j.length ≤ cap)
    (hCode : Cslib.Program.Contains p pc ((entry.assemble pc).map Instruction.native))
    (hHalt : p[pc + entry.size]? = some (.native (.halt out)))
    (hEntry : ExecRandLaw w entry y ok T d (fun z => decide (z.regs out = 1)) law)
    (hDepth : AtDepth d (codeComp w entry y))
    (hMass : law true = (n : ENNReal) / 2 ^ d) (hClock : T + 1 ≤ fuel) :
    ((OracleComp.interpret (spec := unifSpec) answers
      ((Option.map fun z => (⟨z.result, encode jobs ++ z.commands⟩ : JobPath r)) <$>
        nativeJobs w p fuel (.running ⟨pc, y⟩))).map
        (pathWeight cap weight)).sum =
      n • weight jobs := by
  obtain ⟨m, hRun, _, hSup, hEval⟩ := hEntry
  let accept : Data r × ℕ → Bool := fun z => decide (z.1.regs out = 1)
  have hLaw : (accept <$> m).eval = law := hEval
  have hd : AtDepth d m := hRun.codeComp_eq ▸ hDepth
  have hCount := (hd.map accept).eval_mul_eq_count true
  rw [hLaw, hMass, ENNReal.div_mul_cancel (by simp) (by simp)] at hCount
  let xs := OracleComp.interpret (spec := unifSpec) answers m
  have hOcc : (xs.map accept).count true = n := by
    rw [OracleComp.interpret_map] at hCount
    exact_mod_cast hCount.symm
  rw [nativeJobs_halt_after_code hRun hCode hHalt
    (fun z hz => by have := (hSup z hz).2; omega)]
  simp only [Functor.map_map, OracleComp.interpret_map]
  change (List.map _ (List.map _ _)).sum = _
  rw [List.map_map]
  have heq (z : Data r × ℕ) :
      (some (⟨.halt (z.1.regs out), encode jobs⟩ : JobPath r)).elim 0
        (fun j => (j.accepted cap).elim 0 weight) =
      (if accept z then weight jobs else 0) := by
    have he := decode_encode cap jobs hCap
    have hV : accept z = decide (z.1.regs out = 1) := rfl
    rw [Option.elim_some, JobPath.accepted, hV]
    cases h : z.1.regs out with
    | zero => simp
    | succ a =>
      cases a with
      | zero => simp [he]
      | succ a => simp
  change (xs.map (fun z => (some (⟨.halt (z.1.regs out), encode jobs ++ []⟩ : JobPath r)).elim
    0 (fun j => (j.accepted cap).elim 0 weight))).sum = _
  simp only [List.append_nil, heq]
  have hMap := List.map_map (f := accept) (g := fun b : Bool => if b then weight jobs else 0)
    (l := xs)
  change _ = xs.map (fun z => if accept z then weight jobs else 0) at hMap
  rw [← hMap]
  rw [sum_true_weight, hOcc]

/-- A continuation after a tally reuses its exact entry count whenever the
tally preserves its input bank. The previously issued jobs contribute once. -/
theorem jobMass_entry_with_issued {r s w pc T d cap n : ℕ} {p : List (Instruction .exact r)}
    {entry : Code .exact s} {out : Fin s} {ok : Data s → Prop} {law : PMF Bool} {x : Data s}
    (bank : Fin s ↪ Fin r) (jobs : List (List Bool)) (weight : List (List Bool) → ℤ)
    (hCap : ∀ j ∈ jobs, j.length ≤ cap)
    (hCode : Cslib.Program.Contains p pc (((entry.rename bank).assemble pc).map Instruction.native))
    (hHalt : p[pc + (entry.rename bank).size]? = some (.native (.halt (bank out))))
    (hEntry : ExecRandLaw w entry x ok T d (fun z => decide (z.regs out = 1)) law)
    (hDepth : AtDepth d (codeComp w entry x)) (hMass : law true = (n : ENNReal) / 2 ^ d) :
    ∀ (y : Data r) (t : ℕ), T + 1 ≤ t → y.comap bank = x →
      jobMass w p (fun o => pathWeight cap weight
        (o.map fun z => ⟨z.result, encode jobs ++ z.commands⟩)) t pc y = n * weight jobs := by
  rintro y t ht rfl
  have h := sum_nativeJobs_with_issued jobs weight hCap hCode hHalt
    (hEntry.rename bank.injective) (hEntry.atDepth_rename bank.injective hDepth) hMass ht
  rw [nsmul_eq_mul] at h
  simpa only [jobMass, pathWeight, OracleComp.interpret_map, List.map_eq_map, List.map_map,
    Function.comp_def] using h

/-- The actual completed weighted paths after an issuing prefix. An ordinary native
entry evaluator has exact fair depth; each successful entry path keeps precisely the
same privately issued jobs and contributes their weight once. -/
theorem sum_nativeJobs_after_emission {B : Basis} {M : Type*} [AddCommMonoid M]
    {r w pc cost fuel T d cap n : ℕ} {p : List (Instruction B r)} {s : State r}
    {y : Data r} {entry : Code B r} {out : Fin r} {ok : Data r → Prop} {law : PMF Bool}
    (jobs : List (List Bool)) (weight : List (List Bool) → M)
    (hIssue : Emission w p s ⟨pc, y⟩ cost (encode jobs))
    (hCap : ∀ j ∈ jobs, j.length ≤ cap)
    (hCode : Cslib.Program.Contains p pc ((entry.assemble pc).map Instruction.native))
    (hHalt : p[pc + entry.size]? = some (.native (.halt out)))
    (hEntry : ExecRandLaw w entry y ok T d (fun z => decide (z.regs out = 1)) law)
    (hDepth : AtDepth d (codeComp w entry y))
    (hMass : law true = (n : ENNReal) / 2 ^ d) (hClock : cost + T + 1 ≤ fuel) :
    ((OracleComp.interpret (spec := unifSpec) answers
      (nativeJobs w p fuel (.running s))).map
        (pathWeight cap weight)).sum =
      n • weight jobs := by
  have hf : fuel = cost + (fuel - cost) := by omega
  conv_lhs => rw [hf]
  rw [hIssue.nativeJobs_eq]
  exact sum_nativeJobs_with_issued jobs weight hCap hCode hHalt hEntry hDepth hMass
    (by omega)

end Cslib.WordRAM.RegisterTrace.BinaryChoice
