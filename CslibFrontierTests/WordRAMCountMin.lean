/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.CountMin.WordRAM.CellProbe
public import CslibFrontier.DataStructure.CountMin.WordRAM.Randomized
import Mathlib.Tactic.NormNum

/-!
# Word-RAM and Cell-Probe Count-Min Sketch Tests

Exercises:
1. Kernel-checked (`decide +kernel`) runs of the compiled flat `Basis.standard` machine program
   `subroutineCode.toStandard.code.program rAns` at relocated `base = 10` (`d = 2, w₀ = 6, M = 2,
   w = 16`) with nontrivial multiply-shift seeds `[0, 7]`, demonstrating:
   - real hash collisions (`keys 1, 2, 5` collide in row 0; `keys 1, 5` collide in both rows);
   - exact frequency recovery when at least one row avoids collision (`query 1 = 7`, `query 2 = 7`);
   - one-sided overestimation when an absent key collides in every row (`query 5 = 7 > 0`);
   - zero underestimation and exact preservation of external memory sentinels (`mem[9]`, `mem[23]`);
   - concrete instruction counts (`54` per `update`, `≤ 60` per `query`).
2. Kernel-checked (`decide +kernel`) runs of the **exact same** flat compiled program on `d = 3`
   with seeds `[0, 7, 11]` (`base = 0`), demonstrating runtime parameterization from the 3-word
   header `[3, 6, 2]` and collision resolution (`query 5 = 0` via row 2).
3. Non-vacuous end-to-end instantiation of `initRand_wordRAM_accuracy` (on dirty initial memory,
   `w = 16, base = 10, d = 3, w₀ = 6, M = 4, ε = 1 / 4`, strictly positive failure probability
   `0 < Pr[answer > 7 + (1 / 4) * 14] ≤ 1 / 8`) and `cellProbe_seq_bound` (`31` cells, `O(d)`
   probes per operation).
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.WordRAMCountMin

open Cslib Cslib.WordRAM Cslib.DataStructure Cslib.Probability
open Cslib.DataStructure.CountMin Cslib.DataStructure.CountMin.WordRAM
open scoped ENNReal

/-! ## 1. Executable flat `Basis.standard` Word-RAM runner -/

private def opProgStandard : Program .standard rCM :=
  subroutineCode.toStandard.code.program rAns

private def runToData (w : ℕ) (p : Program .standard rCM) :
    ℕ → State rCM → Option (ℕ × ℕ × Data rCM)
  | 0, _ => none
  | fuel + 1, s =>
    match step w p s with
    | .next t =>
      match runToData w p fuel t with
      | some (v, n, d) => some (v, n + 1, d)
      | none => none
    | .halt v => some (v, 1, s.data)
    | .fault => none

private def prepareOp (o : CountMinOp) (d : Data rCM) : Data rCM where
  regs i := if subroutineCode.toStandard.input i then encodeOp o i else d.regs i
  mem := d.mem

private def runOp (w fuel : ℕ) (o : CountMinOp) (d : Data rCM) : Option (ℕ × ℕ × Data rCM) :=
  runToData w opProgStandard fuel ⟨0, prepareOp o d⟩

/-! ## 2. Kernel-checked `d = 2` run at relocated `base = 10` with collisions and sentinels -/

private def initMemD2 : ℕ → ℕ
  | 9 => 999
  | 10 => 2
  | 11 => 6
  | 12 => 2
  | 13 => 0
  | 14 => 7
  | 23 => 888
  | _ => 0

private def startD2 : Data rCM where
  regs i := if i = rBase then 10 else 0
  mem := initMemD2

private def runTraceD2 : Option (List (ℕ × ℕ) × ℕ × ℕ) := do
  let (_, n1, d1) ← runOp 16 100 (.update 1 4) startD2
  let (_, n2, d2) ← runOp 16 100 (.update 2 7) d1
  let (_, n3, d3) ← runOp 16 100 (.update 1 3) d2
  let (q1, nq1, d4) ← runOp 16 100 (.query 1) d3
  let (q2, nq2, d5) ← runOp 16 100 (.query 2) d4
  let (q5, nq5, d6) ← runOp 16 100 (.query 5) d5
  let (q17, nq17, d7) ← runOp 16 100 (.query 17) d6
  pure ([(0, n1), (0, n2), (0, n3), (q1, nq1), (q2, nq2), (q5, nq5), (q17, nq17)],
    d7.mem 9, d7.mem 23)

-- Check exact answers (`q1 = 7, q2 = 7, q5 = 7` overestimation, `q17 = 0`), exact step counts
-- (`54 = 17 * 2 + 20` per update, `≤ 60 = 20 * 2 + 20` per query), and untouched sentinels.
example :
    (match runTraceD2 with
    | some ([(_, n1), (_, n2), (_, n3), (q1, nq1), (q2, nq2), (q5, nq5), (q17, nq17)], sL, sR) =>
        decide (n1 = 54 ∧ n2 = 54 ∧ n3 = 54 ∧
          q1 = 7 ∧ q2 = 7 ∧ q5 = 7 ∧ q17 = 0 ∧
          nq1 ≤ 60 ∧ nq2 ≤ 60 ∧ nq5 ≤ 60 ∧ nq17 ≤ 60 ∧
          sL = 999 ∧ sR = 888)
    | _ => false) = true := by
  decide +kernel

/-! ## 3. Same fixed flat program on `d = 3` resolving the 2-row collision on key `5` -/

private def initMemD3 : ℕ → ℕ
  | 0 => 3
  | 1 => 6
  | 2 => 2
  | 3 => 0
  | 4 => 7
  | 5 => 11
  | 18 => 777
  | _ => 0

private def startD3 : Data rCM where
  regs _ := 0
  mem := initMemD3

private def runTraceD3 : Option (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := do
  let (_, n1, d1) ← runOp 16 120 (.update 1 4) startD3
  let (_, _, d2) ← runOp 16 120 (.update 2 7) d1
  let (_, _, d3) ← runOp 16 120 (.update 1 3) d2
  let (q1, nq1, d4) ← runOp 16 120 (.query 1) d3
  let (q5, nq5, d5) ← runOp 16 120 (.query 5) d4
  pure (n1, q1, nq1, q5, nq5, d5.mem 18)

-- Adding a third row (`b₂ = 11`) resolves the collision on absent key `5` (`q5 = 0`) using the
-- exact same compiled flat program `opProgStandard`, in `71 = 17 * 3 + 20` update steps and
-- `≤ 80 = 20 * 3 + 20` query steps.
example :
    (match runTraceD3 with
    | some (n1, q1, nq1, q5, nq5, sentinel) =>
        decide (n1 = 71 ∧ q1 = 7 ∧ nq1 ≤ 80 ∧ q5 = 0 ∧ nq5 ≤ 80 ∧ sentinel = 777)
    | _ => false) = true := by
  decide +kernel

/-! ## 4. Non-vacuous end-to-end instantiation of randomized accuracy and cell-probe bounds -/

private def dirtyInit : Data rCM where
  regs i :=
    if i = rFrontier then 10
    else if i = rKey then 3
    else if i = rVal then 6
    else if i = rAns then 4
    else 0
  mem a := a % 256

private def sampleStream : List (Fin (2 ^ 6) × ℕ) :=
  [(⟨1, by decide⟩, 4), (⟨2, by decide⟩, 7), (⟨1, by decide⟩, 3)]

private def sampleQueryKey : Fin (2 ^ 6) := ⟨1, by decide⟩

-- Non-vacuous witness for `initRand_wordRAM_accuracy` with dirty initial memory (`mem a = a % 256`)
-- at `w = 16`, `base = 10`, `d = 3`, `w₀ = 6`, `M = 4`, `ε = 1 / 4` (`4 ≤ 2 ^ 4 * (1 / 4)`) on a
-- positive-frequency key (`key = 1`, `frequency = 7`, `mass = 14`): initialization halts in `267`
-- instructions (`3` `rand` calls), every supported answer satisfies `7 ≤ a` (nontrivial
-- non-underestimation), and the bad event `a > 7 + (1 / 4) * 14 = 10.5` is genuinely attained
-- (`a = 14` under the all-zero seed bank) with probability strictly in `(0, 1 / 8]`.
example :
    let prog := initRandCodeStandard.program rBase
    let initRun := runRand 16 prog (initRandSteps 3 4 + 1) (.running ⟨0, dirtyInit⟩)
    let answerDist : PMF ℕ :=
      initRun.eval.map (sketchAnswer 10 3 6 4 (by decide) sampleStream sampleQueryKey)
    let badEvent : Set ℕ := {a : ℕ | (7 : ℝ) + (1 / 4 : ℝ) * (14 : ℕ) < (a : ℝ)}
    RandHaltsWithin 16 prog ⟨0, dirtyInit⟩ 267 ∧
    RandCallsBounded 16 prog ⟨0, dirtyInit⟩ 267 3 ∧
    (∀ a ∈ answerDist.support, 7 ≤ a) ∧
    0 < (answerDist.toOuterMeasure badEvent).toReal ∧
    (answerDist.toOuterMeasure badEvent).toReal ≤ (8 : ℝ)⁻¹ := by
  intro prog initRun answerDist badEvent
  have hfit : Fits 16 (10 + sketchSpace 3 4) := by decide
  have hbdd : dirtyInit.Bounded 16 := by
    refine ⟨fun i => ?_, fun a => ?_⟩
    · fin_cases i <;> decide
    · change a % 256 < 2 ^ 16
      exact (Nat.mod_lt a (by decide)).trans (by decide)
  have hmass : Fits 16 (CountMin.mass sampleStream) := by decide
  obtain ⟨hHalt, hCalls, _, hNoUnder, hTail⟩ :=
    initRand_wordRAM_accuracy (w := 16) (base := 10) (d := 3) (w₀ := 6) (M := 4)
      (by decide) (by decide) (by decide) hfit hbdd
      (by decide) (by decide) (by decide) (by decide)
      sampleStream hmass sampleQueryKey (ε := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hDist := (initRandCode_standard_spec (w := 16) (base := 10) (d := 3) (w₀ := 6) (M := 4)
      (by decide) (by decide) (by decide) hfit hbdd
      (by decide) (by decide) (by decide) (by decide)).2.2.2
  have hfreq : CountMin.frequency sampleStream sampleQueryKey = 7 := by decide
  have hm : CountMin.mass sampleStream = 14 := by decide
  have hsteps : initRandSteps 3 4 + 1 = 267 := by decide
  refine ⟨hsteps ▸ hHalt, hsteps ▸ hCalls, ?_, ?_, ?_⟩
  · simpa only [hfreq] using hNoUnder
  · let f : (Fin 3 → Fin (2 ^ (6 - 1))) → ℕ := fun seeds =>
      CountMin.estimate (rowHashBank (by decide : 4 ≤ 6) seeds)
        (CountMin.run (rowHashBank (by decide : 4 ≤ 6) seeds) sampleStream) sampleQueryKey
    have hlaw : answerDist = (PMF.uniformOfFintype (Fin 3 → Fin (2 ^ (6 - 1)))).map f := by
      change initRun.eval.map (sketchAnswer 10 3 6 4 (by decide) sampleStream sampleQueryKey) = _
      rw [← hDist, PMF.map_comp]
      rfl
    let seeds₀ : Fin 3 → Fin (2 ^ (6 - 1)) := fun _ => ⟨0, by decide⟩
    have hf0 : f seeds₀ = 14 := by decide
    have h14_supp : 14 ∈ answerDist.support := by
      rw [hlaw, PMF.mem_support_map_iff]
      refine ⟨seeds₀, ?_, hf0⟩
      rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
      simp
    have h14_mem : (14 : ℕ) ∈ badEvent := by
      change (7 : ℝ) + (1 / 4 : ℝ) * (14 : ℕ) < (14 : ℝ)
      norm_num
    have hne0 : answerDist.toOuterMeasure badEvent ≠ 0 := by
      rw [ne_eq, PMF.toOuterMeasure_apply_eq_zero_iff]
      exact Set.not_disjoint_iff.2 ⟨14, h14_supp, h14_mem⟩
    have huniv : answerDist.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply_eq_one_iff]
      exact Set.subset_univ _
    have hneTop : answerDist.toOuterMeasure badEvent ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((answerDist.toOuterMeasure.mono (Set.subset_univ _)).trans_eq huniv)
    exact ENNReal.toReal_pos hne0 hneTop
  · simpa only [answerDist, initRun, prog, badEvent, hfreq, hm, Nat.cast_ofNat,
      show (2 ^ 3 : ℝ) = 8 by norm_num] using hTail

-- Non-vacuous witness for `cellProbe_seq_bound` (`31` cells of width `16`, `O(d)` probes/op) and
-- `cellProbe_init_probes` (`≤ 15` probes).
example :
    let hfit : Fits 16 (10 + sketchSpace 3 3) := by decide
    let ops : List CountMinOp := [.update 1 4, .update 2 7, .query 1]
    let P := cellProbeScheme (w := 16) (base := 10) (d := 3) (w₀ := 6) (M := 3)
      (by decide) (by decide) (by decide) hfit
    (P.runSeq ops).1 = ((spec 16 3 6 3 (by decide)).run (SketchState.empty 3 6 3) ops).2 ∧
    P.seqProbes ops ≤ 243 ∧
    ((implStandard (w := 16) (base := 10) (d := 3) (w₀ := 6) (M := 3)
      (by decide) (by decide) (by decide) hfit).simInit (initData 10 3 6 3)).probes
      (fun _ => 0) ≤ 15 := by
  have hfit : Fits 16 (10 + sketchSpace 3 3) := by decide
  let ops : List CountMinOp := [.update 1 4, .update 2 7, .query 1]
  have hv : (spec 16 3 6 3 (by decide)).ValidHistory (SketchState.empty 3 6 3) ops := by
    simp [ops, StateTransitionSpec.ValidHistory, spec, stepFn, SketchState.empty,
      CountMin.mass, Fits]
  obtain ⟨hEq, hPr⟩ := cellProbe_seq_bound (w := 16) (base := 10) (d := 3) (w₀ := 6) (M := 3)
    (by decide) (by decide) (by decide) hfit ops hv
  have hInit := (cellProbe_init_probes (w := 16) (base := 10) (d := 3) (w₀ := 6) (M := 3)
    (by decide) (by decide) (by decide) hfit).2
  exact ⟨hEq, hPr, hInit⟩

-- Boundary witness: `initSetupCode_exec` at `d = 0` (where `sketchSpace 0 M = 3` drops `M`),
-- verifying `x.Bounded 8` guarantees `y.Bounded 8` and stores header `[0, 6, 3]`.
example :
    let x : Data rCM :=
      { regs := fun i =>
          if i = rBase then 0 else if i = rFrontier then 3
          else if i = rKey then 0 else if i = rVal then 6
          else if i = rAns then 3 else 0
        mem := fun _ => 0 }
    ∃ y, Exec 8 initSetupCode x y 6 ∧ y.Bounded 8 ∧
      y.mem 0 = 0 ∧ y.mem 1 = 6 ∧ y.mem 2 = 3 := by
  intro x
  have hbdd : x.Bounded 8 := ⟨fun i => by fin_cases i <;> decide, fun _ => fits_zero 8⟩
  obtain ⟨y, he, hybdd, -, -, -, -, -, hd, hw0, hM, -, -⟩ :=
    initSetupCode_exec (base := 0) (d := 0) (w₀ := 6) (M := 3) (w := 8) hbdd
      (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨y, he, hybdd, hd, hw0, hM⟩

end CslibFrontierTests.WordRAMCountMin
