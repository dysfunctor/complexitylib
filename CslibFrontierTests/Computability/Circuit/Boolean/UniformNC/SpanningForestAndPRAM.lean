/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.UniformNC.SpanningForestAndPRAM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

set_option linter.privateModule false

/-!
# Witness and Boundary Tests for `SpanningForestAndPRAM`

Concrete witness, boundary, and encoding-layout tests for
`CslibFrontier.Computability.Circuit.Boolean.UniformNC.SpanningForestAndPRAM`:

1. **Adversarial tie-breaking boundary witnesses**: explicit `(0, m - 1)` key collision breaking
   linear multiplier `m - 1` (`m = 4`), explicit subset-weight inversion breaking `m + 1`
   (`m = 6`), and injectivity/order/subset-monotonicity verification for `msfTieWeight`.
2. **Multigraph MSF witness**: 5-vertex, 7-edge weighted multigraph with self-loops, duplicate
   parallel edges, equal-weight cycles, and two disconnected components, verifying exact agreement
   of `canonicalThresholdMSF`, `canonicalMSFMask`, `canonicalMSFWeight`,
   `MinSpanningForestEdgeMem`, `MinSpanningForestWeightLe`, and their encoded images, plus
   `enc_structure` layout checks for `encRawWeightedEdge`, `encWeightedMultigraph`, and
   `encCREWIndex`.
3. **`CREW` PRAM pointer-jumping, arithmetic `.bin` ops, Brent scheduling, and `WordRAM` lowering**:
   concrete 4-vertex rooted chain `3 → 2 → 1 → 0` flattened in `2` rounds by
   `pointerJumpSchedule 4 2`, concrete Brent makespan bound (`p = 2`), concrete `rand`-free
   `Code Basis.standard 12` `ExecWithin` compilation bound (`14 * 8 + 2 * 2 + 1 = 117`), and a
   concrete 2-stage, 3-processor schedule exercising `CREWOp.bin .add`, `.mul`, and `.shiftLeft`
   under reachable-state `CREWScheduleFits` compiled via `execWithin_compileCREWToWordRAM`.
4. **Static-addressing 1-bit Boolean `CREW` non-vacuity witnesses**: `andFirstTwoCREW` (1-stage,
   1-processor) and `muxCREW` (2-stage, 2-processor, nontrivial `DisjointWrites` where both
   processors target the same `writeCell = n + 2` under mutually exclusive runtime `condCell`
   guards), proving membership in `LogspaceUniformNC 1`.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.UniformNC.SpanningForestAndPRAM

open Cslib.Algorithms.Lean.Kruskal Cslib.Algorithms.Lean.Scheduling.Precedence
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ParallelMSF
open Cslib.Complexity Cslib.WordRAM Turing.MultiTapeTM

/-! ### 1. Adversarial tie-breaking boundary witnesses (`m - 1`, `m + 1`, vs `m^2 + 1`) -/

/-- Boundary `(0, m - 1)` key collision at `m = 4`: multiplier `m - 1 = 3` maps `(w = 1, i = 0)`
and `(w = 0, i = 3)` to the identical key `3`, whereas `msfTieWeight 4` strictly separates them
(`17` vs `3`). -/
example :
    (4 - 1) * 1 + 0 = (4 - 1) * 0 + (4 - 1) ∧
    msfTieWeight 4 0 3 < msfTieWeight 4 1 0 ∧
    msfTieWeight 4 1 0 = 17 ∧ msfTieWeight 4 0 3 = 3 := by
  decide

/-- Non-matroid subset-sum inversion at `m = 6`: linear multiplier `m + 1 = 7` assigns
`S₁ = {0, 1, 2}` (weights `0, 0, 1`, sum `1`) tie-broken weight `10` and `S₂ = {3, 4, 5}`
(weights `0, 0, 0`, sum `0`) tie-broken weight `12` (`10 < 12` despite `1 > 0`), whereas
`msfTieWeight 6` preserves the true weight order (`40 > 12`). -/
example :
    ((6 + 1) * 0 + 0) + ((6 + 1) * 0 + 1) + ((6 + 1) * 1 + 2) <
      ((6 + 1) * 0 + 3) + ((6 + 1) * 0 + 4) + ((6 + 1) * 0 + 5) ∧
    msfTieWeight 6 0 3 + msfTieWeight 6 0 4 + msfTieWeight 6 0 5 <
      msfTieWeight 6 0 0 + msfTieWeight 6 0 1 + msfTieWeight 6 1 2 := by
  decide

/-! ### 2. Multigraph MSF witness (self-loops, parallel edges, equal weights, disconnected) -/

/-- 5-vertex, 7-edge weighted multigraph with:
- edge 0: self-loop `(0, 0, 1)` (excluded)
- edge 1: `(0, 1, 5)` (selected)
- edge 2: duplicate parallel edge `(0, 1, 5)` (excluded by tie-break)
- edge 3: `(1, 2, 5)` (selected)
- edge 4: cycle-closing equal-weight edge `(0, 2, 5)` (excluded)
- edge 5: disconnected component edge `(3, 4, 2)` (selected)
- edge 6: heavier reversed parallel edge `(4, 3, 7)` (excluded). -/
private def witnessEdges : List (WeightedEdge 5 ℕ) :=
  [ ⟨⟨0, by decide⟩, ⟨0, by decide⟩, 1⟩,
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, 5⟩,
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, 5⟩,
    ⟨⟨1, by decide⟩, ⟨2, by decide⟩, 5⟩,
    ⟨⟨0, by decide⟩, ⟨2, by decide⟩, 5⟩,
    ⟨⟨3, by decide⟩, ⟨4, by decide⟩, 2⟩,
    ⟨⟨4, by decide⟩, ⟨3, by decide⟩, 7⟩ ]

private def witnessRawEdges : List RawWeightedEdge :=
  witnessEdges.map fun e => ⟨e.u.val, e.v.val, e.weight⟩

example :
    IsMinSpanningForest witnessEdges (canonicalThresholdMSF witnessEdges) ∧
    canonicalMSFMask 5 witnessRawEdges = [false, true, false, true, false, true, false] ∧
    canonicalMSFWeight 5 witnessRawEdges = 12 := by
  refine ⟨canonicalThresholdMSF_isMinSpanningForest witnessEdges, by decide, by decide⟩

example :
    (⟨5, witnessRawEdges, 1⟩ : WeightedGraphEdgeQuery) ∈ MinSpanningForestEdgeMem ∧
    (⟨5, witnessRawEdges, 0⟩ : WeightedGraphEdgeQuery) ∉ MinSpanningForestEdgeMem ∧
    (⟨5, witnessRawEdges, 2⟩ : WeightedGraphEdgeQuery) ∉ MinSpanningForestEdgeMem ∧
    (⟨5, witnessRawEdges, 4⟩ : WeightedGraphEdgeQuery) ∉ MinSpanningForestEdgeMem ∧
    (⟨5, witnessRawEdges, 5⟩ : WeightedGraphEdgeQuery) ∈ MinSpanningForestEdgeMem ∧
    (⟨5, witnessRawEdges, 12⟩ : WeightedGraphWeightBound) ∈ MinSpanningForestWeightLe ∧
    (⟨5, witnessRawEdges, 11⟩ : WeightedGraphWeightBound) ∉ MinSpanningForestWeightLe := by
  refine ⟨by change canonicalMSFEdgeSelected 5 witnessRawEdges 1 = true; decide,
    by change ¬ (canonicalMSFEdgeSelected 5 witnessRawEdges 0 = true); decide,
    by change ¬ (canonicalMSFEdgeSelected 5 witnessRawEdges 2 = true); decide,
    by change ¬ (canonicalMSFEdgeSelected 5 witnessRawEdges 4 = true); decide,
    by change canonicalMSFEdgeSelected 5 witnessRawEdges 5 = true; decide,
    by change canonicalMSFWeight 5 witnessRawEdges ≤ 12; decide,
    by change ¬ (canonicalMSFWeight 5 witnessRawEdges ≤ 11); decide⟩

/-- Non-vacuous separation of encoded bitstrings in `encWeightedGraphEdgeQuery '' ...` and
`encWeightedGraphWeightBound '' ...`, plus rejection of malformed raw bitstrings. -/
example :
    encWeightedGraphEdgeQuery ⟨5, witnessRawEdges, 1⟩ ∈
      (encWeightedGraphEdgeQuery '' MinSpanningForestEdgeMem : Language Bool) ∧
    encWeightedGraphEdgeQuery ⟨5, witnessRawEdges, 2⟩ ∉
      (encWeightedGraphEdgeQuery '' MinSpanningForestEdgeMem : Language Bool) ∧
    ([] : List Bool) ∉
      (encWeightedGraphEdgeQuery '' MinSpanningForestEdgeMem : Language Bool) ∧
    encWeightedGraphWeightBound ⟨5, witnessRawEdges, 12⟩ ∈
      (encWeightedGraphWeightBound '' MinSpanningForestWeightLe : Language Bool) ∧
    encWeightedGraphWeightBound ⟨5, witnessRawEdges, 11⟩ ∉
      (encWeightedGraphWeightBound '' MinSpanningForestWeightLe : Language Bool) := by
  refine ⟨⟨_, by change canonicalMSFEdgeSelected 5 witnessRawEdges 1 = true; decide, rfl⟩, ?_, ?_,
    ⟨_, by change canonicalMSFWeight 5 witnessRawEdges ≤ 12; decide, rfl⟩, ?_⟩
  · rintro ⟨q, hq, heq⟩
    have hq' := encWeightedGraphEdgeQuery.injective heq
    subst hq'
    exact absurd hq (by change ¬ (canonicalMSFEdgeSelected 5 witnessRawEdges 2 = true); decide)
  · rintro ⟨q, -, heq⟩
    have hne : encWeightedGraphEdgeQuery q ≠ [] := by
      simp [encWeightedGraphEdgeQuery, encWeightedGraphEdgeQueryFields, encProd_apply]
    exact hne heq
  · rintro ⟨inst, hinst, heq⟩
    have hinst' := encWeightedGraphWeightBound.injective heq
    subst hinst'
    exact absurd hinst (by change ¬ (canonicalMSFWeight 5 witnessRawEdges ≤ 11); decide)

/-- Checked `enc_structure` layout equalities for `encRawWeightedEdge`, `encWeightedMultigraph`,
and `encCREWIndex` against right-nested `encProd` encodings. -/
example (e : RawWeightedEdge) (G : RawWeightedMultigraph) (s : CREWIndex) :
    encRawWeightedEdge e = encProd encNat (encProd encNat encNat) (e.u, e.v, e.weight) ∧
    encWeightedMultigraph G = encProd encNat encWeightedEdgeList (G.numVerts, G.edges) ∧
    encCREWIndex s = encProd encNat (encProd encNat encNat) (s.inputLen, s.stage, s.proc) :=
  ⟨rfl, rfl, rfl⟩

/-! ### 3. Concrete 2-round `CREW` pointer-jumping, Brent scheduling, and `WordRAM` lowering -/

/-- Rooted 4-vertex chain `3 → 2 → 1 → 0` (root `0`). -/
private def chainMem : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | _ => 0

private def chainInitData : Data 12 :=
  { regs := fun _ => 0, mem := chainMem }

example :
    crewActiveWork (pointerJumpSchedule 4 2) = 8 ∧
    (∀ v : Fin 4, crewRunMem (pointerJumpSchedule 4 2) chainMem v.val = 0) ∧
    (∃ s : ActiveTask (pointerJumpSchedule 4 2) → ℕ,
      IsFeasible 2 (crewPrec (pointerJumpSchedule 4 2)) (fun _ => 1) s ∧
      2 * makespan (fun _ => 1) s ≤ 10) ∧
    (compileCREWToWordRAM (pointerJumpSchedule 4 2)).IsRandFree ∧
    (∃ finalMem : Data 12,
      ExecWithin 8 (compileCREWToWordRAM (pointerJumpSchedule 4 2))
        chainInitData finalMem 117 ∧
      MemRepresents 4 8 finalMem ∧
      ∀ a : Fin 4, finalMem.mem a.val = 0) := by
  have hdom : ∀ v < 4, chainMem v < 4 := by
    intro v hv; rcases v with _ | _ | _ | _ | v <;> simp [chainMem]
  have hiter := crewRunMem_pointerJump_eq_iterate (n := 4) (R := 2) chainMem hdom
  have hflat : ∀ v : Fin 4, crewRunMem (pointerJumpSchedule 4 2) chainMem v.val = 0 := by
    intro v
    rw [hiter.2 v]
    fin_cases v <;> decide
  have hbrent :=
    exists_brentSchedule_of_crewSchedule (pointerJumpSchedule 4 2) (p := 2) (by decide)
  rw [hiter.1] at hbrent
  obtain ⟨hrf, hex⟩ := execWithin_compileCREWToWordRAM (w := 8)
    (pointerJumpSchedule 4 2) (by decide : 4 + 4 < 2 ^ 8)
  have hinit : MemRepresents 4 8 chainInitData := by
    intro a ha
    have hlt := hdom a ha
    change chainMem a < 2 ^ 8
    omega
  have hsched : CREWScheduleFits (pointerJumpSchedule 4 2) 8 chainInitData.mem :=
    fun _ _ _ => trivial
  obtain ⟨df, hdf, hrep, hmem⟩ := hex chainInitData hinit hsched
  rw [hiter.1] at hdf
  exact ⟨hiter.1, hflat, hbrent, hrf, df, hdf, hrep, fun a => (hmem a).trans (hflat a)⟩

/-- Stage 0 of a 2-stage arithmetic `CREW` schedule exercising `.bin .add`, `.bin .mul`, and
`.bin .shiftLeft` simultaneously on 3 active processors over 4 shared words. -/
private def arithStage0 : CREWStage 3 4 where
  active _ := true
  writeAddr p := ⟨p.val, by omega⟩
  op p :=
    match p.val with
    | 0 => .bin .add ⟨0, by decide⟩ ⟨1, by decide⟩
    | 1 => .bin .mul ⟨2, by decide⟩ ⟨3, by decide⟩
    | _ => .bin .shiftLeft ⟨0, by decide⟩ ⟨2, by decide⟩
  disjoint_writes p₁ p₂ _ _ h := by
    fin_cases p₁ <;> fin_cases p₂ <;> simp_all

/-- Stage 1 of the arithmetic `CREW` schedule: processor `0` sums the stage-0 outputs via
`.bin .add` into cell `3`, while processors `1` and `2` are inactive. -/
private def arithStage1 : CREWStage 3 4 where
  active p := decide (p.val = 0)
  writeAddr _ := ⟨3, by decide⟩
  op _ := .bin .add ⟨0, by decide⟩ ⟨1, by decide⟩
  disjoint_writes p₁ p₂ hp₁ hp₂ _ := by
    fin_cases p₁ <;> fin_cases p₂ <;> simp_all

private def arithSchedule : Fin 2 → CREWStage 3 4 :=
  fun t => if t.val = 0 then arithStage0 else arithStage1

private def arithInitMem : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | 2 => 2
  | 3 => 5
  | _ => 0

private def arithInitData : Data 12 :=
  { regs := fun _ => 0, mem := arithInitMem }

/-- Concrete compiled witness proving `CREWOp.bin .add`, `.bin .mul`, and `.bin .shiftLeft` are
genuinely inhabitable in active `CREWStage`s and lower cleanly to `WordRAM` via
`execWithin_compileCREWToWordRAM` (`14 * 4 + 2 * 2 + 1 = 61` instructions):
stage 0 computes `mem[0] = 3 + 5 = 8`, `mem[1] = 2 * 5 = 10`, `mem[2] = 3 <<< 2 = 12`;
stage 1 computes `mem[3] = 8 + 10 = 18`. -/
example :
    crewActiveWork arithSchedule = 4 ∧
    (compileCREWToWordRAM arithSchedule).IsRandFree ∧
    (∃ finalMem : Data 12,
      ExecWithin 8 (compileCREWToWordRAM arithSchedule) arithInitData finalMem 61 ∧
      MemRepresents 4 8 finalMem ∧
      finalMem.mem 0 = 8 ∧ finalMem.mem 1 = 10 ∧ finalMem.mem 2 = 12 ∧ finalMem.mem 3 = 18) := by
  have hwork : crewActiveWork arithSchedule = 4 := by decide
  obtain ⟨hrf, hex⟩ := execWithin_compileCREWToWordRAM (w := 8)
    arithSchedule (by decide : 3 + 4 < 2 ^ 8)
  have hinit : MemRepresents 4 8 arithInitData := by
    intro a ha
    rcases a with _ | _ | _ | _ | a <;> first | decide | omega
  have hsched : CREWScheduleFits arithSchedule 8 arithInitData.mem := by
    intro t p hp
    fin_cases t <;> fin_cases p
    · simp only [arithSchedule, arithStage0, CREWOp.FitsOn, Fits, ↓reduceIte]; decide
    · simp only [arithSchedule, arithStage0, CREWOp.FitsOn, Fits, ↓reduceIte]; decide
    · simp only [arithSchedule, arithStage0, CREWOp.FitsOn, Fits, ↓reduceIte]; decide
    · simp only [arithSchedule, arithStage1, CREWOp.FitsOn, Fits, one_ne_zero, ↓reduceIte]; decide
    · simp [arithSchedule, arithStage1] at hp
    · simp [arithSchedule, arithStage1] at hp
  obtain ⟨df, hdf, hrep, hmem⟩ := hex arithInitData hinit hsched
  rw [hwork] at hdf
  have h0 : df.mem 0 = 8 := (hmem ⟨0, by decide⟩).trans (by decide)
  have h1 : df.mem 1 = 10 := (hmem ⟨1, by decide⟩).trans (by decide)
  have h2 : df.mem 2 = 12 := (hmem ⟨2, by decide⟩).trans (by decide)
  have h3 : df.mem 3 = 18 := (hmem ⟨3, by decide⟩).trans (by decide)
  exact ⟨hwork, hrf, df, hdf, hrep, h0, h1, h2, h3⟩

/-! ### 4. Non-vacuous `UniformBoolCREWFamily 0` witness (Stockmeyer–Vishkin compilation) -/

/-- Explicit 1-stage `L`-uniform Boolean `CREW` family deciding
`L = {w : List Bool | w.getD 0 false = true ∧ w.getD 1 false = true}` over `n + 2` shared memory
cells with a runtime conditional write guarded by cell `0`: when `x[0] = false`, processor `0` does
not fire and output cell `n` remains `false`; when `x[0] = true`, processor `0` writes
`x[0] ∧ x[1]` (for `n ≥ 2`) or `false` (for `n < 2`) into output cell `n`. -/
private def andFirstTwoCREW : UniformBoolCREWFamily 0 where
  memCells n := n + 2
  numProcs _ := 1
  numStages _ := 1
  outCell n := n
  active _ _ _ := true
  condCell _ _ _ := 0
  writeCell n _ _ := n
  valOp n _ _ := if 2 ≤ n then .and else .const false
  arg1 _ _ _ := 0
  arg2 n _ _ := if 2 ≤ n then 1 else 0
  memCells_ge n := by omega
  numProcs_pos _ := le_rfl
  outCell_lt n := by omega
  cells_lt n _ _ _ _ := by split_ifs <;> omega
  stageConst := 1
  numStages_le _ := by simp
  poly_memCells := by fun_prop
  poly_numProcs := by fun_prop
  inSpace_memCells :=
    ComputableInSpaceWithOutput.budget_natAdd (ComputableInSpaceWithOutput.budget_id (.refl _))
      (ComputableInSpaceWithOutput.budget_const 2)
  inSpace_numProcs := ComputableInSpaceWithOutput.budget_const 1
  inSpace_numStages := ComputableInSpaceWithOutput.budget_const 1
  inSpace_outCell := ComputableInSpaceWithOutput.budget_id (.refl _)
  inSpace_active := ComputableInSpaceWithOutput.budget_const true
  inSpace_condCell := ComputableInSpaceWithOutput.budget_const 0
  inSpace_writeCell :=
    encCREWIndex_inputLen_budget (ComputableInSpaceWithOutput.budget_id (.refl _))
  inSpace_valOp := by
    have hn := encCREWIndex_inputLen_budget (ComputableInSpaceWithOutput.budget_id (.refl _))
    exact (ComputableInSpaceWithOutput.budget_ite
      (ComputableInSpaceWithOutput.budget_natLe (ComputableInSpaceWithOutput.budget_const 2) hn)
      (ComputableInSpaceWithOutput.budget_const (encB := encOp) Op.and)
      (ComputableInSpaceWithOutput.budget_const (encB := encOp) (Op.const false))).of_enc_eq
        fun s => by
        by_cases h : 2 ≤ s.inputLen <;> simp [h]
  inSpace_arg1 := ComputableInSpaceWithOutput.budget_const 0
  inSpace_arg2 := by
    have hn := encCREWIndex_inputLen_budget (ComputableInSpaceWithOutput.budget_id (.refl _))
    exact (ComputableInSpaceWithOutput.budget_ite
      (ComputableInSpaceWithOutput.budget_natLe (ComputableInSpaceWithOutput.budget_const 2) hn)
      (ComputableInSpaceWithOutput.budget_const (encB := encNat) 1)
      (ComputableInSpaceWithOutput.budget_const (encB := encNat) 0)).of_enc_eq fun s => by
        by_cases h : 2 ≤ s.inputLen <;> simp [h]

-- Cell n starts true, so the write can fire on either value of the input bit.
private def notFirstCREW : UniformBoolCREWFamily 0 :=
  { andFirstTwoCREW with
    scratchInit := true
    condCell := fun n _ _ => n
    valOp := fun _ _ _ => .not
    cells_lt := by
      intro n t p ht hp
      dsimp only [andFirstTwoCREW]
      split_ifs <;> omega
    inSpace_condCell :=
      encCREWIndex_inputLen_budget (ComputableInSpaceWithOutput.budget_id (.refl _))
    inSpace_valOp := ComputableInSpaceWithOutput.budget_const (encB := encOp) Op.not }

example : notFirstCREW.language ∈ LogspaceUniformNC 1 ∧
    [false] ∈ notFirstCREW.language ∧ [true] ∉ notFirstCREW.language := by
  refine ⟨mem_LUniformNC_succ_of_uniformBoolCREWFamily notFirstCREW ?_, ?_, ?_⟩
  · intro _ _ _ _ p₁ p₂ hp₁ hp₂ _ _ _ _ _
    dsimp only [notFirstCREW, andFirstTwoCREW] at hp₁ hp₂
    omega
  · change notFirstCREW.evalMem _ 1 1 = true
    decide
  · change ¬ (notFirstCREW.evalMem _ 1 1 = true)
    decide

private theorem andFirstTwoCREW_disjoint : andFirstTwoCREW.DisjointWrites := by
  intro _ _ _ _ p₁ p₂ hp₁ hp₂ _ _ _ _ _
  dsimp only [andFirstTwoCREW] at hp₁ hp₂
  omega

/-- Non-vacuous witness of static-addressing 1-bit Boolean `CREW` compilation:
`andFirstTwoCREW.language ∈ LogspaceUniformNC 1` while separating `[true, true] ∈ L` from
`[false, true] ∉ L`, `[true, false] ∉ L`, and `[true] ∉ L`. -/
example :
    andFirstTwoCREW.language ∈ LogspaceUniformNC 1 ∧
    [true, true] ∈ andFirstTwoCREW.language ∧
    [false, true] ∉ andFirstTwoCREW.language ∧
    [true, false] ∉ andFirstTwoCREW.language ∧
    [true] ∉ andFirstTwoCREW.language := by
  refine ⟨mem_LUniformNC_succ_of_uniformBoolCREWFamily andFirstTwoCREW andFirstTwoCREW_disjoint,
    ?_, ?_, ?_, ?_⟩
  · change andFirstTwoCREW.evalMem _ 1 2 = true; decide
  · change ¬ (andFirstTwoCREW.evalMem _ 1 2 = true); decide
  · change ¬ (andFirstTwoCREW.evalMem _ 1 2 = true); decide
  · change ¬ (andFirstTwoCREW.evalMem _ 1 1 = true); decide

/-- Multi-processor (`P = 2`), 2-stage `L`-uniform static-addressing 1-bit Boolean `CREW` schedule
exercising nontrivial runtime `DisjointWrites` on a shared target cell:
- Stage `0`: both processors are guarded by `x[0]`; `p = 0` writes `x[1]` to cell `n` and `p = 1`
  writes `!x[1]` to cell `n + 1` (for `n ≥ 4`, else `false`).
- Stage `1`: BOTH `p = 0` (guarded by cell `n`) and `p = 1` (guarded by cell `n + 1`) target the
  **same** `writeCell = n + 2`, writing `x[2]` and `x[3]` respectively. Write-conflict freedom
  holds genuinely from runtime mutual exclusivity of `x[1]` and `!x[1]`, deciding the guarded
  2-to-1 mux `{w | 4 ≤ w.length ∧ w.getD 0 false = true ∧
    if w.getD 1 false then w.getD 2 false else w.getD 3 false}`. -/
private def muxCREW : UniformBoolCREWFamily 0 where
  memCells n := n + 4
  numProcs _ := 2
  numStages _ := 2
  outCell n := n + 2
  active _ _ _ := true
  condCell n t p := if t = 0 then 0 else if p = 0 then n else n + 1
  writeCell n t p := if t = 0 then (if p = 0 then n else n + 1) else n + 2
  valOp n t p :=
    if 4 ≤ n then
      if t = 0 then (if p = 0 then .and else .not) else .and
    else .const false
  arg1 n t p :=
    if 4 ≤ n then
      if t = 0 then (if p = 0 then 0 else 1) else 0
    else 0
  arg2 n t p :=
    if 4 ≤ n then
      if t = 0 then (if p = 0 then 1 else 0) else (if p = 0 then 2 else 3)
    else 0
  memCells_ge n := by omega
  numProcs_pos _ := by omega
  outCell_lt n := by omega
  cells_lt n t p _ _ := by split_ifs <;> omega
  stageConst := 2
  numStages_le _ := by simp
  poly_memCells := by fun_prop
  poly_numProcs := by fun_prop
  inSpace_memCells :=
    ComputableInSpaceWithOutput.budget_natAdd (ComputableInSpaceWithOutput.budget_id (.refl _))
      (ComputableInSpaceWithOutput.budget_const 4)
  inSpace_numProcs := ComputableInSpaceWithOutput.budget_const 2
  inSpace_numStages := ComputableInSpaceWithOutput.budget_const 2
  inSpace_outCell :=
    ComputableInSpaceWithOutput.budget_natAdd (ComputableInSpaceWithOutput.budget_id (.refl _))
      (ComputableInSpaceWithOutput.budget_const 2)
  inSpace_active := ComputableInSpaceWithOutput.budget_const true
  inSpace_condCell := by
    have hid := ComputableInSpaceWithOutput.budget_id (enc := encCREWIndex) (.refl _)
    have hn := encCREWIndex_inputLen_budget hid
    have ht := encCREWIndex_stage_budget hid
    have hp := encCREWIndex_proc_budget hid
    have ht0 :=
      ComputableInSpaceWithOutput.budget_natEq ht (ComputableInSpaceWithOutput.budget_const 0)
    have hp0 :=
      ComputableInSpaceWithOutput.budget_natEq hp (ComputableInSpaceWithOutput.budget_const 0)
    have hn1 :=
      ComputableInSpaceWithOutput.budget_natAdd hn (ComputableInSpaceWithOutput.budget_const 1)
    exact (ComputableInSpaceWithOutput.budget_ite ht0 (ComputableInSpaceWithOutput.budget_const 0)
      (ComputableInSpaceWithOutput.budget_ite hp0 hn hn1)).of_enc_eq fun s => by
        by_cases hv : s.stage = 0 <;> by_cases hw : s.proc = 0 <;> simp [hv, hw]
  inSpace_writeCell := by
    have hid := ComputableInSpaceWithOutput.budget_id (enc := encCREWIndex) (.refl _)
    have hn := encCREWIndex_inputLen_budget hid
    have ht := encCREWIndex_stage_budget hid
    have hp := encCREWIndex_proc_budget hid
    have ht0 :=
      ComputableInSpaceWithOutput.budget_natEq ht (ComputableInSpaceWithOutput.budget_const 0)
    have hp0 :=
      ComputableInSpaceWithOutput.budget_natEq hp (ComputableInSpaceWithOutput.budget_const 0)
    have hn1 :=
      ComputableInSpaceWithOutput.budget_natAdd hn (ComputableInSpaceWithOutput.budget_const 1)
    have hn2 :=
      ComputableInSpaceWithOutput.budget_natAdd hn (ComputableInSpaceWithOutput.budget_const 2)
    exact (ComputableInSpaceWithOutput.budget_ite ht0
      (ComputableInSpaceWithOutput.budget_ite hp0 hn hn1) hn2).of_enc_eq fun s => by
        by_cases hv : s.stage = 0 <;> by_cases hw : s.proc = 0 <;> simp [hv, hw]
  inSpace_valOp := by
    have hid := ComputableInSpaceWithOutput.budget_id (enc := encCREWIndex) (.refl _)
    have hn := encCREWIndex_inputLen_budget hid
    have ht := encCREWIndex_stage_budget hid
    have hp := encCREWIndex_proc_budget hid
    have hge4 :=
      ComputableInSpaceWithOutput.budget_natLe (ComputableInSpaceWithOutput.budget_const 4) hn
    have ht0 :=
      ComputableInSpaceWithOutput.budget_natEq ht (ComputableInSpaceWithOutput.budget_const 0)
    have hp0 :=
      ComputableInSpaceWithOutput.budget_natEq hp (ComputableInSpaceWithOutput.budget_const 0)
    exact (ComputableInSpaceWithOutput.budget_ite hge4
      (ComputableInSpaceWithOutput.budget_ite ht0
        (ComputableInSpaceWithOutput.budget_ite hp0
          (ComputableInSpaceWithOutput.budget_const (encB := encOp) Op.and)
          (ComputableInSpaceWithOutput.budget_const (encB := encOp) Op.not))
        (ComputableInSpaceWithOutput.budget_const (encB := encOp) Op.and))
      (ComputableInSpaceWithOutput.budget_const (encB := encOp) (Op.const false))).of_enc_eq
        fun s => by
        by_cases hu : 4 ≤ s.inputLen <;> by_cases hv : s.stage = 0 <;> by_cases hw : s.proc = 0 <;>
          simp [hu, hv, hw]
  inSpace_arg1 := by
    have hid := ComputableInSpaceWithOutput.budget_id (enc := encCREWIndex) (.refl _)
    have hn := encCREWIndex_inputLen_budget hid
    have ht := encCREWIndex_stage_budget hid
    have hp := encCREWIndex_proc_budget hid
    have hge4 :=
      ComputableInSpaceWithOutput.budget_natLe (ComputableInSpaceWithOutput.budget_const 4) hn
    have ht0 :=
      ComputableInSpaceWithOutput.budget_natEq ht (ComputableInSpaceWithOutput.budget_const 0)
    have hp0 :=
      ComputableInSpaceWithOutput.budget_natEq hp (ComputableInSpaceWithOutput.budget_const 0)
    exact (ComputableInSpaceWithOutput.budget_ite hge4
      (ComputableInSpaceWithOutput.budget_ite ht0
        (ComputableInSpaceWithOutput.budget_ite hp0
          (ComputableInSpaceWithOutput.budget_const (encB := encNat) 0)
          (ComputableInSpaceWithOutput.budget_const (encB := encNat) 1))
        (ComputableInSpaceWithOutput.budget_const (encB := encNat) 0))
      (ComputableInSpaceWithOutput.budget_const (encB := encNat) 0)).of_enc_eq fun s => by
        by_cases hu : 4 ≤ s.inputLen <;> by_cases hv : s.stage = 0 <;> by_cases hw : s.proc = 0 <;>
          simp [hu, hv, hw]
  inSpace_arg2 := by
    have hid := ComputableInSpaceWithOutput.budget_id (enc := encCREWIndex) (.refl _)
    have hn := encCREWIndex_inputLen_budget hid
    have ht := encCREWIndex_stage_budget hid
    have hp := encCREWIndex_proc_budget hid
    have hge4 :=
      ComputableInSpaceWithOutput.budget_natLe (ComputableInSpaceWithOutput.budget_const 4) hn
    have ht0 :=
      ComputableInSpaceWithOutput.budget_natEq ht (ComputableInSpaceWithOutput.budget_const 0)
    have hp0 :=
      ComputableInSpaceWithOutput.budget_natEq hp (ComputableInSpaceWithOutput.budget_const 0)
    exact (ComputableInSpaceWithOutput.budget_ite hge4
      (ComputableInSpaceWithOutput.budget_ite ht0
        (ComputableInSpaceWithOutput.budget_ite hp0
          (ComputableInSpaceWithOutput.budget_const (encB := encNat) 1)
          (ComputableInSpaceWithOutput.budget_const (encB := encNat) 0))
        (ComputableInSpaceWithOutput.budget_ite hp0
          (ComputableInSpaceWithOutput.budget_const (encB := encNat) 2)
          (ComputableInSpaceWithOutput.budget_const (encB := encNat) 3)))
      (ComputableInSpaceWithOutput.budget_const (encB := encNat) 0)).of_enc_eq fun s => by
        by_cases hu : 4 ≤ s.inputLen <;> by_cases hv : s.stage = 0 <;> by_cases hw : s.proc = 0 <;>
          simp [hu, hv, hw]

private theorem muxCREW_stage1_exclusive {n : ℕ} (x : Fin n → Bool) :
    ¬ (muxCREW.evalMem x 1 n = true ∧ muxCREW.evalMem x 1 (n + 1) = true) := by
  have hn_lt : ¬ n < n := Nat.lt_irrefl n
  have hn1_lt : ¬ n + 1 < n := by omega
  have hne : n ≠ n + 1 := by omega
  dsimp only [UniformBoolCREWFamily.evalMem, muxCREW]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.find?_cons,
    List.find?_nil, ↓reduceIte, Bool.true_and, decide_true, hne, decide_false, Bool.and_false,
    hn_lt, hn1_lt, ↓reduceDIte, one_ne_zero]
  by_cases h0 : 0 < n
  · simp only [h0, ↓reduceDIte]
    cases hx0 : x ⟨0, h0⟩
    · simp
    · simp only [Bool.and_true, ↓reduceIte]
      by_cases h4 : 4 ≤ n
      · have h1 : 1 < n := by omega
        simp only [h4, one_ne_zero, ↓reduceIte, evalBoolOp, h0, h1, ↓reduceDIte, hx0, Bool.true_and]
        cases x ⟨1, h1⟩ <;> simp
      · simp [h4, evalBoolOp]
  · simp [h0]

private theorem muxCREW_disjoint : muxCREW.DisjointWrites := by
  intro n x t ht p₁ p₂ hp₁ hp₂ _ hc₁ _ hc₂ hw
  dsimp only [muxCREW] at ht hp₁ hp₂ hw
  have ht_cases : t = 0 ∨ t = 1 := by omega
  have hp₁_cases : p₁ = 0 ∨ p₁ = 1 := by omega
  have hp₂_cases : p₂ = 0 ∨ p₂ = 1 := by omega
  rcases ht_cases with rfl | rfl
  · rcases hp₁_cases with rfl | rfl <;> rcases hp₂_cases with rfl | rfl <;> simp_all
  · rcases hp₁_cases with rfl | rfl <;> rcases hp₂_cases with rfl | rfl
    · rfl
    · exact absurd ⟨hc₁, hc₂⟩ (muxCREW_stage1_exclusive x)
    · exact absurd ⟨hc₂, hc₁⟩ (muxCREW_stage1_exclusive x)
    · rfl

/-- Multi-processor (`P = 2`) non-vacuous witness of static-addressing 1-bit Boolean `CREW`
compilation exercising nontrivial runtime `DisjointWrites` on a shared `writeCell`:
`muxCREW.language ∈ LogspaceUniformNC 1`, with both processor `0` (`x[1] = true`) and processor `1`
(`x[1] = false`) selecting and separating true/false inputs. -/
example :
    muxCREW.language ∈ LogspaceUniformNC 1 ∧
    [true, true, true] ∉ muxCREW.language ∧
    [true, true, true, false] ∈ muxCREW.language ∧
    [true, true, false, true] ∉ muxCREW.language ∧
    [true, false, false, true] ∈ muxCREW.language ∧
    [true, false, true, false] ∉ muxCREW.language ∧
    [false, true, true, true] ∉ muxCREW.language := by
  refine ⟨mem_LUniformNC_succ_of_uniformBoolCREWFamily muxCREW muxCREW_disjoint,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ¬ (muxCREW.evalMem _ 2 5 = true); decide
  · change muxCREW.evalMem _ 2 6 = true; decide
  · change ¬ (muxCREW.evalMem _ 2 6 = true); decide
  · change muxCREW.evalMem _ 2 6 = true; decide
  · change ¬ (muxCREW.evalMem _ 2 6 = true); decide
  · change ¬ (muxCREW.evalMem _ 2 6 = true); decide

end CslibFrontierTests.Computability.Circuit.Boolean.UniformNC.SpanningForestAndPRAM
