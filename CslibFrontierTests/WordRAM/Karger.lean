/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.KargerMinCut
import CslibFrontier.Algorithms.WordRAM.KargerStein
import CslibFrontier.Init

set_option linter.privateModule false

private theorem halted_eq_of_eq {r : ℕ} {m : ℕ∞} {k : ℕ} (hm : m = k) :
    {cfg : Cslib.WordRAM.RandCfg r | ∃ v y, cfg = .halted v y ∧ (v : ℕ∞) = m} =
      {cfg : Cslib.WordRAM.RandCfg r | ∃ y, cfg = .halted k y} := by
  subst hm
  ext cfg
  exact ⟨fun ⟨_, y, hcfg, hv⟩ => ⟨y, hcfg.trans (congrArg (Cslib.WordRAM.RandCfg.halted · y)
    (ENat.natCast_inj.mp hv))⟩, fun ⟨y, hcfg⟩ => ⟨k, y, hcfg, rfl⟩⟩

private theorem halted_ne_of_eq {r : ℕ} {m : ℕ∞} {k : ℕ} (hm : m = k) :
    {cfg : Cslib.WordRAM.RandCfg r | ∀ v y, cfg = .halted v y → (v : ℕ∞) ≠ m} =
      {cfg : Cslib.WordRAM.RandCfg r | ∀ y, cfg ≠ .halted k y} := by
  subst hm
  ext cfg
  exact ⟨fun h y hcfg => h k y hcfg rfl, fun h v y hcfg hv =>
    h y (hcfg.trans (congrArg (Cslib.WordRAM.RandCfg.halted · y) (ENat.natCast_inj.mp hv)))⟩

/-! ## WordRAMKargerMinCut -/

section WordRAMKargerMinCutSection

/-!
# Karger global minimum cut tests on the randomized word RAM

Concrete non-vacuity and behavioral tests for `Cslib.Algorithms.WordRAM.Karger`:

1. Weighted 3-vertex triangle (`W 0 1 = 3, W 1 2 = 5, W 0 2 = 2`, `minCut = 5`): exercises
   `singleProgram_spec` (`RandHaltsWithin`, `RandCallsBounded ... 1`, cut-validity on every branch,
   and success probability `≥ 2 / 6`).
2. Weighted 4-vertex imbalanced barbell (`W 0 1 = 10, W 2 3 = 10, W 1 2 = 1, W 0 3 = 1`,
   `minCut = 2` achieved strictly by the 2-vertex cut `{0, 1}` rather than any singleton degree
   `11`): exercises relocatable `contractDownTo_spec` at non-trivial workspace offset and row stride
   (`wb = 20, db = 50, str = 5, k = 4, t = 3`), `amplifiedProgram_spec` (`R = 6`), and
   `highProbProgram_spec`.
3. Disconnected and zero-weight multigraphs (`minCut = 0`, `totalDoubledWeight = 0`):
   verifies fault-free halting along the deterministic `totS = 0` contraction branch and the
   `1 / (2 * n)` failure bound of `highProbProgram_spec` on `minCut W = 0` (`n ≥ 2`).
-/


namespace CslibFrontierTests.WordRAMKargerMinCut

open Cslib Cslib.WordRAM Cslib.WeightedCut
open Cslib.Algorithms.Karger Cslib.Algorithms.WordRAM.Karger
open scoped ENNReal

/-! ## 1. Weighted 3-vertex triangle (`minCut = 5`) -/

/-- Weighted 3-vertex triangle with edge weights `w(0, 1) = 3`, `w(1, 2) = 5`, `w(0, 2) = 2`. -/
def triangleW : Fin 3 → Fin 3 → ℕ
  | 0, 1 | 1, 0 => 3
  | 1, 2 | 2, 1 => 5
  | 0, 2 | 2, 0 => 2
  | _, _ => 0

theorem isMultigraph_triangleW : IsMultigraph triangleW := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · fin_cases u <;> fin_cases v <;> rfl
  · fin_cases u <;> rfl

theorem minCut_triangleW : minCut triangleW = 5 := by
  apply le_antisymm
  · have hnt : IsNonTrivialCut ({(0 : Fin 3)} : Finset (Fin 3)) :=
      isNonTrivialCut_singleton (by decide) 0
    have hcw : cutWeight triangleW ({(0 : Fin 3)} : Finset (Fin 3)) = 5 := by decide
    exact (minCut_le_cutWeight triangleW hnt).trans_eq (congrArg Nat.cast hcw)
  · refine (le_minCut_iff triangleW 5).mpr fun C hC => ENat.natCast_le_natCast.mpr ?_
    rw [isNonTrivialCut_iff_card] at hC
    revert C hC
    decide

theorem singleProgram_triangle :
    let input := 3 :: flattenMatrix triangleW
    RandHaltsWithin 16 singleProgram (.init input) (singleTime 3) ∧
    RandCallsBounded 16 singleProgram (.init input) (singleTime 3) 1 ∧
    (∀ cfg ∈ (runRand 16 singleProgram (singleTime 3) (.running (.init input))).support,
      ∃ (y : Data 16) (C : Finset (Fin 3)),
        cfg = .halted (cutWeight triangleW C) y ∧
        y.Bounded 16 ∧
        IsNonTrivialCut C ∧
        5 ≤ cutWeight triangleW C) ∧
    (2 : ℝ≥0∞) / 6 ≤
      (evalRand 16 singleProgram (singleTime 3) (.init input)).toOuterMeasure
        {cfg | ∃ y, cfg = .halted 5 y} := by
  intro input
  have hw : logWidth 3 3 ≤ 16 := by decide
  have htot : Fits 16 (totalDoubledWeight triangleW) := by decide
  obtain ⟨hHalts, hCalls, hPost, hProb⟩ :=
    singleProgram_spec (by decide : 2 ≤ 3) isMultigraph_triangleW hw htot
  rw [minCut_triangleW] at hPost
  refine ⟨hHalts, hCalls, fun cfg hcfg => ?_, ?_⟩
  · obtain ⟨y, C, hcfg_eq, hbnd, hC, hge, -⟩ := hPost cfg hcfg
    exact ⟨y, C, hcfg_eq, hbnd, hC, ENat.natCast_le_natCast.mp hge⟩
  · rw [halted_eq_of_eq (k := 5) minCut_triangleW] at hProb
    simpa using hProb (by rw [minCut_triangleW]; simp)

/-! ## 2. Weighted 4-vertex barbell (`minCut = 2 < 11 = rowDeg`) and relocatable `contractDownTo` -/

/-- Weighted 4-vertex barbell: heavy edges `{0, 1}` and `{2, 3}` of weight `10` connected by two
light bridge edges `{1, 2}` and `{0, 3}` of weight `1`. Every singleton cut has weight `11`, whereas
the 2-vertex cut `{0, 1}` achieves `minCut = 2`. -/
def barbellW : Fin 4 → Fin 4 → ℕ
  | 0, 1 | 1, 0 => 10
  | 2, 3 | 3, 2 => 10
  | 1, 2 | 2, 1 => 1
  | 0, 3 | 3, 0 => 1
  | _, _ => 0

theorem isMultigraph_barbellW : IsMultigraph barbellW := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · fin_cases u <;> fin_cases v <;> rfl
  · fin_cases u <;> rfl

theorem minCut_barbellW : minCut barbellW = 2 := by
  apply le_antisymm
  · have hnt : IsNonTrivialCut ({(0 : Fin 4), 1} : Finset (Fin 4)) := by
      rw [isNonTrivialCut_iff_card]
      decide
    have hcw : cutWeight barbellW ({(0 : Fin 4), 1} : Finset (Fin 4)) = 2 := by decide
    exact (minCut_le_cutWeight barbellW hnt).trans_eq (congrArg Nat.cast hcw)
  · refine (le_minCut_iff barbellW 2).mpr fun C hC => ENat.natCast_le_natCast.mpr ?_
    rw [isNonTrivialCut_iff_card] at hC
    revert C hC
    decide

/-- Concrete machine state placing `barbellW` at relocated addresses `wb = 20`, `db = 50` with
non-unit-slack row stride `str = 5` (`k = 4, t = 3`), testing the workspace-relocatable interface
consumed by Karger–Stein (`FastCut`). -/
def barbellRelocState : Data 16 where
  regs r :=
    if r = Reg.wBase then 20
    else if r = Reg.dBase then 50
    else if r = Reg.stride then 5
    else if r = Reg.activeK then 4
    else if r = Reg.targetT then 3
    else if r = Reg.totS then totalDoubledWeight barbellW
    else 0
  mem a :=
    if h1 : 20 ≤ a ∧ a < 40 ∧ (a - 20) % 5 < 4 then
      barbellW ⟨(a - 20) / 5, by omega⟩ ⟨(a - 20) % 5, h1.2.2⟩
    else if h2 : 50 ≤ a ∧ a < 54 then
      rowDeg barbellW ⟨a - 50, by omega⟩
    else 0

theorem contractState_barbellReloc :
    ContractState 16 20 50 5 4 3 barbellW barbellRelocState := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, Or.inl (by decide),
    by decide, by decide, by decide, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i
    fin_cases i <;> rfl

/-- Partial contraction (`k = 4 → t = 3`) on `barbellRelocState` uses at most `1` `rand` call,
modifies only `[20, 40) ∪ [50, 54)`, and preserves the unique minimum cut `{0, 1}` with probability
at least `(3 * 2) / (4 * 3) = 6 / 12`. -/
theorem contractDownTo_barbell_partial :
    ∃ m : ProbComp (Data 16 × ℕ),
      ExecRand 16 contractDownTo barbellRelocState m ∧
      m.IsQueryBounded 1 ∧
      (∀ z ∈ m.support,
        z.2 ≤ 36 * (4 ^ 2 - 3 ^ 2) + 4 ∧
        Modifies (workspaceFootprint 20 50 5 4) barbellRelocState.mem z.1.mem) ∧
      (6 : ℝ≥0∞) / 12 ≤
        m.eval.toOuterMeasure
          {z | SurvivalPost barbellW 20 50 5 3 ({(0 : Fin 4), 1} : Finset (Fin 4)) z.1} := by
  obtain ⟨m, hm, hq, hsup, hsurv⟩ :=
    contractDownTo_spec (by decide : 2 ≤ 3) (by decide : 3 ≤ 4)
      (isContractionOf_id isMultigraph_barbellW) contractState_barbellReloc
  refine ⟨m, hm, hq, fun z hz => ⟨(hsup z hz).1, (hsup z hz).2.1⟩, ?_⟩
  let C_star : Finset (Fin 4) := {0, 1}
  have hpb : pullbackCut (id : Fin 4 → Fin 4) C_star = C_star := by
    ext u
    simp [pullbackCut]
  have hpos : 0 < minCut barbellW := by rw [minCut_barbellW]; simp
  have hnt : IsNonTrivialCut C_star := by
    rw [isNonTrivialCut_iff_card]
    decide
  have hcw : ↑(cutWeight barbellW C_star) = minCut barbellW := by
    rw [minCut_barbellW]
    exact congrArg Nat.cast (by decide : cutWeight barbellW C_star = 2)
  have hbound := hsurv C_star hpos hnt (by rw [hpb, hcw])
  rw [hpb] at hbound
  simpa using hbound

theorem amplifiedProgram_barbell :
    let input := 6 :: 4 :: flattenMatrix barbellW
    RandHaltsWithin 16 amplifiedProgram (.init input) (amplifiedTime 6 4) ∧
    RandCallsBounded 16 amplifiedProgram (.init input) (amplifiedTime 6 4) 12 ∧
    (evalRand 16 amplifiedProgram (amplifiedTime 6 4) (.init input)).toOuterMeasure
        {cfg | ∀ y, cfg ≠ .halted 2 y} ≤
      ((1 : ℝ≥0∞) - (2 : ℝ≥0∞) / 12) ^ 6 := by
  intro input
  have hw : logWidth 3 4 ≤ 16 := by decide
  have hR_fit : Fits 16 6 := by decide
  have htot : Fits 16 (totalDoubledWeight barbellW) := by decide
  obtain ⟨hHalts, hCalls, -, hFail⟩ :=
    amplifiedProgram_spec (by decide : 1 ≤ 6) (by decide : 2 ≤ 4)
      isMultigraph_barbellW hw hR_fit htot
  rw [halted_ne_of_eq (k := 2) minCut_barbellW] at hFail
  exact ⟨hHalts, hCalls, by simpa using hFail (by rw [minCut_barbellW]; simp)⟩

theorem highProbProgram_barbell :
    let input := 4 :: flattenMatrix barbellW
    RandHaltsWithin 16 highProbProgram (.init input) (highProbTime 4) ∧
    (evalRand 16 highProbProgram (highProbTime 4) (.init input)).toOuterMeasure
        {cfg | ∀ y, cfg ≠ .halted 2 y} ≤
      (1 : ℝ≥0∞) / 8 := by
  intro input
  have hw : logWidth 3 4 ≤ 16 := by decide
  have htot : Fits 16 (totalDoubledWeight barbellW) := by decide
  obtain ⟨hHalts, -, -, hFail⟩ :=
    highProbProgram_spec (by decide : 2 ≤ 4) isMultigraph_barbellW hw htot
  rw [halted_ne_of_eq (k := 2) minCut_barbellW] at hFail
  exact ⟨hHalts, by simpa using hFail⟩

/-! ## 3. Disconnected and zero-weight multigraphs (`minCut = 0`, deterministic `totS = 0` path) -/

/-- Disconnected 3-vertex multigraph: edge `{0, 1}` of weight `4` and isolated vertex `2`. -/
def disconnectedW : Fin 3 → Fin 3 → ℕ
  | 0, 1 | 1, 0 => 4
  | _, _ => 0

/-- Empty 3-vertex multigraph (`totalDoubledWeight = 0`), exercising the `totS = 0` deterministic
contraction branch with `0` `rand` calls. -/
def zero3W : Fin 3 → Fin 3 → ℕ := fun _ _ => 0

theorem isMultigraph_disconnectedW : IsMultigraph disconnectedW := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · fin_cases u <;> fin_cases v <;> rfl
  · fin_cases u <;> rfl

theorem isMultigraph_zero3W : IsMultigraph zero3W :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem minCut_disconnectedW : minCut disconnectedW = 0 := by
  refine le_antisymm ?_ zero_le
  have hnt : IsNonTrivialCut ({(2 : Fin 3)} : Finset (Fin 3)) :=
    isNonTrivialCut_singleton (by decide) 2
  have hcw : cutWeight disconnectedW ({(2 : Fin 3)} : Finset (Fin 3)) = 0 := by decide
  exact (minCut_le_cutWeight disconnectedW hnt).trans_eq (congrArg Nat.cast hcw)

theorem singleProgram_disconnected_and_zero :
    RandHaltsWithin 16 singleProgram (.init (3 :: flattenMatrix disconnectedW)) (singleTime 3) ∧
    RandHaltsWithin 16 singleProgram (.init (3 :: flattenMatrix zero3W)) (singleTime 3) ∧
    (∀ cfg ∈ (runRand 16 singleProgram (singleTime 3)
        (.running (.init (3 :: flattenMatrix zero3W)))).support,
      ∃ y : Data 16, cfg = .halted 0 y) := by
  have hw : logWidth 3 3 ≤ 16 := by decide
  obtain ⟨hH1, -, -, -⟩ :=
    singleProgram_spec (by decide : 2 ≤ 3) isMultigraph_disconnectedW hw (by decide)
  obtain ⟨hH0, -, hPost0, -⟩ :=
    singleProgram_spec (by decide : 2 ≤ 3) isMultigraph_zero3W hw (by decide)
  refine ⟨hH1, hH0, fun cfg hcfg => ?_⟩
  obtain ⟨y, C, hcfg_eq, -, -, -, -⟩ := hPost0 cfg hcfg
  have hcw0 : cutWeight zero3W C = 0 := by simp [cutWeight, zero3W]
  exact ⟨y, hcw0 ▸ hcfg_eq⟩

theorem highProbProgram_disconnected :
    (evalRand 16 highProbProgram (highProbTime 3)
        (.init (3 :: flattenMatrix disconnectedW))).toOuterMeasure
        {cfg | ∀ y, cfg ≠ .halted 0 y} ≤
      (1 : ℝ≥0∞) / 6 := by
  obtain ⟨-, -, -, hdisc⟩ := highProbProgram_spec (w := 16) (by decide : 2 ≤ 3)
    isMultigraph_disconnectedW (by decide) (by decide)
  rw [halted_ne_of_eq (k := 0) minCut_disconnectedW] at hdisc
  simpa using hdisc

/-! ## 4. `k = 0` stride word-fit boundary check -/

/-- Boundary witness for `computeDegreesAndTotal_exec` at `k = 0` with `str = 3` at `w = 4`
(where `wb + str * k = 0` drops `str`, exercising the explicit `Fits w str` precondition). -/
example :
    ∃ y : Data 16,
      ExecWithin 4 computeDegreesAndTotal
        ⟨fun r => if r = Reg.stride then 3 else 0, fun _ => 0⟩ y 6 ∧
      Fits 4 (y.regs Reg.stride) := by
  let x : Data 16 := ⟨fun r => if r = Reg.stride then 3 else 0, fun _ => 0⟩
  obtain ⟨y, hy, -, -, -, -, -, -, -, hstr, -⟩ :=
    computeDegreesAndTotal_exec (w := 4) (wb := 0) (db := 0) (str := 3) (k := 0)
      (W := fun i => Fin.elim0 i) (x := x)
      rfl rfl rfl rfl (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun i => Fin.elim0 i)
  exact ⟨y, hy, hstr⟩

end CslibFrontierTests.WordRAMKargerMinCut

end WordRAMKargerMinCutSection

/-! ## WordRAMKargerStein -/

section WordRAMKargerSteinSection

/-!
# Karger–Stein recursive `FastCut` tests on the randomized word RAM

Concrete non-vacuity and behavioral tests for `Cslib.Algorithms.Karger` (`Karger/FastCut.lean`)
and `Cslib.Algorithms.WordRAM.Karger` (`KargerStein.lean`):

1. Pure-integer threshold and recursion-depth checks (`fastCutThreshold` on `7, 8, 9, 16` and
   `fastCutDepth` on `6, 8, 16`).
2. Weighted 8-vertex imbalanced barbell (`barbell8W`, two `K_4` cliques of edge weight `10` joined
   by two unit-weight bridge edges `(0, 7)` and `(3, 4)`, `minCut = 2` strictly below every
   singleton degree `≥ 30`): exercises recursive branching (`8 → 6 → 2`) in `fastCutProgram_spec`
   and `fastCutHighProbProgram_spec` at `w = 16`.
3. Disconnected and zero-weight 8-vertex multigraphs (`minCut = 0`): verifies fault-free halting
   across the recursive frame stack along the deterministic `totS = 0` contraction branch and the
   `1 / (2 * n)` failure bound of `fastCutHighProbProgram_spec` on `disconnected8W`.
-/


namespace CslibFrontierTests.WordRAMKargerStein

open Cslib Cslib.WordRAM Cslib.WeightedCut
open Cslib.Algorithms.Karger Cslib.Algorithms.WordRAM.Karger
open scoped ENNReal

/-! ## 1. Pure-integer threshold and recursion depth -/

theorem fastCutThreshold_values :
    fastCutThreshold 7 = 6 ∧
    fastCutThreshold 8 = 6 ∧
    fastCutThreshold 9 = 7 ∧
    fastCutThreshold 16 = 12 := by
  decide

theorem fastCutDepth_values :
    fastCutDepth 6 = 0 ∧
    fastCutDepth 8 = 1 ∧
    fastCutDepth 16 = 4 := by
  have h6 : fastCutDepth 6 = 0 := fastCutDepth_of_lt_seven (by decide)
  have h7 : fastCutDepth 7 = 1 := by
    rw [fastCutDepth_of_ge_seven (by decide), show fastCutThreshold 7 = 6 by decide, h6]
  have h8 : fastCutDepth 8 = 1 := by
    rw [fastCutDepth_of_ge_seven (by decide), show fastCutThreshold 8 = 6 by decide, h6]
  have h9 : fastCutDepth 9 = 2 := by
    rw [fastCutDepth_of_ge_seven (by decide), show fastCutThreshold 9 = 7 by decide, h7]
  have h12 : fastCutDepth 12 = 3 := by
    rw [fastCutDepth_of_ge_seven (by decide), show fastCutThreshold 12 = 9 by decide, h9]
  have h16 : fastCutDepth 16 = 4 := by
    rw [fastCutDepth_of_ge_seven (by decide), show fastCutThreshold 16 = 12 by decide, h12]
  exact ⟨h6, h8, h16⟩

/-! ## 2. Weighted 8-vertex barbell (`minCut = 2`, recursive branching `8 → 6 → 2`) -/

/-- Weighted 8-vertex barbell: two `K_4` cliques `{0, 1, 2, 3}` and `{4, 5, 6, 7}` of edge weight
`10`, joined by two unit-weight bridge edges `{0, 7}` and `{3, 4}`. Every singleton cut has weight
`30` or `31`, whereas `{0, 1, 2, 3}` achieves `minCut = 2`. -/
def barbell8W (u v : Fin 8) : ℕ :=
  if u = v then 0
  else if (u.val < 4 ∧ v.val < 4) ∨ (4 ≤ u.val ∧ 4 ≤ v.val) then 10
  else if (u.val = 0 ∧ v.val = 7) ∨ (u.val = 7 ∧ v.val = 0) ∨
      (u.val = 3 ∧ v.val = 4) ∨ (u.val = 4 ∧ v.val = 3) then 1
  else 0

theorem isMultigraph_barbell8W : IsMultigraph barbell8W := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · unfold barbell8W
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, hvu, ↓reduceIte]
      split_ifs <;> omega
  · simp [barbell8W]

private theorem single_edge_le_cutWeight {n : ℕ} (W : Fin n → Fin n → ℕ) {C : Finset (Fin n)}
    {u v : Fin n} (hu : u ∈ C) (hv : v ∉ C) :
    W u v ≤ cutWeight W C := by
  have hv' : v ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
  unfold cutWeight
  exact (Finset.single_le_sum (fun b _ => Nat.zero_le (W u b)) hv').trans
    (Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.univ \ C, W a b)
      (fun _ _ => Nat.zero_le _) hu)

private theorem two_sources_le_cutWeight {n : ℕ} (W : Fin n → Fin n → ℕ) {C : Finset (Fin n)}
    {u₁ u₂ v₁ v₂ : Fin n} (hne : u₁ ≠ u₂)
    (hu₁ : u₁ ∈ C) (hu₂ : u₂ ∈ C) (hv₁ : v₁ ∉ C) (hv₂ : v₂ ∉ C) :
    W u₁ v₁ + W u₂ v₂ ≤ cutWeight W C := by
  have hv₁' : v₁ ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₁, hv₁⟩
  have hv₂' : v₂ ∈ Finset.univ \ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v₂, hv₂⟩
  have hs₁ : W u₁ v₁ ≤ ∑ b ∈ Finset.univ \ C, W u₁ b :=
    Finset.single_le_sum (fun b _ => Nat.zero_le _) hv₁'
  have hs₂ : W u₂ v₂ ≤ ∑ b ∈ Finset.univ \ C, W u₂ b :=
    Finset.single_le_sum (fun b _ => Nat.zero_le _) hv₂'
  have hsub : ({u₁, u₂} : Finset (Fin n)) ⊆ C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu₁
    · exact (Finset.mem_singleton.mp hx') ▸ hu₂
  have hpair : ∑ a ∈ ({u₁, u₂} : Finset (Fin n)), ∑ b ∈ Finset.univ \ C, W a b ≤ cutWeight W C := by
    unfold cutWeight
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  rw [Finset.sum_pair hne] at hpair
  omega

theorem totalDoubledWeight_barbell8W_lt : totalDoubledWeight barbell8W < 2 ^ 16 := by
  have hentry : ∀ u v : Fin 8, barbell8W u v ≤ 10 := by
    intro u v
    unfold barbell8W
    split_ifs <;> omega
  have hrow : ∀ u : Fin 8, rowDeg barbell8W u ≤ 80 := fun u => by
    unfold rowDeg
    calc
      ∑ v : Fin 8, barbell8W u v ≤ ∑ _v : Fin 8, 10 := Finset.sum_le_sum fun v _ => hentry u v
      _ = 80 := by simp
  have htot : totalDoubledWeight barbell8W ≤ 640 := by
    unfold totalDoubledWeight
    calc
      ∑ u : Fin 8, rowDeg barbell8W u ≤ ∑ _u : Fin 8, 80 := Finset.sum_le_sum fun u _ => hrow u
      _ = 640 := by simp
  omega

theorem minCut_barbell8W : minCut barbell8W = 2 := by
  let L : Finset (Fin 8) := Finset.univ.filter (fun u : Fin 8 => u.val < 4)
  apply le_antisymm
  · have hnt : IsNonTrivialCut L := by
      refine ⟨⟨0, by simp [L]⟩, fun h => ?_⟩
      have h4 : (4 : Fin 8) ∈ L := h ▸ Finset.mem_univ 4
      simp [L] at h4
    let rowSum (u : Fin 8) : ℕ := ∑ v ∈ Finset.univ \ L, barbell8W u v
    have hrow0 : rowSum 0 = 1 := by
      change ∑ v ∈ Finset.univ \ L, barbell8W 0 v = 1
      rw [Finset.sum_eq_single (7 : Fin 8)]
      · decide
      · intro v hv hv7
        have hvL : 4 ≤ v.val := by simpa [L] using hv
        have hv7' : v.val ≠ 7 := fun h => hv7 (Fin.ext h)
        unfold barbell8W
        split_ifs <;> omega
      · intro h7
        exfalso
        exact h7 (by simp [L])
    have hrow3 : rowSum 3 = 1 := by
      change ∑ v ∈ Finset.univ \ L, barbell8W 3 v = 1
      rw [Finset.sum_eq_single (4 : Fin 8)]
      · decide
      · intro v hv hv4
        have hvL : 4 ≤ v.val := by simpa [L] using hv
        have hv4' : v.val ≠ 4 := fun h => hv4 (Fin.ext h)
        unfold barbell8W
        split_ifs <;> omega
      · intro h4
        exfalso
        exact h4 (by simp [L])
    have hrow_other : ∀ u ∈ L, u ≠ 0 → u ≠ 3 → rowSum u = 0 := by
      intro u hu hu0 hu3
      have huL : u.val < 4 := by simpa [L] using hu
      have hu0' : u.val ≠ 0 := fun h => hu0 (Fin.ext h)
      have hu3' : u.val ≠ 3 := fun h => hu3 (Fin.ext h)
      refine Finset.sum_eq_zero fun v hv => ?_
      have hvL : 4 ≤ v.val := by simpa [L] using hv
      unfold barbell8W
      split_ifs <;> omega
    have hcw : cutWeight barbell8W L = 2 := by
      change ∑ u ∈ L, rowSum u = 2
      rw [← Finset.add_sum_erase L rowSum (by simp [L] : (0 : Fin 8) ∈ L), hrow0]
      rw [← Finset.add_sum_erase (L.erase 0) rowSum (by simp [L] : (3 : Fin 8) ∈ L.erase 0), hrow3]
      have hrest : ∑ u ∈ (L.erase 0).erase 3, rowSum u = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hu3 : u ≠ 3 := (Finset.mem_erase.mp hu).1
        have hu' := (Finset.mem_erase.mp hu).2
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu').1
        exact hrow_other u (Finset.mem_erase.mp hu').2 hu0 hu3
      omega
    exact (minCut_le_cutWeight barbell8W hnt).trans_eq (congrArg Nat.cast hcw)
  · refine (le_minCut_iff barbell8W 2).mpr fun C hC =>
      ENat.natCast_le_natCast (n := 2).mpr ?_
    by_cases hsplitL : ∃ u : Fin 8, ∃ v : Fin 8, u.val < 4 ∧ v.val < 4 ∧ u ∈ C ∧ v ∉ C
    · obtain ⟨u, v, hu4, hv4, huC, hvC⟩ := hsplitL
      have huv : u ≠ v := fun h => hvC (h ▸ huC)
      have hw10 : barbell8W u v = 10 := by
        unfold barbell8W
        simp [huv, hu4, hv4]
      have hle := single_edge_le_cutWeight barbell8W huC hvC
      omega
    · by_cases hsplitR : ∃ u : Fin 8, ∃ v : Fin 8, 4 ≤ u.val ∧ 4 ≤ v.val ∧ u ∈ C ∧ v ∉ C
      · obtain ⟨u, v, hu4, hv4, huC, hvC⟩ := hsplitR
        have huv : u ≠ v := fun h => hvC (h ▸ huC)
        have hw10 : barbell8W u v = 10 := by
          unfold barbell8W
          simp [huv, hu4, hv4]
        have hle := single_edge_le_cutWeight barbell8W huC hvC
        omega
      · by_cases h0 : (0 : Fin 8) ∈ C
        · have hL_in : ∀ u : Fin 8, u.val < 4 → u ∈ C := fun u hu => by
            by_contra huC
            exact hsplitL ⟨0, u, by decide, hu, h0, huC⟩
          have hex_out : ∃ v : Fin 8, v ∉ C := by
            by_contra hall
            exact hC.2 (Finset.eq_univ_iff_forall.mpr fun v =>
              Classical.not_not.mp fun hv => hall ⟨v, hv⟩)
          obtain ⟨v₀, hv₀⟩ := hex_out
          have hv₀_ge : 4 ≤ v₀.val := by
            by_contra hlt
            exact hv₀ (hL_in v₀ (by omega))
          have hR_out : ∀ v : Fin 8, 4 ≤ v.val → v ∉ C := fun v hv => by
            intro hvC
            exact hsplitR ⟨v, v₀, hv, hv₀_ge, hvC, hv₀⟩
          have hle := two_sources_le_cutWeight barbell8W (u₁ := 0) (u₂ := 3) (v₁ := 7) (v₂ := 4)
            (by decide) h0 (hL_in 3 (by decide)) (hR_out 7 (by decide)) (hR_out 4 (by decide))
          have hw1 : barbell8W 0 7 + barbell8W 3 4 = 2 := by decide
          omega
        · have hL_out : ∀ v : Fin 8, v.val < 4 → v ∉ C := fun v hv hvC =>
            hsplitL ⟨v, 0, hv, by decide, hvC, h0⟩
          obtain ⟨u₀, hu₀⟩ := hC.1
          have hu₀_ge : 4 ≤ u₀.val := by
            by_contra hlt
            exact hL_out u₀ (by omega) hu₀
          have hR_in : ∀ u : Fin 8, 4 ≤ u.val → u ∈ C := fun u hu => by
            by_contra huC
            exact hsplitR ⟨u₀, u, hu₀_ge, hu, hu₀, huC⟩
          have hle := two_sources_le_cutWeight barbell8W (u₁ := 7) (u₂ := 4) (v₁ := 0) (v₂ := 3)
            (by decide) (hR_in 7 (by decide)) (hR_in 4 (by decide)) h0 (hL_out 3 (by decide))
          have hw1 : barbell8W 7 0 + barbell8W 4 3 = 2 := by decide
          omega

theorem fastCutProgram_barbell8 :
    RandHaltsWithin 16 fastCutProgram
      (.init (8 :: flattenMatrix barbell8W)) (fastCutTime 8) ∧
    RandCallsBounded 16 fastCutProgram
      (.init (8 :: flattenMatrix barbell8W)) (fastCutTime 8) 12 ∧
    (∀ cfg ∈ (runRand 16 fastCutProgram (fastCutTime 8)
        (.running (.init (8 :: flattenMatrix barbell8W)))).support,
      ∃ (y : Data 24) (C : Finset (Fin 8)),
        cfg = .halted (cutWeight barbell8W C) y ∧
        y.Bounded 16 ∧
        IsNonTrivialCut C ∧
        2 ≤ cutWeight barbell8W C ∧
        y.mem 1 = 8 ∧ y.mem 1730 = 0) ∧
    (1 : ℝ≥0∞) / 18 ≤
      (evalRand 16 fastCutProgram (fastCutTime 8)
        (.init (8 :: flattenMatrix barbell8W))).toOuterMeasure
        {cfg | ∃ y, cfg = .halted 2 y} := by
  have hw : logWidth 4 8 ≤ 16 := by decide
  have htot : Fits 16 (totalDoubledWeight barbell8W) := totalDoubledWeight_barbell8W_lt
  have hspec := fastCutProgram_spec (by decide : 2 ≤ 8) isMultigraph_barbell8W hw htot
  have hCalls := hspec.2.1
  have hq : fastCutNodeQueries 8 = 12 := by
    rw [fastCutNodeQueries_of_ge_seven (by decide), show fastCutThreshold 8 = 6 by decide,
      fastCutNodeQueries_of_lt_seven (by decide)]
  rw [hq] at hCalls
  refine ⟨hspec.1, hCalls, fun cfg hcfg => ?_, ?_⟩
  · obtain ⟨y, C, hcfg_eq, hbnd, hC, hge, hmod⟩ := hspec.2.2.1 cfg hcfg
    rw [minCut_barbell8W] at hge
    have hm1 : y.mem 1 = 8 := by
      rw [hmod 1 (by rw [Finset.mem_Ico]; omega)]
      exact Data.init_mem_succ (r := 24) (8 :: flattenMatrix barbell8W) 0
    have hm1730 : y.mem 1730 = 0 := by
      rw [hmod 1730 (by rw [Finset.mem_Ico]; omega),
        show (1730 : ℕ) = 1729 + 1 from rfl, Data.init_mem_succ,
        List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [List.length_cons, length_flattenMatrix]; decide)]
      rfl
    exact ⟨y, C, hcfg_eq, hbnd, hC, ENat.natCast_le_natCast.mp hge, hm1, hm1730⟩
  · have hProb := hspec.2.2.2 (by rw [minCut_barbell8W]; simp)
    have hlog : (Nat.log 2 8 + 15 : ℕ) = 18 := by decide
    rwa [halted_eq_of_eq (k := 2) minCut_barbell8W, hlog, Nat.cast_ofNat] at hProb

theorem fastCutHighProbProgram_barbell8 :
    RandHaltsWithin 16 fastCutHighProbProgram
      (.init (8 :: flattenMatrix barbell8W)) (fastCutHighProbTime 8) ∧
    (evalRand 16 fastCutHighProbProgram (fastCutHighProbTime 8)
        (.init (8 :: flattenMatrix barbell8W))).toOuterMeasure
        {cfg | ∀ y, cfg ≠ .halted 2 y} ≤
      (1 : ℝ≥0∞) / 16 := by
  have hw : logWidth 4 8 ≤ 16 := by decide
  have htot : Fits 16 (totalDoubledWeight barbell8W) := totalDoubledWeight_barbell8W_lt
  have hspec := fastCutHighProbProgram_spec (by decide : 2 ≤ 8) isMultigraph_barbell8W hw htot
  have hFail := hspec.2.2.2
  rw [halted_ne_of_eq (k := 2) minCut_barbell8W, show (2 * 8 : ℕ) = 16 by decide,
    Nat.cast_ofNat] at hFail
  exact ⟨hspec.1, hFail⟩

/-! ## 3. Disconnected and zero-weight 8-vertex multigraphs (`minCut = 0`) -/

/-- Positive-weight disconnected 8-vertex multigraph: edge `{0, 1}` of weight `4` and isolated
vertices `2..7`, exercising the transition from `totS > 0` (`rand` contraction) to `totS = 0`
(deterministic contraction) across the recursive `FastCut` frame stack. -/
def disconnected8W (u v : Fin 8) : ℕ :=
  if (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) then 4 else 0

theorem isMultigraph_disconnected8W : IsMultigraph disconnected8W := by
  refine ⟨fun u v => ?_, fun u => ?_⟩ <;>
  · unfold disconnected8W
    split_ifs <;> omega

theorem minCut_disconnected8W : minCut disconnected8W = 0 := by
  refine le_antisymm ?_ zero_le
  have hnt : IsNonTrivialCut ({(2 : Fin 8)} : Finset (Fin 8)) :=
    isNonTrivialCut_singleton (by decide) 2
  have hcw : cutWeight disconnected8W ({(2 : Fin 8)} : Finset (Fin 8)) = 0 := by
    unfold cutWeight
    rw [Finset.sum_singleton]
    apply Finset.sum_eq_zero
    intro v _
    have h2 : ((2 : Fin 8).val) = 2 := rfl
    unfold disconnected8W
    split_ifs <;> omega
  exact (minCut_le_cutWeight disconnected8W hnt).trans_eq (congrArg Nat.cast hcw)

private theorem fits_totalDoubledWeight_disconnected8W :
    Fits 16 (totalDoubledWeight disconnected8W) := by
  have hentry : ∀ u v : Fin 8, disconnected8W u v ≤ 4 := fun u v => by
    unfold disconnected8W
    split_ifs <;> omega
  refine (by decide : Fits 16 256).of_le ?_
  unfold totalDoubledWeight rowDeg
  calc
    ∑ u : Fin 8, ∑ v : Fin 8, disconnected8W u v
        ≤ ∑ _u : Fin 8, ∑ _v : Fin 8, 4 :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hentry u v
    _ = 256 := by simp

theorem fastCutProgram_disconnected8 :
    RandHaltsWithin 16 fastCutProgram
      (.init (8 :: flattenMatrix disconnected8W)) (fastCutTime 8) ∧
    RandHaltsWithin 16 fastCutHighProbProgram
      (.init (8 :: flattenMatrix disconnected8W)) (fastCutHighProbTime 8) ∧
    (∀ cfg ∈ (runRand 16 fastCutProgram (fastCutTime 8)
        (.running (.init (8 :: flattenMatrix disconnected8W)))).support,
      ∃ (y : Data 24) (C : Finset (Fin 8)),
        cfg = .halted (cutWeight disconnected8W C) y ∧ IsNonTrivialCut C) := by
  have hw : logWidth 4 8 ≤ 16 := by decide
  have h1 := fastCutProgram_spec (by decide : 2 ≤ 8) isMultigraph_disconnected8W hw
    fits_totalDoubledWeight_disconnected8W
  have h2 := fastCutHighProbProgram_spec (by decide : 2 ≤ 8) isMultigraph_disconnected8W hw
    fits_totalDoubledWeight_disconnected8W
  refine ⟨h1.1, h2.1, fun cfg hcfg => ?_⟩
  obtain ⟨y, C, hcfg_eq, -, hC_nt, -⟩ := h1.2.2.1 cfg hcfg
  exact ⟨y, C, hcfg_eq, hC_nt⟩

theorem fastCutHighProbProgram_disconnected8 :
    (evalRand 16 fastCutHighProbProgram (fastCutHighProbTime 8)
        (.init (8 :: flattenMatrix disconnected8W))).toOuterMeasure
        {cfg | ∀ y, cfg ≠ .halted 0 y} ≤
      (1 : ℝ≥0∞) / 16 := by
  have h := (fastCutHighProbProgram_spec (by decide : 2 ≤ 8) isMultigraph_disconnected8W
    (by decide : logWidth 4 8 ≤ 16) fits_totalDoubledWeight_disconnected8W).2.2.2
  rwa [halted_ne_of_eq (k := 0) minCut_disconnected8W, show (2 * 8 : ℕ) = 16 by decide,
    Nat.cast_ofNat] at h

/-- Empty 8-vertex multigraph (`totalDoubledWeight = 0`), exercising the `totS = 0` deterministic
contraction branch across the recursive `FastCut` frame stack. -/
def zero8W : Fin 8 → Fin 8 → ℕ := fun _ _ => 0

theorem isMultigraph_zero8W : IsMultigraph zero8W :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem fastCutProgram_zero8 :
    RandHaltsWithin 16 fastCutProgram (.init (8 :: flattenMatrix zero8W)) (fastCutTime 8) ∧
    RandHaltsWithin 16 fastCutHighProbProgram
      (.init (8 :: flattenMatrix zero8W)) (fastCutHighProbTime 8) ∧
    (∀ cfg ∈ (runRand 16 fastCutProgram (fastCutTime 8)
        (.running (.init (8 :: flattenMatrix zero8W)))).support,
      ∃ y : Data 24, cfg = .halted 0 y) := by
  have hw : logWidth 4 8 ≤ 16 := by decide
  have htot0 : Fits 16 (totalDoubledWeight zero8W) := by
    have hz : totalDoubledWeight zero8W = 0 := by simp [totalDoubledWeight, rowDeg, zero8W]
    rw [hz]
    exact fits_zero 16
  have h1 := fastCutProgram_spec (by decide : 2 ≤ 8) isMultigraph_zero8W hw htot0
  have h2 := fastCutHighProbProgram_spec (by decide : 2 ≤ 8) isMultigraph_zero8W hw htot0
  refine ⟨h1.1, h2.1, fun cfg hcfg => ?_⟩
  obtain ⟨y, C, hcfg_eq, -⟩ := h1.2.2.1 cfg hcfg
  have hcw0 : cutWeight zero8W C = 0 := by simp [cutWeight, zero8W]
  exact ⟨y, hcw0 ▸ hcfg_eq⟩

end CslibFrontierTests.WordRAMKargerStein

end WordRAMKargerSteinSection
