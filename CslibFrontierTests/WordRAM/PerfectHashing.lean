/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.Build
import CslibFrontier.DataStructure.Dictionary.PerfectHashing.WordRAM.CellProbe
import CslibFrontier.Init

set_option linter.privateModule false
/-! ## WordRAMPerfectHashing -/

section WordRAMPerfectHashingSection

/-!
# Tests for Word-RAM FKS two-level perfect hashing and `w`-bit cell-probe bridge

Exercises `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM` on boundary and non-vacuity
witnesses:

* **Concrete multi-bucket table (`sampleTable` on `keys = [0, 1, 7, 15]` in `Fin 16`, `w₀ = 4`,
  `w = 8`):**
  - Bucket `0` has a real top-level collision `{0, 1}` resolved by secondary multiply-shift seed
    `b = 2` (`a = 5`) into `4` slots (`0 ↦ 0`, `1 ↦ 1`);
  - Bucket `1` is singleton `{7}` (`1` slot, `secBits = 0`), with absent key `5` colliding into the
    same secondary slot;
  - Bucket `2` is empty (`0` slots, header `[0, 0, 0]`);
  - Bucket `3` is singleton `{15}` (boundary key `2 ^ 4 - 1`, `1` slot).
  - Total word size is `21 ≤ 28 * 4 + 6 = 118`.
* **Negative boundary witness (`badTable`):** with non-injective secondary seed `0` on bucket
  `{0, 1}`, keys `0` and `1` collide in slot `0`, so `SecondaryInjective` fails and key `1`'s slot
  holds `0 + 1 = 1 ≠ 1 + 1`.
* **Standalone `DynamicCertificate` + adaptive client (`sampleClient_exec`)**: runs a multi-query
  client over `Basis.standard` at relocated `base = 100` testing key `0`, colliding miss `5`,
  boundary key `15`, and out-of-universe key `16`.
* **Fixed table-independent `w`-bit Cell-Probe query algorithm (`sampleTable_cellProbe_fixedStep`,
  `exists_static_cellProbe_two_sets`)**: executes `staticStep` on `tableMem 32 sampleTable`, and
  instantiates `exists_static_cellProbe` with a single fixed `step` answering a 6-query sequence on
  two distinct stored sets (`sampleKeys` and `[2, 8]`) over `118` cells of `8` bits in `≤ 246`
  probes each.
-/


namespace CslibFrontierTests.WordRAMPerfectHashing

open Cslib.WordRAM Cslib.CellProbe Cslib.DataStructure
open Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM
open Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.Reg

/-! ### Concrete multi-bucket table with collisions, empty bucket, and boundary keys -/

/-- Four keys in `Fin (2 ^ 4)` (`w₀ = 4`), including `0` and the maximum key `15 = 2 ^ 4 - 1`. -/
def sampleKeys : List (Fin (2 ^ 4)) := [0, 1, 7, 15]

/-- Concrete Word-RAM FKS table over `w₀ = 4` (`4` buckets):
* `topSeed = 0` (`a = 1`, `topHash x = x / 4`): buckets `{0, 1}`, `{7}`, `∅`, `{15}`;
* bucket `0` uses `secBits = 2`, `secSeed = 2` (`a = 5`): `0 ↦ 0`, `1 ↦ 1`;
* buckets `1, 2, 3` use `secBits = 0`, `secSeed = 0`. -/
def sampleTable : Table 4 where
  topBits := 2
  topBits_le := by decide
  topSeed := ⟨0, by decide⟩
  secBits j := if j.val = 0 then 2 else 0
  secBits_le j := by fin_cases j <;> decide
  secSeed j := if j.val = 0 then ⟨2, by decide⟩ else ⟨0, by decide⟩

/-- Keys `0` and `1` genuinely collide in top-level bucket `0`. -/
example : sampleTable.topHash 0 = sampleTable.topHash 1 := by decide

/-- Bucket `2` is empty (`(sampleTable.bucket sampleKeys 2).card = 0`). -/
example : (sampleTable.bucket sampleKeys ⟨2, by decide⟩).card = 0 := by decide

/-- Absent key `5` lands in occupied bucket `1` and hits the exact same secondary slot as `7`. -/
example :
    sampleTable.topHash 5 = sampleTable.topHash 7 ∧
      sampleTable.relSlot sampleKeys 5 = sampleTable.relSlot sampleKeys 7 := by
  decide

/-- The table occupies exactly `21` words (`3 + 3 * 4 + 4 + 1 + 0 + 1`). -/
theorem sampleTable_wordSize : sampleTable.wordSize sampleKeys = 21 := by decide

/-- `sampleTable` satisfies `Table.Valid sampleKeys`. -/
theorem sampleTable_valid : sampleTable.Valid sampleKeys where
  topBuckets_le := by decide
  sum_sq_le := by decide
  secWidth_le j := by fin_cases j <;> decide
  secondaryInjective j := by
    have h : ∀ j : Fin 4, ∀ x ∈ sampleTable.bucket sampleKeys j,
        ∀ y ∈ sampleTable.bucket sampleKeys j,
        sampleTable.secHash j x = sampleTable.secHash j y → x = y := by
      decide
    exact fun x hx y hy hxy => h j x hx y hy hxy

/-! ### Negative boundary witness: non-injective secondary hash fails -/

/-- Variant of `sampleTable` with secondary seed `0` (`a = 1`) on bucket `0`, colliding `0` and `1`.
-/
def badTable : Table 4 where
  topBits := 2
  topBits_le := by decide
  topSeed := ⟨0, by decide⟩
  secBits j := if j.val = 0 then 2 else 0
  secBits_le j := by fin_cases j <;> decide
  secSeed _ := ⟨0, by decide⟩

/-- `badTable` fails `SecondaryInjective` because `0` and `1` collide in bucket `0`. -/
theorem badTable_not_secondaryInjective : ¬badTable.SecondaryInjective sampleKeys := by
  intro h
  have h0 : (0 : Fin 16) ∈ badTable.bucket sampleKeys ⟨0, by decide⟩ := by decide
  have h1 : (1 : Fin 16) ∈ badTable.bucket sampleKeys ⟨0, by decide⟩ := by decide
  have hcoll : badTable.secHash ⟨0, by decide⟩ 0 = badTable.secHash ⟨0, by decide⟩ 1 := by decide
  have heq := h ⟨0, by decide⟩ h0 h1 hcoll
  exact absurd heq (by decide)

/-- Because `0` precedes `1` in `sampleKeys`, key `1`'s slot holds `0 + 1 = 1 ≠ 1 + 1`. -/
example : badTable.wordAt sampleKeys (badTable.relSlot sampleKeys 1) = 1 := by decide

/-! ### Standalone `DynamicCertificate` adaptive-client test at relocated `base = 100`, `w = 8` -/

/-- Relocated Word-RAM state storing `sampleTable` at `[100, 121)` with query key `k`. -/
def sampleData (k : ℕ) : Data rLookup where
  regs := encode 100 (.member k)
  mem a := if 100 ≤ a ∧ a < 100 + sampleTable.wordSize sampleKeys then
      sampleTable.wordAt sampleKeys (a - 100)
    else 0

theorem sampleData_storedAt (k : ℕ) :
    sampleTable.StoredAt sampleKeys 100 (sampleData k).mem := by
  intro off hoff
  simp only [sampleData, show 100 ≤ 100 + off ∧ 100 + off < 100 + sampleTable.wordSize sampleKeys
    by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]

theorem sampleData_bounded {k : ℕ} (hk : Fits 8 k) : (sampleData k).Bounded 8 := by
  refine ⟨fun i => ?_, fun a => ?_⟩
  · dsimp only [sampleData, encode]
    split_ifs
    · decide
    · exact hk
    · decide
  · dsimp only [sampleData]
    split_ifs
    · exact sampleTable.wordAt_fits (by decide) (by decide)
        (by rw [sampleTable_wordSize]; decide) (a - 100)
    · decide

/-- Adaptive 4-query client exercising a hit (`0`), colliding miss (`5`), boundary hit (`15`), and
out-of-universe miss (`16`). -/
def sampleClient : (staticMemberSpec 8).Client (Bool × Bool × Bool × Bool) := do
  let b0 ← StateTransitionSpec.call (D := staticMemberSpec 8) (Query.member 0)
  let b5 ← StateTransitionSpec.call (D := staticMemberSpec 8) (Query.member 5)
  let b15 ← StateTransitionSpec.call (D := staticMemberSpec 8) (Query.member 15)
  let b16 ← StateTransitionSpec.call (D := staticMemberSpec 8) (Query.member 16)
  pure (b0, b5, b15, b16)

theorem sampleClient_exec :
    ∃ y traces,
      Executes
        (((implStandard (w₀ := 4) (w := 8) (base := 100) (space := 32)
            (by decide) (by decide) (by decide) (by decide)).toDynamicProgram
          (recoding (by decide) (by decide) (by decide) (by decide))).ExecOp 8)
        sampleClient (sampleData 0) (true, false, true, false) y traces ∧
      total DynamicProgram.OperationTrace.instructions traces ≤ 4 * 43 := by
  have hrep : Rep 4 8 100 32 (keySet sampleKeys) (sampleData 0) :=
    ⟨sampleData_bounded (by decide), sampleTable, sampleKeys,
      sampleTable_valid.secondaryInjective, by rw [sampleTable_wordSize]; decide,
      sampleData_storedAt 0, rfl⟩
  have hhist : (staticMemberSpec 8).clientHistory (keySet sampleKeys) sampleClient =
      [.member 0, .member 5, .member 15, .member 16] := by
    decide
  have hv : (staticMemberSpec 8).ValidHistory (keySet sampleKeys)
      ((staticMemberSpec 8).clientHistory (keySet sampleKeys) sampleClient) := by
    rw [hhist]
    simp only [StateTransitionSpec.ValidHistory, Fits]
    decide
  have hres : (staticMemberSpec 8).clientResult (keySet sampleKeys) sampleClient =
      (true, false, true, false) := by
    decide
  obtain ⟨y, traces, he, _, htot⟩ :=
    client_spec (w₀ := 4) (w := 8) (base := 100) (space := 32)
      (by decide) (by decide) (by decide) (by decide) sampleClient hrep hv
  rw [hres] at he
  rw [hhist] at htot
  exact ⟨y, traces, he, htot⟩

/-! ### Fixed table-independent `w`-bit Cell-Probe query algorithm tests -/

/-- Concrete `staticScheme 32 sampleTable sampleKeys 8` executes the fixed `(32, 8)` query tree
`staticStep 32 8` on hits (`0`, `15`), empty-bucket miss (`8`), colliding miss (`5`), and
out-of-universe boundary (`16`, `255`) in `≤ 41` probes without modifying memory. -/
theorem sampleTable_cellProbe_fixedStep :
    let m := tableMem 32 sampleTable sampleKeys 8
    ((staticStep 32 8 (.member 0)).run m = (true, m) ∧
      (staticStep 32 8 (.member 0)).probes m ≤ 41) ∧
    ((staticStep 32 8 (.member 5)).run m = (false, m) ∧
      (staticStep 32 8 (.member 5)).probes m ≤ 41) ∧
    ((staticStep 32 8 (.member 8)).run m = (false, m) ∧
      (staticStep 32 8 (.member 8)).probes m ≤ 41) ∧
    ((staticStep 32 8 (.member 15)).run m = (true, m) ∧
      (staticStep 32 8 (.member 15)).probes m ≤ 41) ∧
    ((staticStep 32 8 (.member 16)).run m = (false, m) ∧
      (staticStep 32 8 (.member 16)).probes m ≤ 41) ∧
    ((staticStep 32 8 (.member 255)).run m = (false, m) ∧
      (staticStep 32 8 (.member 255)).probes m ≤ 41) := by
  have hrun (k : ℕ) (hk : Fits 8 k) :=
    staticStep_run (space := 32) (T := sampleTable) (keys := sampleKeys) (w := 8)
      (by decide) (by decide) (by rw [sampleTable_wordSize]; decide) (by decide)
      sampleTable_valid.secondaryInjective hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [show (0 : ℕ) ∈ keySet sampleKeys by decide] using hrun 0 (by decide)
  · simpa [show (5 : ℕ) ∉ keySet sampleKeys by decide] using hrun 5 (by decide)
  · simpa [show (8 : ℕ) ∉ keySet sampleKeys by decide] using hrun 8 (by decide)
  · simpa [show (15 : ℕ) ∈ keySet sampleKeys by decide] using hrun 15 (by decide)
  · simpa [show (16 : ℕ) ∉ keySet sampleKeys by decide] using hrun 16 (by decide)
  · simpa [show (255 : ℕ) ∉ keySet sampleKeys by decide] using hrun 255 (by decide)

/-- Non-degeneracy witness for `exists_static_cellProbe`: a **single fixed** query algorithm `step`
over `118` cells of `8` bits distinguishes two distinct stored sets (`sampleKeys = [0, 1, 7, 15]`
and `altKeys = [2, 8]`) solely via their preprocessed memories `init₁` and `init₂`, answering a
6-query sequence in `≤ 246` probes each. -/
theorem exists_static_cellProbe_two_sets :
    ∃ step : Query → ProbeTree (spaceBound 4) 8 Bool,
      ∃ init₁ init₂ : Mem (spaceBound 4) 8,
        let ops : List Query := [.member 0, .member 2, .member 5, .member 8, .member 15, .member 16]
        let P₁ : Scheme Query (fun _ => Bool) (spaceBound 4) 8 := ⟨init₁, step⟩
        let P₂ : Scheme Query (fun _ => Bool) (spaceBound 4) 8 := ⟨init₂, step⟩
        (P₁.runSeq ops).1 =
          [⟨.member 0, true⟩, ⟨.member 2, false⟩, ⟨.member 5, false⟩,
           ⟨.member 8, false⟩, ⟨.member 15, true⟩, ⟨.member 16, false⟩] ∧
        P₁.seqProbes ops ≤ 246 ∧
        (P₂.runSeq ops).1 =
          [⟨.member 0, false⟩, ⟨.member 2, true⟩, ⟨.member 5, false⟩,
           ⟨.member 8, true⟩, ⟨.member 15, false⟩, ⟨.member 16, false⟩] ∧
        P₂.seqProbes ops ≤ 246 := by
  obtain ⟨step, hstep⟩ := exists_static_cellProbe (n := 4) (w := 8) (by decide)
  let altKeys : List (Fin (2 ^ 4)) := [2, 8]
  obtain ⟨init₁, _, _, _, _, hseq₁⟩ := hstep (by decide) (by decide) sampleKeys (by decide)
  obtain ⟨init₂, _, _, _, _, hseq₂⟩ := hstep (by decide) (by decide) altKeys (by decide)
  let ops : List Query := [.member 0, .member 2, .member 5, .member 8, .member 15, .member 16]
  have hv₁ : (staticMemberSpec 8).ValidHistory (keySet sampleKeys) ops := by
    simp only [ops, StateTransitionSpec.ValidHistory, Fits]; decide
  have hv₂ : (staticMemberSpec 8).ValidHistory (keySet altKeys) ops := by
    simp only [ops, StateTransitionSpec.ValidHistory, Fits]; decide
  obtain ⟨htr₁, hpr₁⟩ := hseq₁ ops hv₁
  obtain ⟨htr₂, hpr₂⟩ := hseq₂ ops hv₂
  refine ⟨step, init₁, init₂, ?_, hpr₁, ?_, hpr₂⟩
  · rw [htr₁]; decide
  · rw [htr₂]; decide

end CslibFrontierTests.WordRAMPerfectHashing

end WordRAMPerfectHashingSection

/-! ## WordRAMPerfectHashingBuild -/

section WordRAMPerfectHashingBuildSection

/-!
# Tests for the Charged Randomized Word-RAM FKS Table Builder

Exercises `Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.BuildHelpers` and `Build` on
concrete deterministic, collision boundary, and end-to-end randomized build-then-lookup witnesses:

* **Secondary insertion collision vs. success (`secTryInsert_collision_vs_success`):** on colliding
  bucket `[0, 1]` with `M = 2` (`4` slots), seed `0` collides (`bOk = 0`) while seed `2` succeeds
  (`bOk = 1`) and writes exact slots `[1, 2, 0, 0]`.
* **Compiled standard-basis randomized builder (`sampleKeys_buildCode_toStandard`):**
  `(buildCode.mapSimulates .exactStandard).program bBase` on `sampleKeys = [0, 1, 7, 15]` at
  `w₀ = 4`, `w = 8`, `inBase = 0`, `outBase = 10` halts almost surely without faulting in expected
  `≤ 5527` instructions, preserves sentinel memory `mem 200 = 42`, and outputs a valid FKS table of
  size `≤ 118` words.
* **End-to-end build-then-lookup (`sampleKeys_build_then_lookup`):** every supported output of
  `buildCode` on `sampleKeys` satisfies `Rep` and answers queries `0` (hit), `5` (colliding miss),
  `15` (boundary hit), and `16` (out-of-universe miss) via `lookupCode.mapSimulates .exactStandard`
  in `≤ 41` deterministic instructions.
* **Empty-set tight-word-width boundary (`emptyKeys_build_then_lookup_w4`):** `keys = []`,
  `w₀ = 2`, `w = 4` (`buildSpace 0 = 9 < 16`) builds without overflowing any constant and answers
  `0` and `15` with `0`.
-/


namespace CslibFrontierTests.WordRAMPerfectHashingBuild

open Cslib.WordRAM Cslib.Probability
open Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM
open Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.Reg
open Cslib.DataStructure.Dictionary.PerfectHashing.WordRAM.BuildReg

/-! ### Deterministic helper boundary tests -/

/-- External `module` framing check: all five exposed `BuildHelpers` subroutines reduce under
`decide` for both preserved and written registers without `import all`. -/
example :
    clog2CapCode.Preserves bBase ∧ ¬clog2CapCode.Preserves bOk ∧
    countAndCheckCode.Preserves bBase ∧ ¬countAndCheckCode.Preserves bOk ∧
    prefixSumsCode.Preserves bBase ∧ ¬prefixSumsCode.Preserves bStart ∧
    scatterKeysCode.Preserves bBase ∧ ¬scatterKeysCode.Preserves bStart ∧
    secTryInsertCode.Preserves bBase ∧ ¬secTryInsertCode.Preserves bOk := by
  decide

/-- Boundary witness for `clog2CapCode_execWithin` without `htarg` or `2 * w₀ ≤ w`:
* at `w₀ = 2`, `w = 3`, `target = 10` (`¬ Fits 3 (2 * 10)` and `2 * 2 > 3`), `clog2CapCode` caps
  at `M = 2`, `2 ^ M = 4`;
* at `w₀ = 0`, `w = 1`, `target = 0`, `clog2CapCode` terminates with `M = 0`, `2 ^ M = 1`. -/
example :
    let mkState (w₀ target : ℕ) : Data rBuild :=
      { regs := fun r =>
          if r = bW0 then w₀
          else if r = bTmp then target
          else if r = bZero then 0
          else if r = bOne then 1
          else 0
        mem := fun _ => 0 }
    (∃ y₁, ExecWithin 3 clog2CapCode (mkState 2 10) y₁ 29 ∧
      y₁.regs bSecBits = 2 ∧ y₁.regs bWidth = 4) ∧
    (∃ y₀, ExecWithin 1 clog2CapCode (mkState 0 0) y₀ 13 ∧
      y₀.regs bSecBits = 0 ∧ y₀.regs bWidth = 1) := by
  intro mkState
  constructor
  · obtain ⟨y₁, hy₁, hm₁, hw₁, _, _⟩ :=
      clog2CapCode_execWithin (w := 3) (w₀ := 2) (target := 10) (d := mkState 2 10)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨y₁, hy₁, hm₁, hw₁⟩
  · obtain ⟨y₀, hy₀, hm₀, hw₀, _, _⟩ :=
      clog2CapCode_execWithin (w := 1) (w₀ := 0) (target := 0) (d := mkState 0 0)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨y₀, hy₀, hm₀, hw₀⟩

/-- On colliding bucket `L = [0, 1]` (`w₀ = 4`, `M = 2`, `4` slots at `[20, 24)`):
* `seed = 0` (`a = 1`) collides `0` and `1` into slot `0`, so `secTryInsertCode` returns `bOk = 0`;
* `seed = 2` (`a = 5`) maps `0 ↦ 0`, `1 ↦ 1`, so `secTryInsertCode` returns `bOk = 1` and stores
  exact slots `[1, 2, 0, 0]`. -/
theorem secTryInsert_collision_vs_success :
    let mkState (sd : ℕ) : Data rBuild :=
      { regs := fun r =>
          if r = bBase then 10
          else if r = bRelOff then 10
          else if r = bStart then 0
          else if r = bTarget then 2
          else if r = bWidth then 4
          else if r = bZero then 0
          else if r = bOne then 1
          else if r = bTwo then 2
          else if r = bMask then 15
          else if r = bShift then 2
          else if r = bSeed then sd
          else 0
        mem := fun a => if a = 0 then 0 else if a = 1 then 1 else 99 }
    (∃ y₀, ExecWithin 8 secTryInsertCode (mkState 0) y₀ 61 ∧ y₀.regs bOk = 0) ∧
    (∃ y₂, ExecWithin 8 secTryInsertCode (mkState 2) y₂ 61 ∧ y₂.regs bOk = 1 ∧
      y₂.mem 20 = 1 ∧ y₂.mem 21 = 2 ∧ y₂.mem 22 = 0 ∧ y₂.mem 23 = 0 ∧ y₂.mem 30 = 99) := by
  intro mkState
  let L : List (Fin (2 ^ 4)) := [0, 1]
  have hslice (sd : ℕ) : ∀ k (hk : k < L.length), (mkState sd).mem (0 + k) = L[k].val := by
    intro k hk
    have hk' : k < 2 := hk
    interval_cases k <;> rfl
  constructor
  · obtain ⟨y₀, hy₀, _, hok, hbit, _, _⟩ := secTryInsertCode_execWithin (w := 8) (w₀ := 4) (M := 2)
      (outBase := 10) (relOff := 10) (sliceBase := 0) (by decide) (by decide) (by decide)
      ⟨0, by decide⟩ (L := L) (by decide) (by decide) (by decide) (by decide) (hslice 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have hnot : ¬Set.InjOn (multiplyShift 4 2 ⟨0, by decide⟩) (L.toFinset : Set (Fin 16)) := by
      intro hinj
      have h0 : (0 : Fin 16) ∈ (L.toFinset : Set (Fin 16)) := by decide
      have h1 : (1 : Fin 16) ∈ (L.toFinset : Set (Fin 16)) := by decide
      have heq := hinj h0 h1 (by decide)
      exact absurd heq (by decide)
    have h0 : y₀.regs bOk = 0 := by
      rcases hbit with h0 | h1
      · exact h0
      · exact absurd (hok.mp h1) hnot
    exact ⟨y₀, hy₀, h0⟩
  · obtain ⟨y₂, hy₂, _, hok, _, hsl, hfr⟩ := secTryInsertCode_execWithin (w := 8) (w₀ := 4) (M := 2)
      (outBase := 10) (relOff := 10) (sliceBase := 0) (by decide) (by decide) (by decide)
      ⟨2, by decide⟩ (L := L) (by decide) (by decide) (by decide) (by decide) (hslice 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
    have hinj : Set.InjOn (multiplyShift 4 2 ⟨2, by decide⟩) (L.toFinset : Set (Fin 16)) := by
      have h : ∀ x ∈ L.toFinset, ∀ y ∈ L.toFinset,
          multiplyShift 4 2 ⟨2, by decide⟩ x = multiplyShift 4 2 ⟨2, by decide⟩ y → x = y := by
        decide
      exact fun x hx y hy hxy => h x hx y hy hxy
    have h1 : y₂.regs bOk = 1 := hok.mpr hinj
    have hs := hsl h1
    refine ⟨y₂, hy₂, h1,
      (hs 0 (by decide)).2 0 (by decide) (by decide),
      (hs 1 (by decide)).2 1 (by decide) (by decide),
      (hs 2 (by decide)).1.mpr (by decide),
      (hs 3 (by decide)).1.mpr (by decide),
      (hfr 30 (by decide)).trans (by decide)⟩

/-! ### End-to-end randomized FKS build and lookup tests -/

/-- Four distinct `4`-bit keys (`0`, `1`, `7`, `15`). -/
def sampleKeys : List (Fin (2 ^ 4)) := [0, 1, 7, 15]

/-- Initial `8`-bit Word-RAM state holding `sampleKeys` at `[0, 4)`, output base `10`, and
sentinel `mem 200 = 42` outside `[10, 10 + buildSpace 4) = [10, 183)`. -/
def sampleInputData : Data rBuild where
  regs r :=
    if r = bIn then 0
    else if r = bN then 4
    else if r = bW0 then 4
    else if r = bBase then 10
    else 0
  mem a :=
    if a = 0 then 0
    else if a = 1 then 1
    else if a = 2 then 7
    else if a = 3 then 15
    else if a = 200 then 42
    else 0

private theorem sampleInputData_keys :
    ∀ i (hi : i < sampleKeys.length), sampleInputData.mem (0 + i) = sampleKeys[i].val := by
  intro i hi
  have hi' : i < 4 := hi
  interval_cases i <;> rfl

private theorem sampleInputData_bounded : sampleInputData.Bounded 8 := by
  refine ⟨fun i => ?_, fun a => ?_⟩
  · fin_cases i <;> decide
  · dsimp only [sampleInputData]; split_ifs <;> decide

/-- Compiled standard-basis randomized builder on `sampleKeys` (`w₀ = 4`, `w = 8`): halts almost
surely without faulting in expected `≤ 5527` instructions, preserves sentinel `mem 200 = 42`, and
produces a valid FKS table of size `≤ 118` words on every supported outcome. -/
theorem sampleKeys_buildCode_toStandard :
    ∃ μ : PMF (Data rBuild),
      expectedTime 8 ((buildCode.mapSimulates .exactStandard).program bBase)
        ⟨0, sampleInputData⟩ ≤ (5527 : ℕ) ∧
      RandFaultFree 8 ((buildCode.mapSimulates .exactStandard).program bBase)
        ⟨0, sampleInputData⟩ ∧
      AlmostSurelyHalts 8 ((buildCode.mapSimulates .exactStandard).program bBase)
        ⟨0, sampleInputData⟩ ∧
      ∀ y ∈ μ.support,
        y.Bounded 8 ∧ y.regs bBase = 10 ∧ y.mem 200 = 42 ∧
        ∃ T : Table 4, T.Valid sampleKeys ∧ T.wordSize sampleKeys ≤ 118 ∧
          T.StoredAt sampleKeys 10 y.mem := by
  obtain ⟨μ, hexp, hff, hash, _, hsupp⟩ := buildCode_toStandard_program_halts (w := 8) (w₀ := 4)
    (inBase := 0) (outBase := 10) (by decide) (by decide) (keys := sampleKeys) (by decide)
    (by decide) (by decide) (by decide) sampleInputData_bounded sampleInputData_keys
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨μ, hexp, hff, hash, fun y hy => ?_⟩
  obtain ⟨hybdd, hb, ⟨T, hvalid, _, hws, hst⟩, hfr⟩ := hsupp y hy
  exact ⟨hybdd, hb, (hfr 200 (by decide)).trans (by decide), T, hvalid, hws, hst⟩

/-- End-to-end build-then-lookup on `sampleKeys` (`w₀ = 4`, `w = 8`): every supported output of
`buildCode` satisfies `Rep` and answers `0` (`1`), `5` (`0`), `15` (`1`), and `16` (`0`) in `≤ 41`
standard-basis deterministic instructions. -/
theorem sampleKeys_build_then_lookup :
    ∃ μ,
      ExecCodeDist 8 (buildCode.mapSimulates .exactStandard) sampleInputData μ 5526 ∧
      ∀ y ∈ μ.support,
        (∃ z, ExecWithin 8 (lookupCode.mapSimulates .exactStandard)
          ⟨encode 10 (.member 0), y.mem⟩ z 41 ∧ z.regs regOut = 1) ∧
        (∃ z, ExecWithin 8 (lookupCode.mapSimulates .exactStandard)
          ⟨encode 10 (.member 5), y.mem⟩ z 41 ∧ z.regs regOut = 0) ∧
        (∃ z, ExecWithin 8 (lookupCode.mapSimulates .exactStandard)
          ⟨encode 10 (.member 15), y.mem⟩ z 41 ∧ z.regs regOut = 1) ∧
        (∃ z, ExecWithin 8 (lookupCode.mapSimulates .exactStandard)
          ⟨encode 10 (.member 16), y.mem⟩ z 41 ∧ z.regs regOut = 0) := by
  obtain ⟨μ, _, hstd, hlu⟩ := build_then_lookup (w := 8) (w₀ := 4) (inBase := 0) (outBase := 10)
    (by decide) (by decide) (keys := sampleKeys) (by decide) (by decide) (by decide) (by decide)
    sampleInputData_bounded sampleInputData_keys (by decide) (by decide) (by decide) (by decide)
  refine ⟨μ, hstd, fun y hy => ?_⟩
  obtain ⟨_, _, z0, hz0, _, h0⟩ := hlu y hy 0 (by decide)
  obtain ⟨_, _, z5, hz5, _, h5⟩ := hlu y hy 5 (by decide)
  obtain ⟨_, _, z15, hz15, _, h15⟩ := hlu y hy 15 (by decide)
  obtain ⟨_, _, z16, hz16, _, h16⟩ := hlu y hy 16 (by decide)
  exact ⟨⟨z0, hz0, by simpa [show (0 : ℕ) ∈ keySet sampleKeys by decide] using h0⟩,
    ⟨z5, hz5, by simpa [show (5 : ℕ) ∉ keySet sampleKeys by decide] using h5⟩,
    ⟨z15, hz15, by simpa [show (15 : ℕ) ∈ keySet sampleKeys by decide] using h15⟩,
    ⟨z16, hz16, by simpa [show (16 : ℕ) ∉ keySet sampleKeys by decide] using h16⟩⟩

/-- Tight-word-width empty-set boundary (`keys = []`, `w₀ = 2`, `w = 4`, `buildSpace 0 = 9 < 16`):
verifies `buildCode` never overflows constants even at `w = 4` and answers `0` and `15` with `0`. -/
theorem emptyKeys_build_then_lookup_w4 :
    let x₀ : Data rBuild :=
      { regs := fun r =>
          if r = bIn then 9
          else if r = bN then 0
          else if r = bW0 then 2
          else if r = bBase then 0
          else 0
        mem := fun _ => 0 }
    ∃ μ,
      ExecCodeDist 4 buildCode x₀ μ 214 ∧
      ∀ y ∈ μ.support,
        (∃ z, ExecWithin 4 lookupCode ⟨encode 0 (.member 0), y.mem⟩ z 41 ∧ z.regs regOut = 0) ∧
        (∃ z, ExecWithin 4 lookupCode ⟨encode 0 (.member 15), y.mem⟩ z 41 ∧ z.regs regOut = 0) := by
  intro x₀
  have hbdd : x₀.Bounded 4 := by
    refine ⟨fun i => ?_, fun _ => fits_zero 4⟩
    fin_cases i <;> decide
  obtain ⟨μ, hex, _, hlu⟩ := build_then_lookup (w := 4) (w₀ := 2) (inBase := 9) (outBase := 0)
    (by decide) (by decide) (keys := ([] : List (Fin (2 ^ 2)))) (by decide) (by decide)
    (by decide) (by decide) hbdd (fun _ hi => by simp at hi)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨μ, hex, fun y hy => ?_⟩
  obtain ⟨_, ⟨z0, hz0, _, h0⟩, _⟩ := hlu y hy 0 (by decide)
  obtain ⟨_, ⟨z15, hz15, _, h15⟩, _⟩ := hlu y hy 15 (by decide)
  exact ⟨⟨z0, hz0, by simpa [keySet] using h0⟩, ⟨z15, hz15, by simpa [keySet] using h15⟩⟩

end CslibFrontierTests.WordRAMPerfectHashingBuild

end WordRAMPerfectHashingBuildSection
