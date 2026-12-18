/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Languages.Slice
public import CslibFrontier.Computability.BranchingProgram.WidthBP
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.Quantitative
import CslibFrontier.Computability.Complexity.FineGrained.ContractionCircuitCounting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Foundations.Data.Nat.SqrtLog.Shifted
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# De Morgan compilation, exact `#SAT`, and `E^NP` transfer for width-`w` branching programs

Building on the canonical encoded `WidthBPInstance` model in
`CslibFrontier.Computability.BranchingProgram.WidthBP`, this module proves two original results:

1. **Closed-form De Morgan circuit compiler and native `MultiTapeTM` polynomial-space exact
   `#SAT`** (`compileWidthBP`, `size_compileWidthBP_le_six_mul`, `size_compileWidthBP_le`,
   `eval_compileWidthBP`, `satCount_compileWidthBP`, `exists_widthBP_sharpSatCounter`): compiles
   any `P : WidthBPInstance` in polynomial time to an equivalent De Morgan circuit of size
   `O(w * ⌈log₂(w + 2)⌉ * (L + 1) + 1)` (at most `6 * w * ⌈log₂ w⌉ * (L + 1)` gates for `w ≥ 2`),
   feeding directly into `ContractionCounting.exists_booleanCircuitSatCounter` [OpenAI2026ETH].
2. **`E^NP` all-width transfer corollary** (`exists_mem_ENP_frequently_widthBP_length_gt`): an
   original transfer corollary of the already-registered
   `Cslib.Complexity.exists_mem_ENP_frequently_lt_circuitComplexity` ([Williams2010],
   [Williams2014], relying internally on the contraction counter of the non-peer-reviewed
   manuscript [OpenAI2026ETH]). Throughout the super-linear regime `w * log₂ w ≤ c * N`
   (`c < 1 / 2`), the elementary finite-monoid Nečiporuk bound
   `mul_le_length_monoidProgram_elementDistinctness` in
   `CslibFrontier.Computability.BranchingProgram.MonoidNechiporuk` (on explicit
   `elementDistinctness ∈ P`) strictly dominates this lower bound, and deterministic
   `CslibFrontier.Computability.BranchingProgram.Nechiporuk` (`size = w * L = Ω(N² / log² N)`)
   dominates the `w * (L + 1)` node count across all widths; only in the narrow sub-linear
   high-width window `w = Θ(N / log₂ N)` does the `+ m` term of `MonoidNechiporuk` become vacuous
   at `L = 0` while this transfer still forces `L + 1 > Ω(√(log N))`.

## Main definitions

* `Cslib.BranchingPrograms.compileWidthBP`: polynomial-time De Morgan circuit compiler of size
  `O(w * ⌈log₂(w + 2)⌉ * (L + 1) + 1)`.

## Main results

* `Cslib.BranchingPrograms.size_compileWidthBP_le_six_mul`,
  `Cslib.BranchingPrograms.size_compileWidthBP_le`, `Cslib.BranchingPrograms.eval_compileWidthBP`,
  `Cslib.BranchingPrograms.satCount_compileWidthBP`: size upper bounds, semantic correctness, and
  `#SAT` preservation of `compileWidthBP`.
* `Cslib.BranchingPrograms.exists_widthBP_sharpSatCounter`: native `MultiTapeTM` polynomial-space
  exact `#SAT` for width-`w` branching programs.
* `Cslib.BranchingPrograms.exists_mem_ENP_frequently_widthBP_length_gt`: `E^NP`-transfer
  corollary of `compileWidthBP` and `exists_mem_ENP_frequently_lt_circuitComplexity`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH] (non-peer-reviewed manuscript)
* [R. Williams, *Improving exhaustive search implies superpolynomial lower bounds*][Williams2010]
* [R. Williams, *Non-uniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
  Turing.MultiTapeTM Filter

/-! #### Closed-form De Morgan circuit compiler for `WidthBPInstance` -/

private def bpStepGateCount (w b : ℕ) : ℕ :=
  3 * w * b + 4 * b + 1

private def bpStateWire (n w b startMod t r : ℕ) : ℕ :=
  match t with
  | 0 => if startMod.testBit r then n + 1 else n
  | t' + 1 => n + (2 + t' * bpStepGateCount w b + b + 3 * w * b + 3 * r + 3)

private def bpNegGates (n w b startMod t : ℕ) : List (Boolean.Op × List ℕ) :=
  (List.range b).map fun r => (.not, [bpStateWire n w b startMod t r])

private def bpMintermOne (n w b startMod t base s : ℕ) : List (Boolean.Op × List ℕ) :=
  (List.range b).map fun r =>
    let mBase := base + b + s * b
    let prev := if r == 0 then n + 1 else n + mBase + r - 1
    let lit := if s.testBit r then bpStateWire n w b startMod t r else n + base + r
    (.and, [prev, lit])

private def bpMintermGates (n w b startMod t base : ℕ) : List (Boolean.Op × List ℕ) :=
  (List.range w).flatMap (bpMintermOne n w b startMod t base)

private def bpEqWire (n b base s : ℕ) : ℕ :=
  if b == 0 then n + 1 else n + base + b + s * b + b - 1

private def bpTabRow (n w b base : ℕ) (tbl : List ℕ) (tabBase r : ℕ) :
    List (Boolean.Op × List ℕ) :=
  (List.range w).map fun s =>
    let rBase := tabBase + r * w
    let prev := if s == 0 then n else n + rBase + s - 1
    let rhs := if (tbl.getD s 0 % w).testBit r then bpEqWire n b base s else n
    (.or, [prev, rhs])

private def bpTabGates (n w b base : ℕ) (tbl : List ℕ) (tabBase : ℕ) :
    List (Boolean.Op × List ℕ) :=
  (List.range b).flatMap (bpTabRow n w b base tbl tabBase)

private def bpMuxBit (n w b base : ℕ) (st : WidthBPStep) (r : ℕ) :
    List (Boolean.Op × List ℕ) :=
  let varWire := if st.var < n then st.var else n
  let falseBase := base + b + w * b
  let trueBase := falseBase + b * w
  let muxBase := trueBase + b * w
  let mBase := muxBase + 1 + 3 * r
  [(.and, [varWire, n + trueBase + r * w + w - 1]),
   (.and, [n + muxBase, n + falseBase + r * w + w - 1]),
   (.or, [n + mBase, n + mBase + 1])]

private def bpMuxGates (n w b base : ℕ) (st : WidthBPStep) : List (Boolean.Op × List ℕ) :=
  (.not, [if st.var < n then st.var else n]) ::
    (List.range b).flatMap (bpMuxBit n w b base st)

private def bpStepGates (n w b startMod : ℕ) (st : WidthBPStep) (t : ℕ) :
    List (Boolean.Op × List ℕ) :=
  let base := 2 + t * bpStepGateCount w b
  let falseBase := base + b + w * b
  let trueBase := falseBase + b * w
  bpNegGates n w b startMod t ++
    bpMintermGates n w b startMod t base ++
    bpTabGates n w b base st.mapFalse falseBase ++
    bpTabGates n w b base st.mapTrue trueBase ++
    bpMuxGates n w b base st

private def bpFinalGates (n w b startMod L : ℕ) (acc : List ℕ) : List (Boolean.Op × List ℕ) :=
  let fBase := 2 + L * bpStepGateCount w b
  let accBase := fBase + b + w * b
  bpNegGates n w b startMod L ++
    bpMintermGates n w b startMod L fBase ++
    (List.range w).map fun s =>
      let prev := if s == 0 then n else n + accBase + s - 1
      let rhs := if acc.any (· == s) then bpEqWire n b fBase s else n
      (.or, [prev, rhs])

private def compileWidthBPCode (P : WidthBPInstance) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  let n := P.numInputs
  let w := P.width
  if w = 0 then
    ([(.const false, [])], [n])
  else
    let b := Nat.clog 2 w
    let startMod := P.startState % w
    let L := P.steps.length
    let fBase := 2 + L * bpStepGateCount w b
    let gates :=
      [(.const false, []), (.const true, [])] ++
        P.steps.zipIdx.flatMap (fun p => bpStepGates n w b startMod p.1 p.2) ++
        bpFinalGates n w b startMod L P.acceptStates
    let outWire := n + fBase + b + w * b + w - 1
    (gates, [outWire])

private theorem length_bpNegGates (n w b startMod t : ℕ) :
    (bpNegGates n w b startMod t).length = b := by
  simp only [bpNegGates, List.length_map, List.length_range]

private theorem length_bpMintermGates (n w b startMod t base : ℕ) :
    (bpMintermGates n w b startMod t base).length = w * b := by
  simpa only [bpMintermGates, List.length_range] using
    List.length_flatMap_of_forall_length_eq (l := List.range w)
      (f := bpMintermOne n w b startMod t base) (k := b)
      fun _ _ => by simp only [bpMintermOne, List.length_map, List.length_range]

private theorem length_bpTabGates (n w b base : ℕ) (tbl : List ℕ) (tabBase : ℕ) :
    (bpTabGates n w b base tbl tabBase).length = b * w := by
  simpa only [bpTabGates, List.length_range] using
    List.length_flatMap_of_forall_length_eq (l := List.range b)
      (f := bpTabRow n w b base tbl tabBase) (k := w)
      fun _ _ => by simp only [bpTabRow, List.length_map, List.length_range]

private theorem length_bpMuxGates (n w b base : ℕ) (st : WidthBPStep) :
    (bpMuxGates n w b base st).length = 1 + 3 * b := by
  rw [bpMuxGates, List.length_cons,
    List.length_flatMap_of_forall_length_eq (l := List.range b) (f := bpMuxBit n w b base st)
      (k := 3) fun _ _ => rfl,
    List.length_range]
  ring

private theorem length_bpStepGates (n w b startMod : ℕ) (st : WidthBPStep) (t : ℕ) :
    (bpStepGates n w b startMod st t).length = bpStepGateCount w b := by
  simp only [bpStepGates, List.length_append, length_bpNegGates, length_bpMintermGates,
    length_bpTabGates, length_bpMuxGates, bpStepGateCount]
  ring

private theorem length_bpFinalGates (n w b startMod L : ℕ) (acc : List ℕ) :
    (bpFinalGates n w b startMod L acc).length = b + w * b + w := by
  simp only [bpFinalGates, List.length_append, length_bpNegGates, length_bpMintermGates,
    List.length_map, List.length_range]

private theorem length_zipIdx_bpStepGates (n w b startMod : ℕ) (steps : List WidthBPStep) :
    (steps.zipIdx.flatMap fun p => bpStepGates n w b startMod p.1 p.2).length =
      steps.length * bpStepGateCount w b := by
  simpa only [List.length_zipIdx] using
    List.length_flatMap_of_forall_length_eq (l := steps.zipIdx)
      (f := fun p => bpStepGates n w b startMod p.1 p.2) (k := bpStepGateCount w b)
      fun p _ => length_bpStepGates n w b startMod p.1 p.2

private theorem length_compileWidthBPCode_of_pos {P : WidthBPInstance} (hw : P.width ≠ 0) :
    (compileWidthBPCode P).1.length =
      2 + P.steps.length * bpStepGateCount P.width (Nat.clog 2 P.width) +
        (Nat.clog 2 P.width + P.width * Nat.clog 2 P.width + P.width) := by
  simp only [compileWidthBPCode, hw, ↓reduceIte, List.length_append, List.length_cons,
    List.length_nil, length_bpFinalGates, length_zipIdx_bpStepGates]

private theorem bpStateWire_lt {n w b startMod t r : ℕ} (hr : r < b) :
    bpStateWire n w b startMod t r < n + (2 + t * bpStepGateCount w b) := by
  cases t with
  | zero => simp only [bpStateWire, Nat.zero_mul, Nat.add_zero]; split_ifs <;> omega
  | succ t' => simp only [bpStateWire, Nat.succ_mul, bpStepGateCount]; omega

private theorem bpEqWire_lt {n w b base s : ℕ} (hbase : 2 ≤ base) (hs : s < w) :
    bpEqWire n b base s < n + (base + b + w * b) := by
  simp only [bpEqWire]
  split_ifs with hb
  · omega
  · have hb0 : b ≠ 0 := by simpa only [beq_iff_eq] using hb
    have hmul : s * b + b ≤ w * b := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right b hs
    omega

private theorem isCodeFrom_bpNegGates {n w b startMod t base : ℕ}
    (hbase : 2 + t * bpStepGateCount w b ≤ base) :
    Program.IsCodeFrom Boolean.signature n base (bpNegGates n w b startMod t) := by
  refine Program.isCodeFrom_of_forall fun g hg => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hg
  refine ⟨rfl, fun i hi => ?_⟩
  rw [List.mem_singleton] at hi; subst hi
  have hlt := bpStateWire_lt (n := n) (w := w) (b := b) (startMod := startMod) (t := t)
    (List.mem_range.1 hr)
  omega

private theorem isCodeFrom_bpMintermGates {n w b startMod t base : ℕ}
    (ht : 2 + t * bpStepGateCount w b ≤ base) :
    Program.IsCodeFrom Boolean.signature n (base + b) (bpMintermGates n w b startMod t base) := by
  refine Program.isCodeFrom_flatMap_range (K := b)
    (fun _ _ => by simp only [bpMintermOne, List.length_map, List.length_range]) fun s _ => ?_
  refine Program.isCodeFrom_of_getElem fun r hr => ?_
  rw [bpMintermOne, List.length_map, List.length_range] at hr
  simp only [bpMintermOne, List.getElem_map, List.getElem_range]
  refine ⟨rfl, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · split_ifs <;> omega
  · split_ifs
    · have hlt := bpStateWire_lt (n := n) (w := w) (b := b) (startMod := startMod) (t := t) hr
      omega
    · omega

private theorem isCodeFrom_bpTabGates {n w b base : ℕ} (hbase : 2 ≤ base)
    (tbl : List ℕ) {tabBase : ℕ} (htab : base + b + w * b ≤ tabBase) :
    Program.IsCodeFrom Boolean.signature n tabBase (bpTabGates n w b base tbl tabBase) := by
  refine Program.isCodeFrom_flatMap_range (K := w)
    (fun _ _ => by simp only [bpTabRow, List.length_map, List.length_range]) fun r _ => ?_
  refine Program.isCodeFrom_of_getElem fun s hs => ?_
  rw [bpTabRow, List.length_map, List.length_range] at hs
  simp only [bpTabRow, List.getElem_map, List.getElem_range]
  refine ⟨rfl, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · split_ifs <;> omega
  · split_ifs
    · have hlt := bpEqWire_lt (n := n) (w := w) (b := b) hbase hs
      omega
    · omega

private theorem isCodeFrom_bpMuxGates {n w b base : ℕ} (hw : 1 ≤ w) (hbase : 2 ≤ base)
    (st : WidthBPStep) :
    Program.IsCodeFrom Boolean.signature n (base + b + w * b + b * w + b * w)
      (bpMuxGates n w b base st) := by
  let falseBase := base + b + w * b
  let trueBase := falseBase + b * w
  let muxBase := trueBase + b * w
  change Program.IsCodeFrom Boolean.signature n muxBase ((Boolean.Op.not, _) :: _)
  rw [Program.isCodeFrom_cons]
  refine ⟨⟨rfl, fun i hi => by rw [List.mem_singleton] at hi; subst hi; split_ifs <;> omega⟩, ?_⟩
  refine Program.isCodeFrom_flatMap_range (K := 3) (fun _ _ => rfl) fun r hr => ?_
  have hrw : r * w + w ≤ b * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w hr
  simp only [bpMuxBit]
  rw [Program.isCodeFrom_cons, Program.isCodeFrom_cons, Program.isCodeFrom_cons]
  refine ⟨⟨rfl, fun i hi => ?_⟩, ⟨rfl, fun i hi => ?_⟩, ⟨rfl, fun i hi => ?_⟩, trivial⟩ <;>
    (simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl) <;>
    first | (split_ifs <;> omega) | omega

private theorem isCodeFrom_bpStepGates {n w b startMod : ℕ} (hw : 1 ≤ w) (st : WidthBPStep)
    (t : ℕ) :
    Program.IsCodeFrom Boolean.signature n (2 + t * bpStepGateCount w b)
      (bpStepGates n w b startMod st t) := by
  have hbase2 : 2 ≤ 2 + t * bpStepGateCount w b := Nat.le_add_right 2 _
  unfold bpStepGates
  rw [Program.isCodeFrom_append, Program.isCodeFrom_append, Program.isCodeFrom_append,
    Program.isCodeFrom_append]
  simp only [List.length_append, length_bpNegGates, length_bpMintermGates, length_bpTabGates,
    ← Nat.add_assoc]
  exact ⟨⟨⟨⟨isCodeFrom_bpNegGates le_rfl, isCodeFrom_bpMintermGates le_rfl⟩,
    isCodeFrom_bpTabGates hbase2 st.mapFalse le_rfl⟩,
    isCodeFrom_bpTabGates hbase2 st.mapTrue (Nat.le_add_right _ _)⟩,
    isCodeFrom_bpMuxGates hw hbase2 st⟩

private theorem isCodeFrom_bpFinalGates {n w b startMod L : ℕ} (acc : List ℕ) :
    Program.IsCodeFrom Boolean.signature n (2 + L * bpStepGateCount w b)
      (bpFinalGates n w b startMod L acc) := by
  have hfBase2 : 2 ≤ 2 + L * bpStepGateCount w b := Nat.le_add_right 2 _
  unfold bpFinalGates
  rw [Program.isCodeFrom_append, Program.isCodeFrom_append]
  simp only [List.length_append, length_bpNegGates, length_bpMintermGates, ← Nat.add_assoc]
  refine ⟨⟨isCodeFrom_bpNegGates le_rfl, isCodeFrom_bpMintermGates le_rfl⟩,
    Program.isCodeFrom_of_getElem fun s hs => ?_⟩
  rw [List.length_map, List.length_range] at hs
  simp only [List.getElem_map, List.getElem_range]
  refine ⟨rfl, fun i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · split_ifs <;> omega
  · split_ifs
    · have hlt := bpEqWire_lt (n := n) (w := w) (b := b) hfBase2 hs; omega
    · omega

private theorem isSome_ofCode_compileWidthBPCode (P : WidthBPInstance) :
    (Circuit.ofCode (σ := Boolean.signature) P.numInputs 1 (compileWidthBPCode P)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  unfold compileWidthBPCode
  by_cases hw : P.width = 0
  · simp only [hw, ↓reduceIte, List.length_cons, List.length_nil, List.mem_singleton, forall_eq]
    rw [Program.isCodeFrom_cons]
    exact ⟨⟨⟨rfl, fun _ h => nomatch h⟩, trivial⟩, trivial, by omega⟩
  · simp only [hw, ↓reduceIte, List.length_cons, List.length_nil, List.mem_singleton, forall_eq]
    have hw1 : 1 ≤ P.width := Nat.pos_of_ne_zero hw
    let n := P.numInputs; let w := P.width; let b := Nat.clog 2 w; let startMod := P.startState % w
    have hzip : ∀ (l : List WidthBPStep) (t₀ : ℕ),
        Program.IsCodeFrom Boolean.signature n (2 + t₀ * bpStepGateCount w b)
          ((l.zipIdx t₀).flatMap fun p => bpStepGates n w b startMod p.1 p.2) := fun l => by
      induction l with
      | nil => intro _; rw [List.zipIdx_nil, List.flatMap_nil]; trivial
      | cons st l ih =>
        intro t₀
        rw [List.zipIdx_cons, List.flatMap_cons, Program.isCodeFrom_append, length_bpStepGates]
        refine ⟨isCodeFrom_bpStepGates hw1 st t₀, ?_⟩
        rw [show 2 + t₀ * bpStepGateCount w b + bpStepGateCount w b =
          2 + (t₀ + 1) * bpStepGateCount w b by ring]
        exact ih (t₀ + 1)
    refine ⟨?_, trivial, ?_⟩
    · rw [Program.isCodeFrom_append, Program.isCodeFrom_append]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
        length_zipIdx_bpStepGates]
      rw [Program.isCodeFrom_cons, Program.isCodeFrom_cons]
      exact ⟨⟨⟨⟨rfl, fun _ h => nomatch h⟩, ⟨rfl, fun _ h => nomatch h⟩, trivial⟩,
        by simpa only [Nat.zero_mul, Nat.add_zero] using hzip P.steps 0⟩,
        isCodeFrom_bpFinalGates P.acceptStates⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, length_bpFinalGates,
        length_zipIdx_bpStepGates]
      omega

/-- Compile a `WidthBPInstance` into an equivalent canonical De Morgan circuit of size
`O(w * ⌈log₂(w + 2)⌉ * (L + 1) + 1)`. -/
def compileWidthBP (P : WidthBPInstance) : Circuit Boolean.signature P.numInputs 1 :=
  (Circuit.ofCode P.numInputs 1 (compileWidthBPCode P)).get
    (isSome_ofCode_compileWidthBPCode P)

private theorem code_compileWidthBP (P : WidthBPInstance) :
    (compileWidthBP P).code = compileWidthBPCode P :=
  Circuit.code_of_ofCode_eq_some (Option.some_get (isSome_ofCode_compileWidthBPCode P)).symm

/-- Gate-count upper bound for `compileWidthBP`: for `2 ≤ P.width`,
`(compileWidthBP P).size ≤ 6 * P.width * Nat.clog 2 P.width * (P.steps.length + 1)`. -/
theorem size_compileWidthBP_le_six_mul {P : WidthBPInstance} (hw : 2 ≤ P.width) :
    (compileWidthBP P).size ≤ 6 * P.width * Nat.clog 2 P.width * (P.steps.length + 1) := by
  have hne : P.width ≠ 0 := by omega
  have hsz : (compileWidthBP P).size = (compileWidthBPCode P).1.length := by
    rw [← Circuit.length_code_fst, code_compileWidthBP]
  rw [hsz, length_compileWidthBPCode_of_pos hne, bpStepGateCount]
  set w := P.width; set b := Nat.clog 2 w
  have hb1 : 1 ≤ b := (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)
  have hstep : 3 * w * b + 4 * b + 1 ≤ 6 * w * b := by nlinarith
  have hfin : 2 + (b + w * b + w) ≤ 6 * w * b := by nlinarith
  have hmul := Nat.mul_le_mul_left P.steps.length hstep
  linarith

/-- Uniform gate-count upper bound for `compileWidthBP` valid for all `P : WidthBPInstance`
(including `P.width ≤ 1`). -/
theorem size_compileWidthBP_le (P : WidthBPInstance) :
    (compileWidthBP P).size ≤
      6 * (P.width * Nat.clog 2 (P.width + 2) * (P.steps.length + 1) + 1) := by
  have hsz : (compileWidthBP P).size = (compileWidthBPCode P).1.length := by
    rw [← Circuit.length_code_fst, code_compileWidthBP]
  rw [hsz]
  by_cases hw : P.width = 0
  · simp only [compileWidthBPCode, hw, ↓reduceIte, List.length_cons, List.length_nil]
    omega
  · rw [length_compileWidthBPCode_of_pos hw, bpStepGateCount]
    set w := P.width; set b := Nat.clog 2 w; set B := Nat.clog 2 (w + 2)
    have hbB : b ≤ B := Nat.clog_mono_right 2 (by omega)
    have hB2 : 2 ≤ B := (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)
    have hw1 : 1 ≤ w := Nat.pos_of_ne_zero hw
    have hstep : 3 * w * b + 4 * b + 1 ≤ 6 * w * B := by
      rcases eq_or_lt_of_le hw1 with h1 | hw2
      · have hb0 : b = 0 := by rw [show b = Nat.clog 2 w from rfl, ← h1, Nat.clog_one_right]
        rw [hb0]; nlinarith
      · nlinarith
    have hfin : 2 + (b + w * b + w) ≤ 6 * w * B + 6 := by nlinarith
    have hmul := Nat.mul_le_mul_left P.steps.length hstep
    linarith

/-! #### Semantic correctness of `compileWidthBP` -/

private theorem range_split_at {N idx : ℕ} (hi : idx < N) :
    List.range N = List.range idx ++ [idx] ++ (List.range (N - (idx + 1))).map ((idx + 1) + ·) := by
  rw [← List.range_succ, ← List.range_add, Nat.add_sub_cancel' (Nat.succ_le_of_lt hi)]

private theorem getD_of_prefix {α : Type*} {u v : List α} (h : u <+: v) {i : ℕ}
    (hi : i < u.length) (d : α) : v.getD i d = u.getD i d := by
  obtain ⟨t, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

private theorem evalCode_singleton_getD (val : List Bool) (g : Boolean.Op × List ℕ) :
    (evalCode Boolean.interpretation false val [g]).getD val.length false =
      Boolean.interpretation g.1 (fun a => g.2[a.val]?.elim false fun x => val.getD x false) := by
  rw [show [g] = [] ++ [g] from rfl, evalCode_append_singleton, evalCode_nil,
    List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]

private theorem evalCode_const_pair (val : List Bool) :
    evalCode Boolean.interpretation false val
      [(Boolean.Op.const false, []), (Boolean.Op.const true, [])] = val ++ [false, true] := by
  rw [evalCode_layer _ _ _ _ (by simp)]
  rfl

private theorem getD_evalCode_flatMap_range {N c idx wire : ℕ}
    {f : ℕ → List (Boolean.Op × List ℕ)} {val : List Bool}
    (hidx : idx < N) (hlen : ∀ i < N, (f i).length = c)
    (hw : wire < val.length + (idx + 1) * c) :
    (evalCode Boolean.interpretation false val ((List.range N).flatMap f)).getD wire false =
      (evalCode Boolean.interpretation false
        (evalCode Boolean.interpretation false val ((List.range idx).flatMap f))
        (f idx)).getD wire false := by
  rw [range_split_at hidx, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
    evalCode_append, evalCode_append]
  refine getD_evalCode_of_lt _ _ _ _ ?_
  rw [length_evalCode, length_evalCode,
    List.length_flatMap_of_forall_length_eq (k := c)
      (fun i hi => hlen i ((List.mem_range.1 hi).trans hidx)),
    List.length_range, hlen idx hidx]
  rw [Nat.succ_mul] at hw
  omega

private theorem getD_evalCode_binScan (isOr : Bool) {m initWire : ℕ}
    {rhsWire : ℕ → ℕ} {val : List Bool} {rhsVal : ℕ → Bool}
    (hm : 1 ≤ m) (hinit_lt : initWire < val.length)
    (hrhs_lt : ∀ j < m, rhsWire j < val.length)
    (hrhs_eq : ∀ j < m, val.getD (rhsWire j) false = rhsVal j) :
    let op := if isOr then Boolean.Op.or else Boolean.Op.and
    let fn := if isOr then (· || ·) else (· && ·)
    (evalCode Boolean.interpretation false val
      ((List.range m).map fun j =>
        (op, [if j == 0 then initWire else val.length + j - 1, rhsWire j]))).getD
        (val.length + m - 1) false =
      (List.range m).foldl (fun acc j => fn acc (rhsVal j)) (val.getD initWire false) := by
  intro op fn
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, evalCode_append_singleton,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    set pref := evalCode Boolean.interpretation false val ((List.range m).map _)
    have hplen : pref.length = val.length + m := by
      dsimp only [pref]
      rw [length_evalCode, List.length_map, List.length_range]
    rw [show val.length + (m + 1) - 1 = pref.length by omega,
      List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
    have hprev : pref.getD (if m == 0 then initWire else val.length + m - 1) false =
        (List.range m).foldl (fun acc j => fn acc (rhsVal j)) (val.getD initWire false) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [beq_self_eq_true, ↓reduceIte, List.range_zero, List.foldl_nil]
        exact getD_evalCode_of_lt _ _ _ _ hinit_lt
      · rw [ite_eq_right (by simpa only [beq_iff_eq] using hm0)]
        exact ih (Nat.pos_of_ne_zero hm0)
          (fun j hj => hrhs_lt j (Nat.lt_succ_of_lt hj))
          (fun j hj => hrhs_eq j (Nat.lt_succ_of_lt hj))
    have hrhs : pref.getD (rhsWire m) false = rhsVal m :=
      (getD_evalCode_of_lt _ _ _ _ (hrhs_lt m (Nat.lt_succ_self m))).trans
        (hrhs_eq m (Nat.lt_succ_self m))
    have hstep : Boolean.interpretation op
        (fun a => ([if m == 0 then initWire else val.length + m - 1, rhsWire m][a.val]?.elim
          false (pref.getD · false))) =
        fn (pref.getD (if m == 0 then initWire else val.length + m - 1) false)
          (pref.getD (rhsWire m) false) := by
      cases isOr <;> rfl
    rw [hstep, hprev, hrhs]

private theorem getD_evalCode_bpNegGates {n w b startMod t : ℕ} {val : List Bool}
    (hlen : val.length = n + (2 + t * bpStepGateCount w b))
    {cur : ℕ} (hcur : ∀ r < b, val.getD (bpStateWire n w b startMod t r) false = cur.testBit r)
    {r : ℕ} (hr : r < b) :
    (evalCode Boolean.interpretation false val (bpNegGates n w b startMod t)).getD
        (n + (2 + t * bpStepGateCount w b) + r) false = !(cur.testBit r) := by
  rw [evalCode_layer _ _ _ _ (fun g hg i hi => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
      rw [List.mem_singleton] at hi; subst hi
      rw [hlen]; exact bpStateWire_lt (List.mem_range.1 hj)),
    ← hlen, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    bpNegGates, List.map_map,
    List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hr),
    List.getElem_map, List.getElem_range]
  change (!(val.getD (bpStateWire n w b startMod t r) false)) = _
  rw [hcur r hr]

private theorem getD_evalCode_bpMintermGates {n w b startMod t base : ℕ} {val : List Bool}
    (hlen : val.length = n + (base + b))
    (hbase : 2 + t * bpStepGateCount w b ≤ base)
    (hcTrue : val.getD (n + 1) false = true) (hwb : w ≤ 2 ^ b)
    {cur : ℕ} (hcur_lt : cur < w)
    (hcur : ∀ r < b, val.getD (bpStateWire n w b startMod t r) false = cur.testBit r)
    (hneg : ∀ r < b, val.getD (n + base + r) false = !(cur.testBit r))
    {s : ℕ} (hs : s < w) :
    (evalCode Boolean.interpretation false val (bpMintermGates n w b startMod t base)).getD
        (bpEqWire n b base s) false = decide (cur = s) := by
  by_cases hb0 : b = 0
  · subst hb0
    have hw1 : w ≤ 1 := by simpa only [pow_zero] using hwb
    simp only [bpEqWire, beq_self_eq_true, ↓reduceIte, show cur = s by omega, decide_true]
    rw [getD_evalCode_of_lt _ _ _ _ (by omega), hcTrue]
  · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
    rw [bpEqWire, ite_eq_right (by simpa only [beq_iff_eq] using hb0), bpMintermGates,
      getD_evalCode_flatMap_range (c := b) hs
        (fun _ _ => by simp only [bpMintermOne, List.length_map, List.length_range])
        (by rw [hlen, Nat.succ_mul]; omega)]
    set val₁ := evalCode Boolean.interpretation false val
      ((List.range s).flatMap (bpMintermOne n w b startMod t base))
    have hpref : val <+: val₁ := prefix_evalCode ..
    have hlen₁ : val₁.length = n + (base + b + s * b) := by
      dsimp only [val₁]
      rw [length_evalCode, hlen, List.length_flatMap_of_forall_length_eq (k := b)
        (fun _ _ => by simp only [bpMintermOne, List.length_map, List.length_range]),
        List.length_range]
      omega
    have hscan := getD_evalCode_binScan false (val := val₁) (m := b) (initWire := n + 1)
      (rhsWire := fun r => if s.testBit r then bpStateWire n w b startMod t r else n + base + r)
      (rhsVal := fun r => cur.testBit r == s.testBit r) hb1 (by omega)
      (fun r hr => by
        split_ifs
        · have := bpStateWire_lt (n := n) (w := w) (b := b) (startMod := startMod) (t := t) hr
          omega
        · omega)
      (fun r hr => by
        split_ifs with hsb
        · rw [getD_of_prefix hpref (by
            have := bpStateWire_lt (n := n) (w := w) (b := b) (startMod := startMod) (t := t) hr
            omega), hcur r hr, hsb]
          cases cur.testBit r <;> rfl
        · rw [getD_of_prefix hpref (by omega), hneg r hr, Bool.eq_false_iff.2 hsb]
          cases cur.testBit r <;> rfl)
    have heq_gates : bpMintermOne n w b startMod t base s =
        (List.range b).map (fun j =>
          (Boolean.Op.and, [if j == 0 then n + 1 else val₁.length + j - 1,
            if s.testBit j then bpStateWire n w b startMod t j else n + base + j])) := by
      refine List.map_congr_left fun j _ => ?_
      simp only [hlen₁, Nat.add_assoc]
    simp only [Bool.false_eq_true, ↓reduceIte] at hscan
    rw [heq_gates, show n + base + b + s * b + b - 1 = val₁.length + b - 1 by omega, hscan,
      getD_of_prefix hpref (by omega), hcTrue, foldl_and_eq_and_all, Bool.true_and,
      Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro hall
      refine Nat.eq_of_testBit_eq fun r => ?_
      by_cases hr : r < b
      · exact beq_iff_eq.1 (hall r (List.mem_range.2 hr))
      · have hpow : 2 ^ b ≤ 2 ^ r := Nat.pow_le_pow_right two_pos (by omega)
        rw [Nat.testBit_eq_false_of_lt (hcur_lt.trans_le (hwb.trans hpow)),
          Nat.testBit_eq_false_of_lt (hs.trans_le (hwb.trans hpow))]
    · rintro rfl r _; exact beq_self_eq_true _

private theorem getD_evalCode_bpNegMinterm {n w b startMod t : ℕ} {val : List Bool}
    (hlen : val.length = n + (2 + t * bpStepGateCount w b))
    (hcTrue : val.getD (n + 1) false = true)
    (hwb : w ≤ 2 ^ b) {cur : ℕ} (hcur_lt : cur < w)
    (hcur : ∀ r < b, val.getD (bpStateWire n w b startMod t r) false = cur.testBit r) :
    let base := 2 + t * bpStepGateCount w b
    let u := evalCode Boolean.interpretation false
      (evalCode Boolean.interpretation false val (bpNegGates n w b startMod t))
      (bpMintermGates n w b startMod t base)
    u.length = n + (base + b + w * b) ∧
      val <+: u ∧
      ∀ s < w, u.getD (bpEqWire n b base s) false = decide (cur = s) := by
  intro base
  set v1 := evalCode Boolean.interpretation false val (bpNegGates n w b startMod t)
  have hpre1 : val <+: v1 := prefix_evalCode ..
  have hv1_len : v1.length = n + (base + b) := by
    dsimp only [v1, base]; rw [length_evalCode, hlen, length_bpNegGates]; omega
  refine ⟨by rw [length_evalCode, hv1_len, length_bpMintermGates]; omega,
    hpre1.trans (prefix_evalCode ..), fun s hs =>
    getD_evalCode_bpMintermGates hv1_len le_rfl
      ((getD_of_prefix hpre1 (by omega) false).trans hcTrue) hwb hcur_lt
      (fun j hj => (getD_of_prefix hpre1 (by rw [hlen]; exact bpStateWire_lt hj) false).trans
        (hcur j hj))
      (fun j hj => getD_evalCode_bpNegGates hlen hcur hj) hs⟩

private theorem getD_evalCode_orScan {n w : ℕ} {val : List Bool}
    {wireOf : ℕ → ℕ} {pred : ℕ → Bool} {scanBase : ℕ}
    (hw : 1 ≤ w) (hscan : 1 ≤ scanBase) (hlen : val.length = n + scanBase)
    (hcFalse : val.getD n false = false) (hwires_lt : ∀ s < w, wireOf s < val.length)
    {cur : ℕ} (hcur_lt : cur < w)
    (hwires_eq : ∀ s < w, val.getD (wireOf s) false = decide (cur = s)) :
    (evalCode Boolean.interpretation false val
      ((List.range w).map fun s =>
        (Boolean.Op.or, [if s == 0 then n else n + scanBase + s - 1,
          if pred s then wireOf s else n]))).getD (n + scanBase + w - 1) false = pred cur := by
  have hscan' := getD_evalCode_binScan true (val := val) (m := w) (initWire := n)
    (rhsWire := fun s => if pred s then wireOf s else n)
    (rhsVal := fun s => decide (cur = s) && pred s) hw (by omega)
    (fun s hs => by
      split_ifs
      · exact hwires_lt s hs
      · omega)
    (fun s hs => by
      split_ifs with hp
      · rw [hwires_eq s hs, hp, Bool.and_true]
      · rw [hcFalse, Bool.eq_false_iff.2 hp, Bool.and_false])
  simp only [↓reduceIte] at hscan'
  rw [← hlen, hscan', hcFalse, List.foldl_or_eq, Bool.false_or, Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨s, _, hsp⟩
    obtain ⟨heq, hp⟩ := Bool.and_eq_true_iff.1 hsp
    rwa [of_decide_eq_true heq]
  · intro hp
    exact ⟨cur, List.mem_range.2 hcur_lt, by simp only [decide_true, hp, Bool.and_self]⟩

private theorem getD_evalCode_bpTabGates {n w b base tabBase : ℕ} {val : List Bool}
    (hw : 1 ≤ w) (hbase : 2 ≤ base) (htab : base + b + w * b ≤ tabBase)
    (hlen : val.length = n + tabBase) (hcFalse : val.getD n false = false)
    {cur : ℕ} (hcur_lt : cur < w)
    (heq : ∀ s < w, val.getD (bpEqWire n b base s) false = decide (cur = s))
    (tbl : List ℕ) {r : ℕ} (hr : r < b) :
    (evalCode Boolean.interpretation false val (bpTabGates n w b base tbl tabBase)).getD
        (n + tabBase + r * w + w - 1) false = (tbl.getD cur 0 % w).testBit r := by
  rw [bpTabGates, getD_evalCode_flatMap_range (c := w) hr
    (fun _ _ => by simp only [bpTabRow, List.length_map, List.length_range])
    (by rw [hlen, Nat.succ_mul]; omega)]
  set val₁ := evalCode Boolean.interpretation false val
    ((List.range r).flatMap (bpTabRow n w b base tbl tabBase))
  have hpre : val <+: val₁ := prefix_evalCode ..
  have hlen₁ : val₁.length = n + (tabBase + r * w) := by
    dsimp only [val₁]
    rw [length_evalCode, hlen, List.length_flatMap_of_forall_length_eq (k := w)
      (fun _ _ => by simp only [bpTabRow, List.length_map, List.length_range]), List.length_range]
    omega
  rw [show n + tabBase + r * w + w - 1 = n + (tabBase + r * w) + w - 1 by omega]
  exact getD_evalCode_orScan (wireOf := bpEqWire n b base)
    (pred := fun s => (tbl.getD s 0 % w).testBit r) hw (by omega) hlen₁
    ((getD_of_prefix hpre (by omega) false).trans hcFalse)
    (fun s hs => by rw [hlen₁]; have := bpEqWire_lt (n := n) (w := w) (b := b) hbase hs; omega)
    hcur_lt
    (fun s hs => (getD_of_prefix hpre (by
      rw [hlen]; have := bpEqWire_lt (n := n) (w := w) (b := b) hbase hs; omega) false).trans
      (heq s hs))

private theorem getD_evalCode_iteGates {val : List Bool} {wSel wNotSel wT wF : ℕ}
    (hNot : wNotSel < val.length) (hF : wF < val.length)
    (hNotEq : val.getD wNotSel false = !(val.getD wSel false)) :
    (evalCode Boolean.interpretation false val
      [(Boolean.Op.and, [wSel, wT]), (Boolean.Op.and, [wNotSel, wF]),
        (Boolean.Op.or, [val.length, val.length + 1])]).getD (val.length + 2) false =
      if val.getD wSel false then val.getD wT false else val.getD wF false := by
  rw [show [(Boolean.Op.and, [wSel, wT]), (Boolean.Op.and, [wNotSel, wF]),
      (Boolean.Op.or, [val.length, val.length + 1])] =
      [(Boolean.Op.and, [wSel, wT])] ++ [(Boolean.Op.and, [wNotSel, wF])] ++
      [(Boolean.Op.or, [val.length, val.length + 1])] from rfl,
    evalCode_append, evalCode_append]
  set vA := evalCode Boolean.interpretation false val [(Boolean.Op.and, [wSel, wT])]
  have hvA_len : vA.length = val.length + 1 := by rw [length_evalCode, List.length_singleton]
  have hvA : vA.getD val.length false = (val.getD wSel false && val.getD wT false) :=
    evalCode_singleton_getD val _
  set vB := evalCode Boolean.interpretation false vA [(Boolean.Op.and, [wNotSel, wF])]
  have hvB_len : vB.length = val.length + 2 := by
    rw [length_evalCode, hvA_len, List.length_singleton]
  have hvB : vB.getD (val.length + 1) false = (!(val.getD wSel false) && val.getD wF false) := by
    rw [← hvA_len, evalCode_singleton_getD]
    change (vA.getD wNotSel false && vA.getD wF false) = _
    rw [getD_evalCode_of_lt _ _ _ _ hNot, getD_evalCode_of_lt _ _ _ _ hF, hNotEq]
  rw [← hvB_len, evalCode_singleton_getD]
  change (vB.getD val.length false || vB.getD (val.length + 1) false) = _
  rw [getD_evalCode_of_lt _ _ _ _ (by omega), hvA, hvB]
  cases val.getD wSel false <;> simp

private theorem getD_evalCode_bpMuxGates {n w b base : ℕ} {val : List Bool} {x : BitString n}
    (hw : 1 ≤ w) (st : WidthBPStep)
    (hlen : val.length = n + (base + b + w * b + b * w + b * w))
    (hinputs : ∀ i : Fin n, val.getD i.val false = x i) (hcFalse : val.getD n false = false)
    {sF sT : ℕ}
    (hF : ∀ r < b, val.getD (n + (base + b + w * b) + r * w + w - 1) false = sF.testBit r)
    (hT : ∀ r < b, val.getD (n + (base + b + w * b + b * w) + r * w + w - 1) false = sT.testBit r)
    {r : ℕ} (hr : r < b) :
    (evalCode Boolean.interpretation false val (bpMuxGates n w b base st)).getD
        (n + (base + b + 3 * w * b + 3 * r + 3)) false =
      (if WidthBPInstance.evalVar x st.var then sT else sF).testBit r := by
  let falseBase := base + b + w * b
  let trueBase := falseBase + b * w
  let muxBase := trueBase + b * w
  let varWire := if st.var < n then st.var else n
  have hfb : falseBase = base + b + w * b := rfl
  have htb : trueBase = falseBase + b * w := rfl
  have hmb : muxBase = trueBase + b * w := rfl
  have h3 : 3 * w * b = 3 * (b * w) := by ring
  have hbw : b * w = w * b := Nat.mul_comm b w
  have hvar_lt : varWire < val.length := by
    dsimp only [varWire]
    split_ifs <;> omega
  have hvar_val : val.getD varWire false = WidthBPInstance.evalVar x st.var := by
    dsimp only [varWire, WidthBPInstance.evalVar]
    split_ifs with hlt
    · exact hinputs ⟨st.var, hlt⟩
    · exact hcFalse
  rw [bpMuxGates, ← List.singleton_append, evalCode_append]
  set val₀ := evalCode Boolean.interpretation false val [(Boolean.Op.not, [varWire])]
  have hpre0 : val <+: val₀ := prefix_evalCode ..
  have hlen₀ : val₀.length = n + (muxBase + 1) := by
    rw [length_evalCode, hlen, List.length_singleton]
    omega
  have hnot_val : val₀.getD (n + muxBase) false = !(WidthBPInstance.evalVar x st.var) := by
    rw [show n + muxBase = val.length by omega, evalCode_singleton_getD]
    change (!(val.getD varWire false)) = _
    rw [hvar_val]
  rw [getD_evalCode_flatMap_range (c := 3) hr (fun _ _ => rfl) (by omega)]
  set val₁ := evalCode Boolean.interpretation false val₀
    ((List.range r).flatMap (bpMuxBit n w b base st))
  have hpre1 : val₀ <+: val₁ := prefix_evalCode ..
  have hlen₁ : val₁.length = n + (muxBase + 1 + 3 * r) := by
    rw [length_evalCode, hlen₀,
      List.length_flatMap_of_forall_length_eq (k := 3) (fun _ _ => rfl), List.length_range]
    omega
  have hrw : r * w + w ≤ b * w := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right w hr
  have hite := getD_evalCode_iteGates (val := val₁) (wSel := varWire) (wNotSel := n + muxBase)
    (wT := n + trueBase + r * w + w - 1) (wF := n + falseBase + r * w + w - 1)
    (by omega) (by omega)
    (by rw [getD_of_prefix hpre1 (by omega), getD_of_prefix (hpre0.trans hpre1) hvar_lt,
          hnot_val, hvar_val])
  have hbit_eq : bpMuxBit n w b base st r =
      [(Boolean.Op.and, [varWire, n + trueBase + r * w + w - 1]),
       (Boolean.Op.and, [n + muxBase, n + falseBase + r * w + w - 1]),
       (Boolean.Op.or, [val₁.length, val₁.length + 1])] := by
    simp only [bpMuxBit, hlen₁, varWire, muxBase, trueBase, falseBase]
  rw [show n + (base + b + 3 * w * b + 3 * r + 3) = val₁.length + 2 by omega,
    hbit_eq, hite, getD_of_prefix (hpre0.trans hpre1) hvar_lt, hvar_val,
    getD_of_prefix (hpre0.trans hpre1) (by omega),
    getD_of_prefix (hpre0.trans hpre1) (by omega), hT r hr, hF r hr]
  cases WidthBPInstance.evalVar x st.var <;> rfl

private theorem getD_evalCode_bpStepGates {n w b startMod t cur : ℕ} {val : List Bool}
    {x : BitString n} (hw : 1 ≤ w) (hwb : w ≤ 2 ^ b)
    (hlen : val.length = n + (2 + t * bpStepGateCount w b))
    (hinputs : ∀ i : Fin n, val.getD i.val false = x i)
    (hcFalse : val.getD n false = false) (hcTrue : val.getD (n + 1) false = true)
    (hcur_lt : cur < w)
    (hcur : ∀ r < b, val.getD (bpStateWire n w b startMod t r) false = cur.testBit r)
    (st : WidthBPStep) {r : ℕ} (hr : r < b) :
    (evalCode Boolean.interpretation false val (bpStepGates n w b startMod st t)).getD
        (bpStateWire n w b startMod (t + 1) r) false =
      (st.nextState w (WidthBPInstance.evalVar x st.var) cur).testBit r := by
  let base := 2 + t * bpStepGateCount w b
  let falseBase := base + b + w * b
  let trueBase := falseBase + b * w
  unfold bpStepGates
  rw [evalCode_append, evalCode_append, evalCode_append, evalCode_append]
  obtain ⟨hv2_len, hpre2, hv2_eq⟩ := getD_evalCode_bpNegMinterm hlen hcTrue hwb hcur_lt hcur
  set v2 := evalCode Boolean.interpretation false
    (evalCode Boolean.interpretation false val (bpNegGates n w b startMod t))
    (bpMintermGates n w b startMod t base)
  set v3 := evalCode Boolean.interpretation false v2 (bpTabGates n w b base st.mapFalse falseBase)
  have hpre3 : v2 <+: v3 := prefix_evalCode ..
  have hv3_len : v3.length = n + trueBase := by
    rw [length_evalCode, hv2_len, length_bpTabGates]
    omega
  set v4 := evalCode Boolean.interpretation false v3 (bpTabGates n w b base st.mapTrue trueBase)
  have hpre4 : v3 <+: v4 := prefix_evalCode ..
  have hv4_len : v4.length = n + (base + b + w * b + b * w + b * w) := by
    rw [length_evalCode, hv3_len, length_bpTabGates]
    omega
  have hval3 : val <+: v3 := hpre2.trans hpre3
  have hval4 : val <+: v4 := hval3.trans hpre4
  have hmux := getD_evalCode_bpMuxGates (x := x) hw st hv4_len
    (fun i => (getD_of_prefix hval4 (by omega) false).trans (hinputs i))
    ((getD_of_prefix hval4 (by omega) false).trans hcFalse)
    (fun j hj => by
      have hmul : (j + 1) * w ≤ b * w := Nat.mul_le_mul_right w hj
      rw [Nat.succ_mul] at hmul
      rw [getD_of_prefix hpre4 (by omega)]
      exact getD_evalCode_bpTabGates hw (by omega) le_rfl hv2_len
        ((getD_of_prefix hpre2 (by omega) false).trans hcFalse) hcur_lt hv2_eq _ hj)
    (fun j hj => getD_evalCode_bpTabGates hw (by omega) (Nat.le_add_right _ _) hv3_len
      ((getD_of_prefix hval3 (by omega) false).trans hcFalse) hcur_lt
      (fun s hs => (getD_of_prefix hpre3
        (by rw [hv2_len]; exact bpEqWire_lt (by omega : 2 ≤ base) hs) false).trans (hv2_eq s hs))
      _ hj) hr
  exact hmux.trans (congrArg (fun u : ℕ => u.testBit r)
    (by cases WidthBPInstance.evalVar x st.var <;> rfl))

private theorem getD_evalCode_bpFinalGates {n w b startMod L cur : ℕ} {val : List Bool}
    (hw : 1 ≤ w) (hwb : w ≤ 2 ^ b)
    (hlen : val.length = n + (2 + L * bpStepGateCount w b))
    (hcFalse : val.getD n false = false) (hcTrue : val.getD (n + 1) false = true)
    (hcur_lt : cur < w)
    (hcur : ∀ r < b, val.getD (bpStateWire n w b startMod L r) false = cur.testBit r)
    (acc : List ℕ) :
    (evalCode Boolean.interpretation false val (bpFinalGates n w b startMod L acc)).getD
        (n + (2 + L * bpStepGateCount w b) + b + w * b + w - 1) false =
      acc.any (· == cur) := by
  let fBase := 2 + L * bpStepGateCount w b
  unfold bpFinalGates
  rw [evalCode_append, evalCode_append]
  obtain ⟨hu2_len, hpre_u2, hu2_eq⟩ := getD_evalCode_bpNegMinterm hlen hcTrue hwb hcur_lt hcur
  rw [show n + fBase + b + w * b + w - 1 = n + (fBase + b + w * b) + w - 1 by omega]
  exact getD_evalCode_orScan (wireOf := bpEqWire n b fBase) (pred := fun s => acc.any (· == s))
    hw (by omega) hu2_len ((getD_of_prefix hpre_u2 (by omega) false).trans hcFalse)
    (fun s hs => hu2_len.symm ▸ bpEqWire_lt (by omega : 2 ≤ fBase) hs) hcur_lt hu2_eq

/-- Semantic correctness of `compileWidthBP`: the compiled De Morgan circuit evaluates to `P.eval`
on every input `x : BitString P.numInputs`. -/
theorem eval_compileWidthBP (P : WidthBPInstance) (x : BitString P.numInputs) :
    (compileWidthBP P).eval Boolean.interpretation x 0 = P.eval x := by
  rw [Circuit.eval_eq_getD _ _ false]
  have hout := congrArg (fun p => p.2.getD 0 0) (code_compileWidthBP P)
  simp only [Circuit.code, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero] at hout
  rw [code_compileWidthBP, hout]
  by_cases hw : P.width = 0
  · simp only [compileWidthBPCode, WidthBPInstance.eval, hw, ↓reduceIte, List.getD_cons_zero]
    simpa only [List.length_ofFn, Boolean.interpretation] using
      evalCode_singleton_getD (List.ofFn x) (Boolean.Op.const false, [])
  · have hw1 : 1 ≤ P.width := Nat.pos_of_ne_zero hw
    let b := Nat.clog 2 P.width
    have hwb : P.width ≤ 2 ^ b := Nat.le_pow_clog one_lt_two P.width
    simp only [compileWidthBPCode, WidthBPInstance.eval, hw, ↓reduceIte, List.getD_cons_zero]
    rw [evalCode_append, evalCode_append, evalCode_const_pair]
    set v₀ := List.ofFn x ++ [false, true]
    have hv₀_len : v₀.length = P.numInputs + 2 := by simp [v₀]
    have hpre_in {u} (hu : v₀ <+: u) (i : Fin P.numInputs) : u.getD i.val false = x i := by
      rw [getD_of_prefix hu (by omega)]
      simp [v₀, List.getElem?_append_left, i.isLt]
    have hpre_F {u} (hu : v₀ <+: u) : u.getD P.numInputs false = false := by
      rw [getD_of_prefix hu (by omega)]
      simp [v₀]
    have hpre_T {u} (hu : v₀ <+: u) : u.getD (P.numInputs + 1) false = true := by
      rw [getD_of_prefix hu (by omega)]
      simp [v₀]
    let stepGates (k : ℕ) := ((P.steps.take k).zipIdx).flatMap fun p =>
      bpStepGates P.numInputs P.width b (P.startState % P.width) p.1 p.2
    have hsteps : ∀ k ≤ P.steps.length,
        let vk := evalCode Boolean.interpretation false v₀ (stepGates k)
        vk.length = P.numInputs + (2 + k * bpStepGateCount P.width b) ∧
        ∀ r < b,
          vk.getD (bpStateWire P.numInputs P.width b (P.startState % P.width) k r) false =
            (WidthBPInstance.evalSteps P.width (P.steps.take k) x
              (P.startState % P.width)).testBit r :=
      fun k hk => by
      induction k with
      | zero =>
        simp only [stepGates, List.take_zero, List.zipIdx_nil, List.flatMap_nil]
        rw [evalCode_nil]
        simp only [Nat.zero_mul, Nat.add_zero, WidthBPInstance.evalSteps, List.foldl_nil,
          hv₀_len, true_and, bpStateWire]
        intro r _
        split_ifs with hbit
        · rw [hpre_T (List.prefix_refl v₀), hbit]
        · rw [hpre_F (List.prefix_refl v₀), Bool.eq_false_iff.2 hbit]
      | succ k ih =>
        obtain ⟨hlen_k, hcur_k⟩ := ih (by omega)
        let st := P.steps[k]'(by omega)
        have htake : P.steps.take (k + 1) = P.steps.take k ++ [st] :=
          List.take_succ_eq_append_getElem (by omega)
        set vk := evalCode Boolean.interpretation false v₀ (stepGates k)
        have hstep_eq : evalCode Boolean.interpretation false v₀ (stepGates (k + 1)) =
            evalCode Boolean.interpretation false vk
              (bpStepGates P.numInputs P.width b (P.startState % P.width) st k) := by
          simp only [stepGates, htake, List.zipIdx_append, List.length_take,
            Nat.min_eq_left (by omega : k ≤ P.steps.length), List.zipIdx_cons, List.zipIdx_nil,
            Nat.zero_add, List.flatMap_append, List.flatMap_singleton, vk]
          exact evalCode_append ..
        dsimp only
        rw [hstep_eq]
        refine ⟨by rw [length_evalCode, hlen_k, length_bpStepGates]; ring, fun r hr => ?_⟩
        rw [htake, WidthBPInstance.evalSteps, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hpre_vk : v₀ <+: vk := prefix_evalCode ..
        exact getD_evalCode_bpStepGates hw1 hwb hlen_k (hpre_in hpre_vk) (hpre_F hpre_vk)
          (hpre_T hpre_vk) (WidthBPStep.foldl_nextState_lt _ _ (Nat.mod_lt _ hw1)) hcur_k st hr
    obtain ⟨hlen_L, hcur_L⟩ := hsteps P.steps.length le_rfl
    simp only [stepGates, List.take_length] at hlen_L hcur_L
    have hpre_L : v₀ <+: evalCode Boolean.interpretation false v₀
        (P.steps.zipIdx.flatMap fun p =>
          bpStepGates P.numInputs P.width b (P.startState % P.width) p.1 p.2) := prefix_evalCode ..
    exact getD_evalCode_bpFinalGates hw1 hwb hlen_L (hpre_F hpre_L) (hpre_T hpre_L)
      (WidthBPStep.foldl_nextState_lt _ _ (Nat.mod_lt _ hw1)) hcur_L P.acceptStates

/-- Exact `#SAT` preservation of `compileWidthBP`. -/
theorem satCount_compileWidthBP (P : WidthBPInstance) :
    (compileWidthBP P).satCount Boolean.interpretation = P.satCount := by
  simp only [Circuit.satCount, WidthBPInstance.satCount]
  congr 1; ext x
  simp only [mem_filter, mem_univ, true_and, eval_compileWidthBP]

/-! #### Polynomial-time computability of `compileWidthBP` and `#WidthBP-SAT` -/

private theorem computableInPolyTime_bpStateWire :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ =>
        bpStateWire q.1.1.numInputs q.1.1.width (Nat.clog 2 q.1.1.width)
          (q.1.1.startState % q.1.1.width) q.1.2 q.2)
      (encProd (encProd encWidthBPInstance encUnary) encUnary) encNat := by
  let encQ := encProd (encProd encWidthBPInstance encUnary) encUnary
  have hbit : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ => (q.1.1.startState % q.1.1.width).testBit q.2)
      encQ encBool :=
    ComputableInPolyTime.binary_testBit (by polytime) (by polytime)
  have hbr0 : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ =>
        if (q.1.1.startState % q.1.1.width).testBit q.2 then q.1.1.numInputs + 1
        else q.1.1.numInputs) encQ encUnary := by
    polytime
  have hbrS : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ =>
        q.1.1.numInputs + (2 + (q.1.2 - 1) * bpStepGateCount q.1.1.width
          (Nat.clog 2 q.1.1.width) + Nat.clog 2 q.1.1.width +
          3 * q.1.1.width * Nat.clog 2 q.1.1.width + 3 * q.2 + 3)) encQ encUnary := by
    polytime [bpStepGateCount]
  have hite : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ =>
        if q.1.2 == 0 then
          if (q.1.1.startState % q.1.1.width).testBit q.2 then q.1.1.numInputs + 1
          else q.1.1.numInputs
        else q.1.1.numInputs + (2 + (q.1.2 - 1) * bpStepGateCount q.1.1.width
          (Nat.clog 2 q.1.1.width) + Nat.clog 2 q.1.1.width +
          3 * q.1.1.width * Nat.clog 2 q.1.1.width + 3 * q.2 + 3)) encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((show ComputableInPolyTime (fun q : (WidthBPInstance × ℕ) × ℕ => q.1.2 == 0)
        encQ encBool by polytime).ite hbr0 hbrS)
  convert hite using 1
  funext ⟨⟨P, t⟩, r⟩; cases t <;> rfl

private theorem computableInPolyTime_bpNegGates :
    ComputableInPolyTime
      (fun q : WidthBPInstance × ℕ =>
        bpNegGates q.1.numInputs q.1.width (Nat.clog 2 q.1.width)
          (q.1.startState % q.1.width) q.2)
      (encProd encWidthBPInstance encUnary) (encList Boolean.encGate) := by
  have hsw := computableInPolyTime_bpStateWire
  polytime [bpNegGates]

private theorem computableInPolyTime_bpMintermGates :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ =>
        bpMintermGates q.1.1.numInputs q.1.1.width (Nat.clog 2 q.1.1.width)
          (q.1.1.startState % q.1.1.width) q.1.2 q.2)
      (encProd (encProd encWidthBPInstance encUnary) encUnary) (encList Boolean.encGate) := by
  have hsw := computableInPolyTime_bpStateWire
  polytime [bpMintermGates, bpMintermOne]

private theorem computableInPolyTime_bpEqWire :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × ℕ =>
        bpEqWire q.1.1.numInputs (Nat.clog 2 q.1.1.width) q.1.2 q.2)
      (encProd (encProd encWidthBPInstance encUnary) encUnary) encNat := by
  refine ComputableInPolyTime.unary_to_binary.comp ?_
  polytime

private theorem computableInPolyTime_bpTabGates :
    ComputableInPolyTime
      (fun q : ((WidthBPInstance × ℕ) × List ℕ) × ℕ =>
        bpTabGates q.1.1.1.numInputs q.1.1.1.width (Nat.clog 2 q.1.1.1.width)
          q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd encWidthBPInstance encUnary) (encList encNat)) encUnary)
      (encList Boolean.encGate) := by
  let encQ := encProd (encProd (encProd encWidthBPInstance encUnary) (encList encNat)) encUnary
  unfold bpTabGates
  refine ComputableInPolyTime.flatMapWithInput (by polytime) ?_
  unfold bpTabRow
  refine ComputableInPolyTime.mapWithInput (by polytime) ?_
  have hbit : ComputableInPolyTime
      (fun x : ((((WidthBPInstance × ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        (x.1.1.1.2.getD x.2 0 % x.1.1.1.1.1.width).testBit x.1.2)
      (encProd (encProd encQ encUnary) encUnary) encBool :=
    ComputableInPolyTime.binary_testBit (by polytime) (by polytime)
  have heq := computableInPolyTime_bpEqWire
  polytime

private theorem computableInPolyTime_bpMuxGates :
    ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × WidthBPStep =>
        bpMuxGates q.1.1.numInputs q.1.1.width (Nat.clog 2 q.1.1.width) q.1.2 q.2)
      (encProd (encProd encWidthBPInstance encUnary) encWidthBPStep) (encList Boolean.encGate) := by
  let encQ := encProd (encProd encWidthBPInstance encUnary) encWidthBPStep
  have hltQ : ComputableInPolyTime
      (fun q : (WidthBPInstance × ℕ) × WidthBPStep => decide (q.2.var < q.1.1.numInputs))
      encQ encBool :=
    ComputableInPolyTime.binary_lt' (by polytime) (by polytime)
  have hltR : ComputableInPolyTime
      (fun x : ((WidthBPInstance × ℕ) × WidthBPStep) × ℕ =>
        decide (x.1.2.var < x.1.1.1.numInputs))
      (encProd encQ encUnary) encBool :=
    ComputableInPolyTime.binary_lt' (by polytime) (by polytime)
  polytime [bpMuxGates, bpMuxBit]

private theorem computableInPolyTime_compileWidthBP :
    ComputableInPolyTime (fun P : WidthBPInstance => (⟨P.numInputs, compileWidthBP P⟩ :
      Σ n, Circuit Boolean.signature n 1)) encWidthBPInstance (Boolean.encCircuit 1) := by
  have hneg := computableInPolyTime_bpNegGates
  have hmin := computableInPolyTime_bpMintermGates
  have htab := computableInPolyTime_bpTabGates
  have hmux := computableInPolyTime_bpMuxGates
  have heq := computableInPolyTime_bpEqWire
  have hstep : ComputableInPolyTime
      (fun q : WidthBPInstance × (WidthBPStep × ℕ) =>
        bpStepGates q.1.numInputs q.1.width (Nat.clog 2 q.1.width)
          (q.1.startState % q.1.width) q.2.1 q.2.2)
      (encProd encWidthBPInstance (encProd encWidthBPStep encUnary))
      (encList Boolean.encGate) := by
    polytime [bpStepGates, bpStepGateCount]
  have hfin : ComputableInPolyTime
      (fun P : WidthBPInstance =>
        bpFinalGates P.numInputs P.width (Nat.clog 2 P.width) (P.startState % P.width)
          P.steps.length P.acceptStates)
      encWidthBPInstance (encList Boolean.encGate) := by
    polytime [bpFinalGates, bpStepGateCount]
  have hcode : ComputableInPolyTime (fun P : WidthBPInstance => (P.numInputs, compileWidthBPCode P))
      encWidthBPInstance (encProd encUnary Boolean.encCode) := by
    polytime [compileWidthBPCode, bpStepGateCount]
  exact hcode.of_enc_eq fun P => by rw [Boolean.encCircuit_apply, code_compileWidthBP]

/-- **Native `MultiTapeTM` polynomial-space exact `#SAT` for width-`w` branching programs**:
compiling `P : WidthBPInstance` to an `O(w * ⌈log₂(w + 2)⌉ * (L + 1) + 1)`-gate De Morgan circuit
and invoking `ContractionCounting.exists_booleanCircuitSatCounter` [OpenAI2026ETH] computes
`WidthBPInstance.satCount` in polynomial space and time
`O(2 ^ (A * S / √⌊log₂ (S + 2)⌋) * poly(|enc P|))`, where
`S = P.width * ⌈log₂ (P.width + 2)⌉ * (P.steps.length + 1) + 1`. -/
theorem exists_widthBP_sharpSatCounter :
    ∃ A e b : ℕ,
      ComputableInOWithOutput WidthBPInstance.satCount encWidthBPInstance encNat
        (fun P =>
          let S := P.width * Nat.clog 2 (P.width + 2) * (P.steps.length + 1) + 1
          2 ^ (A * S / Nat.sqrt (Nat.log 2 (S + 2))) *
            ((encWidthBPInstance P).length + 1) ^ e)
        (fun P => ((encWidthBPInstance P).length + 1) ^ b) := by
  obtain ⟨count, A₀, e₀, b₀, hspec, hcountO⟩ :=
    ContractionCounting.exists_booleanCircuitSatCounter
  obtain ⟨d₁, _, hcomp_deg⟩ := computableInPolyTime_compileWidthBP.exists_degree
  obtain ⟨p, q, hcomp_len⟩ := computableInPolyTime_compileWidthBP.polyBounded_length.exists_le
  have htot := hcountO.comp hcomp_deg.inO
  have hfun : (count ∘ fun P : WidthBPInstance => ⟨P.numInputs, compileWidthBP P⟩) =
      WidthBPInstance.satCount :=
    funext fun P => (hspec _).trans (satCount_compileWidthBP P)
  rw [hfun] at htot
  set A : ℕ := 2 * A₀ * (8 * 6 + 14)
  set C : ℕ := 1 + (p + 1) ^ e₀ + (p + 1) ^ b₀
  have hpoly (P : WidthBPInstance) {E₀ E k : ℕ} (hE0 : 1 ≤ E) (hEE : E₀ ≤ E)
      (hC : 1 + (p + 1) ^ k ≤ C) :
      ((encWidthBPInstance P).length + 1) ^ d₁ +
        E₀ * ((Boolean.encCircuit 1 ⟨P.numInputs, compileWidthBP P⟩).length + 1) ^ k ≤
        C * (E * ((encWidthBPInstance P).length + 1) ^ max d₁ (q * k) + 1) := by
    set Y := (encWidthBPInstance P).length + 1
    have hY1 : 1 ≤ Y := Nat.le_add_left 1 _
    have h1 : Y ^ d₁ ≤ E * Y ^ max d₁ (q * k) :=
      (Nat.pow_le_pow_right hY1 (le_max_left _ _)).trans (Nat.le_mul_of_pos_left _ hE0)
    have h2 : E₀ * ((Boolean.encCircuit 1 ⟨P.numInputs, compileWidthBP P⟩).length + 1) ^ k ≤
        (p + 1) ^ k * (E * Y ^ max d₁ (q * k)) := by
      have hlen : ((Boolean.encCircuit 1 ⟨P.numInputs, compileWidthBP P⟩).length + 1) ^ k ≤
          (p + 1) ^ k * Y ^ max d₁ (q * k) :=
        (Nat.add_one_pow_le_of_le_mul_pow hY1 (hcomp_len P) k).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY1 (le_max_right _ _)))
      exact (Nat.mul_le_mul hEE hlen).trans_eq (by ring)
    calc Y ^ d₁ + E₀ * _
        ≤ (1 + (p + 1) ^ k) * (E * Y ^ max d₁ (q * k)) := by linarith
      _ ≤ C * (E * Y ^ max d₁ (q * k) + 1) := Nat.mul_le_mul hC (Nat.le_succ _)
  refine ⟨A, max d₁ (q * e₀), max d₁ (q * b₀), htot.mono C (fun P => ?_) (fun P => ?_)⟩
  · set S := P.width * Nat.clog 2 (P.width + 2) * (P.steps.length + 1) + 1
    have hS1 : 1 ≤ S := Nat.le_add_left 1 _
    have hsz : (compileWidthBP P).size ≤ 6 * S + 6 := by
      have := size_compileWidthBP_le P; dsimp only [S] at *; omega
    have hexp :
        A₀ * ((compileWidthBP P).size + 1) / Nat.sqrt (Nat.log 2 ((compileWidthBP P).size + 2)) ≤
          A * S / Nat.sqrt (Nat.log 2 (S + 2)) :=
      (Nat.mul_succ_div_sqrt_log_two_le (A := A₀) (C := 6) (x := S) hsz).trans
        (Nat.div_le_div_right (by dsimp only [A]; nlinarith))
    exact hpoly P Nat.one_le_two_pow (Nat.pow_le_pow_right two_pos hexp) (by dsimp only [C]; omega)
  · simpa only [one_mul] using hpoly P (E₀ := 1) (E := 1) le_rfl le_rfl (by dsimp only [C]; omega)

/-! #### `E^NP` all-width transfer corollary -/

private theorem eval_eq_const_of_width_le_one {P : WidthBPInstance} (hw : P.width ≤ 1) :
    ∃ b : Bool, ∀ x : BitString P.numInputs, P.eval x = b := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hw with h0 | h1
  · exact ⟨false, fun x => by simp only [WidthBPInstance.eval, h0, ↓reduceIte]⟩
  · refine ⟨P.acceptStates.any (· == 0), fun x => ?_⟩
    simp only [WidthBPInstance.eval, h1, Nat.one_ne_zero, ↓reduceIte]
    have hlt : WidthBPInstance.evalSteps 1 P.steps x (P.startState % 1) < 1 :=
      WidthBPStep.foldl_nextState_lt (w := 1) (fun st => WidthBPInstance.evalVar x st.var)
        P.steps (Nat.mod_lt _ Nat.zero_lt_one)
    rw [Nat.lt_one_iff.1 hlt]

/-- Original `E^NP`-transfer corollary of the registered
`Cslib.Complexity.exists_mem_ENP_frequently_lt_circuitComplexity` via `compileWidthBP`: there exist
`ε > 0` and `L ∈ ENP encBits` such that at infinitely many input lengths `N`, every
`P : WidthBPInstance` on `N` inputs computing `L.slice N` satisfies
`ε * N * √(log N) < P.width * ⌈log₂ P.width⌉ * (P.steps.length + 1)` (with no `2 ≤ P.width`
guard, since `P.width ≤ 1` programs are constant and fail on all sufficiently large `N`).

Scope and domination note: follows internally via `exists_mem_ENP_frequently_lt_circuitComplexity`
from `ContractionCounting.exists_circuitSatCounter_sizeBudget` /
`ContractionCounting.exists_modelCounter` ([Williams2010], [Williams2014], non-peer-reviewed
manuscript [OpenAI2026ETH]). Throughout the super-linear regime `w * log₂ w ≤ c * N` (`c < 1 / 2`),
the elementary finite-monoid bound `mul_le_length_monoidProgram_elementDistinctness` in
`MonoidNechiporuk` (on explicit `elementDistinctness ∈ P`) strictly dominates this bound, and
deterministic `BranchingProgram.Nechiporuk` dominates the `w * (L + 1)` node count across all
widths; only in the narrow high-width sub-linear window `w = Θ(N / log₂ N)` is `MonoidNechiporuk`
vacuous at `L = 0` while this bound still forces `L + 1 > Ω(√(log N))`. -/
theorem exists_mem_ENP_frequently_widthBP_length_gt :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ ENP encBits ∧
      ∃ᶠ N : ℕ in atTop,
        ∀ (P : WidthBPInstance) (hn : P.numInputs = N),
          (∀ x : BitString N, P.eval (hn.symm ▸ x) = L.slice N x) →
          ε * (N : ℝ) * Real.sqrt (Real.log N) <
            (P.width : ℝ) * (Nat.clog 2 P.width : ℝ) * ((P.steps.length : ℝ) + 1) := by
  obtain ⟨L, hL_mem, c, hc, hfreq⟩ := exists_mem_ENP_frequently_lt_circuitComplexity
  have hsim : (fullInterpretation (k := 2)).SimulatesWithCost Boolean.interpretation (fun _ => 1) :=
    fullInterpretation_simulatesWithCost Boolean.interpretation fun op => by cases op <;> simp
  let N₀ : ℕ := max (Nat.ceil (Real.exp 1) + 1) (Nat.ceil (1 / c) + 1)
  have hfreq' := hfreq.and_eventually (eventually_ge_atTop N₀)
  refine ⟨c / 6, by positivity, L, hL_mem, hfreq'.mono fun N ⟨hN, hN₀⟩ P hn hcomp => ?_⟩
  subst hn
  by_cases hw : 2 ≤ P.width
  · have hcomp_c :
        (compileWidthBP P).Computes Boolean.interpretation (single (L.slice P.numInputs)) := by
      rw [Circuit.computes_single_iff]
      intro x; rw [eval_compileWidthBP, hcomp x]
    obtain ⟨d, hd_eval, hd_size⟩ := (compileWidthBP P).exists_simulation_le hsim
    have hcomp_d : d.Computes (fullInterpretation (k := 2)) (single (L.slice P.numInputs)) :=
      fun x => (congrFun hd_eval x).trans (hcomp_c x)
    have hle_nat : complexity (fullInterpretation (k := 2)) (single (L.slice P.numInputs)) ≤
        6 * P.width * Nat.clog 2 P.width * (P.steps.length + 1) :=
      (complexity_le_of_computes d hcomp_d).trans <|
        (hd_size.trans_eq (Nat.one_mul _)).trans (size_compileWidthBP_le_six_mul hw)
    have hmul_eq : (6 * P.width * Nat.clog 2 P.width * (P.steps.length + 1) : ℝ) =
        6 * ((P.width : ℝ) * (Nat.clog 2 P.width : ℝ) * ((P.steps.length : ℝ) + 1)) := by ring
    cast_linarith [hle_nat, hmul_eq]
  · obtain ⟨b, hb⟩ := eval_eq_const_of_width_le_one (by omega : P.width ≤ 1)
    let c₀ : Circuit Boolean.signature P.numInputs 1 :=
      ⟨Program.empty.gate ⟨Boolean.Op.const b, Fin.elim0⟩, fun _ => Wire.gate 0⟩
    obtain ⟨d, hd_eval, hd_size⟩ := c₀.exists_simulation_le hsim
    have hc₀ : c₀.Computes Boolean.interpretation (single (L.slice P.numInputs)) :=
      Circuit.computes_single_iff.2 fun y =>
        (Program.eval_gate_last _ _ Boolean.interpretation y).trans ((hb y).symm.trans (hcomp y))
    have hcomp_d : d.Computes (fullInterpretation (k := 2)) (single (L.slice P.numInputs)) :=
      fun x => (congrFun hd_eval x).trans (hc₀ x)
    have hle1 : complexity (fullInterpretation (k := 2)) (single (L.slice P.numInputs)) ≤ 1 :=
      (complexity_le_of_computes d hcomp_d).trans (by simpa only [one_mul] using hd_size)
    have hlog1 : (1 : ℝ) ≤ Real.sqrt (Real.log (P.numInputs : ℝ)) := by
      have hexp : Real.exp 1 ≤ (P.numInputs : ℝ) :=
        (Nat.le_ceil (Real.exp 1)).trans (by
          exact_mod_cast (Nat.le_succ _).trans ((le_max_left _ _).trans hN₀))
      have hge : (1 : ℝ) ≤ Real.log (P.numInputs : ℝ) := by
        simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
      rw [Real.le_sqrt zero_le_one (by linarith)]
      linarith
    have hcN : (1 : ℝ) ≤ c * (P.numInputs : ℝ) := by
      have hceil : (1 / c : ℝ) ≤ (P.numInputs : ℝ) :=
        (Nat.le_ceil (1 / c)).trans (by
          exact_mod_cast (Nat.le_succ _).trans ((le_max_right _ _).trans hN₀))
      simpa only [mul_div_cancel₀ _ hc.ne'] using mul_le_mul_of_nonneg_left hceil hc.le
    have hbig : (1 : ℝ) ≤ c * (P.numInputs : ℝ) * Real.sqrt (Real.log (P.numInputs : ℝ)) :=
      (le_mul_of_one_le_right (by positivity) hlog1).trans' hcN
    exfalso
    cast_linarith [hle1, hN, hbig]

end Cslib.BranchingPrograms
