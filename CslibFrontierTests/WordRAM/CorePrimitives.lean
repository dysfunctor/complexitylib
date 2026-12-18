/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger, Renfei Zhou, Vincent Liew,
Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger, Renfei Zhou, Vincent Liew, Stefan Langerman
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.Padding
meta import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.Padding
import CslibFrontier.Computability.WordRAM.Admission
import CslibFrontier.Computability.WordRAM.BoundedAllocation
import CslibFrontier.Computability.WordRAM.BoundedWordScan
import CslibFrontier.Computability.WordRAM.ClaimColumns
import CslibFrontier.Computability.WordRAM.CountingLoop
meta import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Defs
import CslibFrontier.Computability.WordRAM.Dynamic
import CslibFrontier.Computability.WordRAM.MapOp
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.PackedFieldScan
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.RecordTally
import CslibFrontier.Computability.WordRAM.RegisterFrame
meta import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.RegisterLoad
import CslibFrontier.Computability.WordRAM.RepeatEach
import CslibFrontier.Computability.WordRAM.ScratchInput.BitFrameLoop
import CslibFrontier.Computability.WordRAM.Structured.FastEval
meta import CslibFrontier.Computability.WordRAM.Structured.FastEval
import CslibFrontier.Computability.WordRAM.Trace.RectangularWireGather
import CslibFrontier.Init

set_option linter.hashCommand false
set_option linter.privateModule false
/-! ## WordRAMAdmission -/

section WordRAMAdmissionSection

/-!
# Scalar admission endpoints

The ceiling logarithm admits values strictly below its envelope, while admitting the envelope
itself needs a spare bit. Native execution distinguishes these endpoints. Width zero still
admits word zero, so neither sufficient admission rule is claimed to be necessary.
-/

namespace CslibFrontierTests.WordRAMAdmission

open Cslib.WordRAM

-- A nonempty key domain fits exactly at its existing ceiling-logarithm width.
example (key : Fin 8) : Fits 3 key.val :=
  fits_of_lt_clog_le key.isLt (by decide)

example : Fits 3 7 := fits_of_lt_clog_le (B := 8) (by decide) (by decide)
example : Fits 4 8 := fits_of_clog_lt (by decide)

-- The non-strict logarithmic bound cannot admit the envelope's positive endpoint.
example : Nat.clog 2 8 = 3 ∧ ¬Fits 3 8 := by decide

-- The distinction matters to actual native execution, including its charged halt.
example :
    run (B := .standard) 3 [.op (.const (0 : Fin 1) 7), .halt 0] 2 (.init []) = some (7, 2) ∧
      run (B := .standard) 3 [.op (.const (0 : Fin 1) 8), .halt 0] 2 (.init []) = none ∧
      run (B := .standard) 4 [.op (.const (0 : Fin 1) 8), .halt 0] 2 (.init []) = some (8, 2) :=
  by decide

-- Zero-width and zero-envelope controls prevent accidental positivity hypotheses.
example : Fits 0 0 := fits_zero _
example : ¬Fits 0 1 := by decide
example : Nat.clog 2 0 = 0 ∧ Fits 1 0 := ⟨by decide, fits_of_clog_lt (by decide)⟩
example : Fits 0 0 ∧ ¬Nat.clog 2 0 < 0 := ⟨fits_zero _, by decide⟩

end CslibFrontierTests.WordRAMAdmission

end WordRAMAdmissionSection

/-! ## WordRAMBasis -/

section WordRAMBasisSection

/-!
# Word-RAM bases

Regressions for operation bases: a program over the additive basis runs, faults and halts exactly
as its translation over the standard basis does, the translation is the program written with the
standard instructions, programs avoiding the word-size operation do not read the word size,
the exact basis faults on subtraction below zero and division by zero, and decision transfers
along the maps between the named bases.
-/

namespace CslibFrontierTests.WordRAMBasis

open Cslib.WordRAM

/-! ## The named bases and their maps -/

/-- Addition, as an operation of the additive basis. -/
def addOp : Basis.additive.Op := ⟨.bin .add, by decide⟩

/-- Multiplication is an arithmetic operation. -/
def mulOp : Basis.arithmetic.Op := ⟨.bin .mul, by decide⟩

/-- The operations of the sub-bases are those listed, the word size is not one of them, and the
two routes from the additive to the standard basis agree on `addOp`. -/
example : (∀ f : Basis.additive.Op, f.val = .bin .add ∨ f.val = .bin .sub) ∧
    (¬∃ f : Basis.arithmetic.Op, f.val = .width) ∧
    (Basis.arithmeticHomStandard.comp Basis.additiveHomArithmetic).map addOp =
      Basis.additiveHomStandard.map addOp := by
  refine ⟨?_, ?_, Basis.arithmeticHomStandard_comp_additiveHomArithmetic addOp⟩
  · rintro ⟨f, hf⟩
    simpa using hf
  · rintro ⟨⟨f, hf⟩, rfl⟩
    simp at hf

/-! ## Running a program over a smaller basis -/

/-- Load the first input word into register `0` and add it to itself, over the additive basis. -/
def double : Program .additive 2 :=
  [.op (.const 1 1), .op (.load 0 1), .op (.alu addOp 0 ![0, 0]), .halt 0]

/-- The same program over the standard basis. -/
def doubleStandard : Program .standard 2 :=
  [.op (.const 1 1), .op (.load 0 1), .op (.bin .add 0 0 0), .halt 0]

/-- Translating along the inclusion yields `doubleStandard`, the additive program doubles `3` at
width `4` and faults on `4 + 4` at width `3`, the translation runs identically via `run_mapOp`,
and neither program reads the word size. -/
example :
    double.mapOp Basis.additiveHomStandard = doubleStandard ∧
    (run 4 double 10 (.init [3]) = some (6, 4) ∧ run 3 double 10 (.init [4]) = none) ∧
    run 4 doubleStandard 10 (.init [3]) = run 4 double 10 (.init [3]) ∧
    (¬double.ReadsWidth ∧ ¬doubleStandard.ReadsWidth) ∧
    (Basis.standard.ReadsWidth .width ∧ ¬Basis.standard.ReadsWidth (.bin .add)) :=
  ⟨by decide, by decide,
   (run_mapOp Basis.additiveHomStandard 4 double 10 (.init [3])).symm,
   by decide, by decide⟩

/-- A program that does not read the word size halts in the same way at every larger word size. -/
example (w : ℕ) (hw : 4 ≤ w) : Executes w double (.init [3]) 6 4 :=
  (Executes.of_run (fuel := 10) (by decide : run 4 double 10 (.init [3]) = some (6, 4))).mono_width
    (by decide) hw

/-! ## The exact basis -/

/-- Load the two input words into registers `0` and `1` and apply `f` to them, over the exact
basis. -/
def applyExact (f : BinOp) : Program .exact 3 :=
  [.op (.const 2 1), .op (.load 0 2), .op (.const 2 2), .op (.load 1 2),
    .op (.exactBin f 0 0 1), .halt 0]

/-- The same program over the standard basis. -/
def applyStandard (f : BinOp) : Program .standard 3 :=
  [.op (.const 2 1), .op (.load 0 2), .op (.const 2 2), .op (.load 1 2), .op (.bin f 0 0 1),
    .halt 0]

/-- Exact subtraction faults below zero, where the standard basis truncates to `0`. -/
example : run 4 (applyExact .sub) 10 (.init [5, 3]) = some (2, 6) ∧
    run 4 (applyExact .sub) 10 (.init [3, 5]) = none ∧
    run 4 (applyStandard .sub) 10 (.init [3, 5]) = some (0, 6) := by
  decide

/-- Exact division and remainder fault on a zero divisor, where the standard basis follows
Lean's `x / 0 = 0` and `x % 0 = x`. -/
example : run 4 (applyExact .div) 10 (.init [7, 2]) = some (3, 6) ∧
    run 4 (applyExact .div) 10 (.init [7, 0]) = none ∧
    run 4 (applyExact .mod) 10 (.init [7, 0]) = none ∧
    run 4 (applyStandard .div) 10 (.init [7, 0]) = some (0, 6) ∧
    run 4 (applyStandard .mod) 10 (.init [7, 0]) = some (7, 6) := by
  decide

/-- Word-size monotonicity covers exact subtraction: a successful run is a run at every larger
word size. -/
example (w : ℕ) (hw : 4 ≤ w) : Executes w (applyExact .sub) (.init [5, 3]) 2 6 :=
  (Executes.of_run (fuel := 10)
    (by decide : run 4 (applyExact .sub) 10 (.init [5, 3]) = some (2, 6))).mono_width
    (by decide) hw

/-! ## Decision grows with the basis -/

example {α : Type} {A : Set α} {encode : ℕ → α → List ℕ} {size : α → ℕ}
    (hLin : LinearTime .additive A encode size)
    (hPoly : PolynomialTime .arithmetic A encode size)
    (hULin : UniformLinearTime .additive A encode size)
    (hUPoly : UniformPolynomialTime .arithmetic A encode size) :
    LinearTime .standard A encode size ∧
    PolynomialTime .standard A encode size ∧
    UniformLinearTime .standard A encode size ∧
    UniformPolynomialTime .standard A encode size :=
  ⟨(hLin.mapOp Basis.additiveHomArithmetic).mapOp Basis.arithmeticHomStandard,
   hPoly.mapOp Basis.arithmeticHomStandard,
   (hULin.mapOp Basis.additiveHomArithmetic).mapOp Basis.arithmeticHomStandard,
   hUPoly.mapOp Basis.arithmeticHomStandard⟩

end CslibFrontierTests.WordRAMBasis

end WordRAMBasisSection

/-! ## WordRAMBoundedAllocation -/

section WordRAMBoundedAllocationSection

/-!
# BoundedAllocation Regression Tests

Non-vacuous unit tests for `readAt_execBounded`, `writeAt_execBounded`, and
`zeroFillSliceCode_execBounded` (including nonzero memory clearing, outside preservation,
top-of-memory `base + len = 2 ^ w`, aliased `rBase = rLen` with word-valid width-`3` data, and
`¬ReadsWidth`).
-/


namespace CslibFrontierTests.WordRAMBoundedAllocation

open Cslib.WordRAM

example :
    let x : Data 4 := ⟨![0, 0, 2, 3], fun a => a + 10⟩
    ∃ y, ExecBounded 4 10 (readAt 0 1 2 3) x y 2 ∧
      y.regs 0 = 5 ∧ y.regs 1 = 15 ∧ y.regs 2 = 2 ∧ y.regs 3 = 3 := by
  intro x
  refine ⟨_, readAt_execBounded (r := 4) (w := 4) (L := 10)
    (tmp := 0) (dst := 1) (ptr := 2) (idx := 3) (x := x) (by decide) (by decide), ?_⟩
  simp [x, Data.set]

example :
    let x : Data 4 := ⟨![0, 11, 2, 3], fun a => a + 10⟩
    ∃ y, ExecBounded 4 10 (writeAt 0 2 3 1) x y 2 ∧
      y.regs 0 = 5 ∧ y.mem 5 = 11 ∧ y.mem 4 = 14 ∧ y.mem ≠ x.mem := by
  intro x
  refine ⟨_, writeAt_execBounded (r := 4) (w := 4) (L := 10)
    (tmp := 0) (ptr := 2) (idx := 3) (src := 1) (x := x) (by decide) (by decide) (by decide), ?_⟩
  refine ⟨by simp [x, Data.set, Data.write], by simp [x, Data.set, Data.write],
    by simp [x, Data.set, Data.write], ?_⟩
  intro hmem
  have h5 := congrFun hmem 5
  simp [x, Data.set, Data.write] at h5

example :
    let x : Data 6 := ⟨![4, 3, 9, 8, 7, 77], fun a => a + 10⟩
    (∃ y, ExecBounded 8 100 (zeroFillSliceCode 0 1 2 3 4) x y 23 ∧
        y.mem 4 = 0 ∧ y.mem 5 = 0 ∧ y.mem 6 = 0 ∧
        y.mem 3 = 13 ∧ y.mem 7 = 17 ∧ y.mem ≠ x.mem ∧
        y.regs 0 = 4 ∧ y.regs 1 = 3 ∧ y.regs 4 = 1 ∧ y.regs 5 = 77) ∧
      ¬(zeroFillSliceCode (r := 6) 0 1 2 3 4).ReadsWidth := by
  intro x
  obtain ⟨y, hy, hout, hin, hr0, hr1, hr4, hother⟩ :=
    zeroFillSliceCode_execBounded (w := 8) (L := 100) (x := x) 0 1 2 3 4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨y, hy, hin 4 (by decide) (by decide), hin 5 (by decide) (by decide),
      hin 6 (by decide) (by decide), hout 3 (by decide), hout 7 (by decide), ?_,
      hr0, hr1, hr4, hother 5 (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
    zeroFillSliceCode_not_readsWidth 0 1 2 3 4⟩
  intro hmem
  have h4 := congrFun hmem 4
  rw [hin 4 (by decide) (by decide)] at h4
  exact absurd h4 (by decide)

example :
    let x : Data 4 := ⟨![4, 5, 6, 7], fun a => a % 7 + 1⟩
    ∃ y, ExecBounded 3 8 (zeroFillSliceCode 0 0 1 2 3) x y 29 ∧
      y.mem 3 = 4 ∧ y.mem 4 = 0 ∧ y.mem 7 = 0 ∧ y.mem 8 = 2 ∧
      y.regs 0 = 4 ∧ y.regs 3 = 1 := by
  intro x
  obtain ⟨y, hy, hout, hin, hr0, _, hr3, _⟩ :=
    zeroFillSliceCode_execBounded (w := 3) (L := 8) (x := x) 0 0 1 2 3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨y, hy, hout 3 (by decide), hin 4 (by decide) (by decide),
    hin 7 (by decide) (by decide), hout 8 (by decide), hr0, hr3⟩

end CslibFrontierTests.WordRAMBoundedAllocation

end WordRAMBoundedAllocationSection

/-! ## WordRAMBoundedWordScan -/

namespace CslibFrontierTests.WordRAMBoundedWordScan

/-!
The scans start with arbitrary scratch registers. Two 2-bit words meet the individual limit
but exceed both the total budget and the word width, and a trailing zero preserves rejection.
-/

open Cslib.WordRAM Cslib.WordRAM.BoundedWordScan
open Cslib.WordRAM.BoundedWordScan.Reg

example :
    let x : Data 8 := ⟨![0, 3, 3, 3, 3, 3, 3, 0], fun addr => if addr < 2 then 3 else 0⟩
    ((boundCode.eval 2 4 x).map fun (y, ticks) =>
      (y.regs src, y.regs len, y.regs cap, y.regs verdict, ticks)) = some (0, 3, 3, 1, 26) ∧
      ((sumCode.eval 2 4 x).map fun (y, ticks) =>
        (y.regs verdict, y.regs cap, y.mem 0, y.mem 1, ticks)) = some (0, 0, 3, 3, 29) := by
  decide

example : (initial 2 2 0 (fun _ => 0)).Bounded 2 ∧ ¬ Fits 2 (2 + 2) :=
  ⟨initial_bounded _ (by decide) (by decide) (by decide) (fun _ => fits_zero 2), by decide⟩

example :
    let x₀ : Data 8 := initial 0 2 3 (fun a => if a < 2 then 3 else 0)
    (∃ y, ExecWithin 2 boundCode x₀ y 19 ∧ y.regs verdict = 1 ∧
        Fits 2 (y.regs cap) ∧ ∀ j < 2, Fits 2 (y.mem (0 + j))) ∧
    (∃ y, ExecWithin 2 sumCode x₀ y 21 ∧ y.regs verdict = 0 ∧
        ∀ j < 2, Fits 2 (y.mem (0 + j))) := by
  let x₀ : Data 8 := initial 0 2 3 (fun a => if a < 2 then 3 else 0)
  have hmem : ∀ j < 2, Fits 2 (x₀.mem (0 + j)) := fun j hj => by
    have : x₀.mem (0 + j) = 3 := by simp only [x₀, initial, Nat.zero_add, hj, ↓reduceIte]
    rw [this]
    decide
  obtain ⟨y₁, hy₁, -, -, -, -, hv₁, hcap₁, hf₁⟩ :=
    bound_exec (w := 2) x₀ rfl rfl rfl (by decide) (by decide) hmem (by decide)
  obtain ⟨y₂, hy₂, -, -, -, -, hv₂, hf₂⟩ :=
    sum_exec_remaining (w := 2) x₀ rfl rfl rfl (by decide) (by decide) hmem (by decide)
  have h1 : y₁.regs verdict = 1 := by
    rw [hv₁]
    decide
  have h2 : y₂.regs verdict = 0 := by
    rw [hv₂]
    simp only [x₀, initial, ArrayCopySum.wordSum]
    decide
  exact ⟨⟨y₁, hy₁, h1, hcap₁, hf₁⟩, ⟨y₂, hy₂, h2, hf₂⟩⟩

end CslibFrontierTests.WordRAMBoundedWordScan

/-! ## WordRAMCanonicalResults -/

namespace CslibFrontierTests.WordRAMCanonicalResults

/-! Canonical native result parsing copies payload words and rejects malformed typed tags and
indices. Option and product examples exercise the shared sequential output bank. -/

open Cslib.WordRAM

example (word : ℕ) : ResultType.nat.decode (fun _ => word) 0 = some word := rfl

example : ResultType.bool.decode (fun _ => 0) 0 = some false := by decide
example : ResultType.bool.decode (fun _ => 1) 0 = some true := by decide
example : ResultType.bool.decode (fun _ => 2) 0 = none := by decide

example : (ResultType.fin 3).decode (fun _ => 2) 0 = some ⟨2, by decide⟩ := by decide
example : (ResultType.fin 3).decode (fun _ => 3) 0 = none := by decide
example : (ResultType.fin 0).decode (fun _ => 0) 0 = none := by decide

example : ResultType.unit.decode (fun _ => 99) 0 = some PUnit.unit := rfl

example : (ResultType.option .nat).decode (fun _ => 0) 0 = some none := by decide
example : (ResultType.option .nat).decode (fun i => [1, 7].getD i 0) 0 = some (some 7) := by
  decide
example : (ResultType.option .nat).decode (fun _ => 2) 0 = none := by decide

example : (ResultType.prod .nat .bool).decode (fun i => [17, 1].getD i 0) 0 =
    some (17, true) := by decide
example : (ResultType.option (.prod .nat (.fin 3))).decode
    (fun i => [1, 17, 2].getD i 0) 0 = some (some (17, ⟨2, by decide⟩)) := by decide
example : (ResultType.option (.prod .nat (.fin 3))).decode
    (fun i => [1, 17, 3].getD i 0) 0 = none := by decide

/-- Even an arbitrary semantic function cannot be supplied by the native natural parser: the
claimed answer must already be the actual output-bank word. -/
example {B : Basis} {r : ℕ} (P : DynamicProgram ⟨ℕ, fun _ => ℕ⟩ r B)
    (f : ℕ → ℕ) (o : ℕ) (regs : Fin r → ℕ) (ho : P.resultType o = .nat)
    (hf : f o ≠ regs (P.resultBank 0)) (hd : P.decode o regs = some (f o)) : False := by
  rw [P.decode_nat o regs ho] at hd
  exact hf (Option.some.inj hd).symm

end CslibFrontierTests.WordRAMCanonicalResults

/-! ## WordRAMCountingLoop -/

section WordRAMCountingLoopSection

/-!
# Counting loops from dirty states and nonzero indices

The generic rule is applied to a real one-instruction body, with exact interpreter clocks.
Padding checks empty/nonempty output, overwritten dirty cells and both adjacent sentinels.
-/


namespace CslibFrontierTests.WordRAMCountingLoop

open Cslib.WordRAM

private abbrev index : Fin 4 := 0
private abbrev limit : Fin 4 := 1
private abbrev one : Fin 4 := 2
private abbrev sentinel : Fin 4 := 3

private def body : Code .standard 4 := ram[ index ← index + one ]
private def loop : Code .standard 4 := .loop (.lt index limit) body

-- A proof client starting at any bounded index: memory and an unrelated dirty register survive.
example {w N : ℕ} (x : Data 4) (hN : x.regs limit = N) (h1 : x.regs one = 1)
    (hle : x.regs index ≤ N) (hfit : Fits w N) :
    ∃ y, ExecWithin w loop x y ((N - x.regs index) * 3 + 2) ∧
      y.regs index = N ∧ y.mem = x.mem ∧ y.regs sentinel = x.regs sentinel := by
  let P (_ : ℕ) (y : Data 4) := y.regs limit = N ∧ y.regs one = 1 ∧
    y.mem = x.mem ∧ y.regs sentinel = x.regs sentinel
  have step (y : Data 4) (hy : P (y.regs index) y) (hi : y.regs index < N) :
      ∃ z, ExecWithin w body y z 1 ∧ P (y.regs index + 1) z ∧
        z.regs index = y.regs index + 1 := by
    have he : ExecWithin w body y (y.set index (y.regs index + 1)) 1 := by
      ram_eval [body, hy.2.1, hfit.of_le (by omega : y.regs index + 1 ≤ N)]
    refine ⟨_, he, ⟨?_, ?_, hy.2.2.1, ?_⟩, by simp⟩
    · exact (he.regs_eq (by decide : body.Preserves limit)).trans hy.1
    · exact (he.regs_eq (by decide : body.Preserves one)).trans hy.2.1
    · exact (he.regs_eq (by decide : body.Preserves sentinel)).trans hy.2.2.2
  obtain ⟨y, he, ⟨_, _, hm, hs⟩, hi⟩ := ExecWithin.loop_count P
    (fun _ hy => hy.1) step hle ⟨hN, h1, rfl, rfl⟩
  exact ⟨y, he, hi, hm, hs⟩

private def start (j N : ℕ) : Data 4 :=
  ⟨![j, N, 1, 6], fun a => a + 20⟩

-- The endpoint is the largest three-bit word: N fits, but N+1 does not.
#guard match loop.eval 3 3 (start 5 7) with
  | some (y, t) => y.regs index == 7 && y.regs limit == 7 && y.regs sentinel == 6 &&
      y.mem 12 == 32 && t == 8
  | none => false

#guard match loop.eval 3 0 (start 7 7) with
  | some (y, t) => y.regs index == 7 && y.mem 12 == 32 && t == 2
  | none => false

example : Fits 3 7 ∧ ¬Fits 3 8 := by decide

private def paddingStart (n : ℕ) : Data 10 :=
  ⟨![2, n, 3, 4, 5, 6, 99, 98, 97, 96], fun a => a + 100⟩

open Cslib.Algorithms.WordRAM.ThreeSum.ChanHe

-- No stores in the empty case; setup three plus final exit two, from dirty registers/memory.
#guard match Padding.program.eval 5 0 (paddingStart 0) with
  | some (y, t) => y.mem 2 == 102 && y.mem 1 == 101 &&
      y.regs Padding.dst == 2 && y.regs Padding.len == 0 && t == 5
  | none => false

-- Two complete groups overwrite all old cells; input arguments and adjacent cells survive.
#guard match Padding.program.eval 5 2 (paddingStart 2) with
  | some (y, t) => y.mem 1 == 101 && y.mem 2 == 3 && y.mem 3 == 4 && y.mem 4 == 5 &&
      y.mem 5 == 6 && y.mem 6 == 3 && y.mem 7 == 4 && y.mem 8 == 5 && y.mem 9 == 6 &&
      y.mem 10 == 110 && y.regs Padding.dst == 2 && y.regs Padding.len == 2 &&
      y.regs Padding.pad0 == 3 && y.regs Padding.pad3 == 6 && t == 29
  | none => false

-- The empty proof client needs only the existing fits, with no one-past-the-counter premise.
example : ∃ y, ExecWithin 3 Padding.program (paddingStart 0) y 5 ∧
    y.mem 2 = 102 ∧ y.mem 10 = 110 := by
  obtain ⟨y, hy, hm, _⟩ := Padding.exec (w := 3) (paddingStart 0) (by decide) (by decide)
  refine ⟨y, hy, ?_, ?_⟩
  all_goals rw [hm]; decide

-- The migrated public proof retains the exact 12*N+5 allowance and dirty-memory contract.
example : ∃ y, ExecWithin 5 Padding.program (paddingStart 2) y 29 ∧
    y.mem 2 = 3 ∧ y.mem 9 = 6 ∧ y.mem 10 = 110 ∧ y.regs Padding.pad3 = 6 := by
  obtain ⟨y, hy, hm, hr⟩ := Padding.exec (w := 5) (paddingStart 2) (by decide) (by decide)
  refine ⟨y, hy, ?_, ?_, ?_, hr Padding.pad3 (by decide)⟩
  all_goals rw [hm]; decide

end CslibFrontierTests.WordRAMCountingLoop

end WordRAMCountingLoopSection

/-! ## WordRAMGeneric -/

section WordRAMGenericSection

/-!
# Exact word-RAM specialization

The adapter retains overflow faults and the original policy on arbitrary states: moves, halts
and control labels are not checked against the word width. These tests exercise those choices,
in addition to a nonempty-input computation and the general exact-count equivalence.
-/

namespace CslibFrontierTests.WordRAMGeneric

open Cslib WordRAM

private def double : Program .standard 2 :=
  [.op (.const 1 1), .op (.load 0 1), .op (.bin .add 0 0 0), .halt 0]

private def oversized : State 2 := ⟨0, ⟨fun _ => 9, fun _ => 0⟩⟩

/-- The generic adapter preserves nonempty-input execution, overflow faults, unchecked moves/halts
on arbitrary initial data, and unbounded natural control labels. -/
example :
    GenericRAM.run (M := Basis.standard.genericModel) 4 double.toGeneric 4
      ((State.init [3]).toGeneric .standard) = some (6, 4) ∧
    GenericRAM.step (M := Basis.standard.genericModel) 3
      (Program.toGeneric (B := .standard) [.op (.const (0 : Fin 1) 8), .halt 0])
      ((State.init []).toGeneric .standard) = .fault ∧
    GenericRAM.run (M := Basis.standard.genericModel) 0
      (Program.toGeneric (B := .standard) [.op (.copy 0 1), .halt 0]) 2
      (oversized.toGeneric .standard) = some (9, 2) ∧
    GenericRAM.step (M := Basis.standard.genericModel) 0
      (Program.toGeneric (B := .standard) [.jump 100]) (oversized.toGeneric .standard) =
      .next ((⟨100, oversized.data⟩ : State 2).toGeneric .standard) :=
  ⟨by rw [run_toGeneric]; decide,
   by rw [step_toGeneric]; rfl,
   by rw [run_toGeneric]; rfl,
   by rw [step_toGeneric]; rfl⟩

/-- The word RAM's interpreter metatheory is the generic one transported: a concrete run found by
the interpreter is a halting execution, and its output and count are unique. -/
example : Executes 4 double (State.init [3]) 6 4 ∧
    ∀ v n, Executes 4 double (State.init [3]) v n → v = 6 ∧ n = 4 :=
  have h : Executes 4 double (State.init [3]) 6 4 := .of_run (fuel := 4) (by decide)
  ⟨h, fun _ _ h' => (h.unique h').imp Eq.symm Eq.symm⟩

/-- A constant that does not fit the word faults, so the program has no halting execution. -/
example (v n : ℕ) :
    ¬Executes 3 ([.op (.const 0 8), .halt 0] : Program .standard 1) (State.init []) v n :=
  not_executes_of_fault rfl

end CslibFrontierTests.WordRAMGeneric

end WordRAMGenericSection

/-! ## WordRAMPackedFieldScan -/

section WordRAMPackedFieldScanSection

/-! The native field reader preserves memory and keeps a failed verdict after a valid digit. -/

namespace CslibFrontierTests.WordRAMPackedFieldScan

open Cslib.WordRAM

private def tape (a : ℕ) : ℕ :=
  if a = 4 ∨ a = 6 then 1 else if a = 5 then 2 else 0

-- The reader visits addresses 6, 5, 4. It treats the middle cell as zero and
-- the final valid digit does not clear the failure.
example : ∃ y, ExecWithin 4 PackedFieldScan.code (PackedFieldScan.initial 4 3 tape) y 35 ∧
    y.regs PackedFieldScan.value = 5 ∧ y.regs PackedFieldScan.verdict = 0 ∧ y.mem = tape := by
  obtain ⟨y, hExec, hMem, hValue, hBound, hValid⟩ :=
    PackedFieldScan.exec (w := 4) 4 3 tape (by decide) (by decide)
  have hInvalid : y.regs PackedFieldScan.verdict ≠ 1 := by
    intro h
    exact (by decide : ¬ tape (4 + 1) < 2) (hValid.mp h 1 (by decide))
  have hDecoded : (Cslib.BitString.equivFin 3 (PackedFieldScan.bits tape 4 3)).val = 5 := by
    decide
  exact ⟨y, hExec, hValue.trans hDecoded, by omega, hMem⟩

end CslibFrontierTests.WordRAMPackedFieldScan

end WordRAMPackedFieldScanSection

/-! ## WordRAMPreservesMask -/

section WordRAMPreservesMaskSection

/-!
# Reflected register-preservation and width-read checks

Regression tests for `CslibFrontier.Computability.WordRAM.PreservesMask`: single-pass `Bool`
preservation checks (`Code.preservesAll`, `Code.preserves_of_preservesAllPred`), register-write
interval bounds (`Code.writeStart`, `Code.writeEnd`), width-read reflection
(`Code.readsWidthBool`, `Code.not_readsWidth_of_readsWidthBool`), and compositional `Code.rename`
lemmas across data instructions, branches, loops, stores, and `Code.rand` over large register
banks without raising `maxRecDepth`.
-/

namespace CslibFrontierTests.WordRAMPreservesMask

open Cslib.WordRAM

private abbrev r0 : Fin 8 := 0
private abbrev r1 : Fin 8 := 1
private abbrev r2 : Fin 8 := 2
private abbrev r3 : Fin 8 := 3
private abbrev r4 : Fin 8 := 4
private abbrev r5 : Fin 8 := 5

/-- Sample loop-and-branch kernel writing only registers `2`, `3`, and `4` (plus a memory store). -/
private def sampleKernel : Code .standard 8 := ram[
  r2 ← #1;
  r3 ← r0 + r1;
  while r2 < r3 do [
    if r2 = r1 then [ r4 ← *r0 ] else [ *r0 ← r3 ];
    r2 ← r2 + r2 ] ]

example : sampleKernel.writeStart = 2 := rfl
example : sampleKernel.writeEnd = 5 := rfl
example : sampleKernel.readsWidthBool = false := rfl

example (i : Fin 8) (hi : i.val < 2) : sampleKernel.Preserves i :=
  Code.preserves_of_writeStart (by decide) hi

example (i : Fin 8) (hi : 5 ≤ i.val) : sampleKernel.Preserves i :=
  Code.preserves_of_writeEnd (by decide) hi

example : ∀ i : Fin 8, (i.val < 2 ∨ i = r5) → sampleKernel.Preserves i :=
  Code.preserves_of_preservesAllPred rfl

example : ¬sampleKernel.ReadsWidth :=
  Code.not_readsWidth_of_readsWidthBool rfl

/-- `Code.rand` writes its destination register without reading width. -/
private def randSample : Code .standard 8 :=
  .seq sampleKernel (.rand r5 r0)

example : randSample.writeStart = 2 := rfl
example : randSample.writeEnd = 6 := rfl
example : ¬randSample.ReadsWidth :=
  Code.not_readsWidth_of_readsWidthBool rfl

example : ∀ i : Fin 8, (i.val < 2 ∨ 6 ≤ i.val) → randSample.Preserves i :=
  Code.preserves_of_preservesAllPred rfl

/-- `Op.width` sets `readsWidthBool = true`. -/
private def widthSample : Code .standard 8 :=
  .seq sampleKernel (.op (.width r4))

example : widthSample.readsWidthBool = true := rfl
example : widthSample.ReadsWidth :=
  widthSample.readsWidthBool_eq_true_iff.mp rfl

/-- Store-only programs preserve all registers (`writeStart = r`, `writeEnd = 0`). -/
private def storeOnly : Code .standard 8 := ram[ *r0 ← r1; *r2 ← r3 ]

example : storeOnly.writeStart = 8 := rfl
example : storeOnly.writeEnd = 0 := rfl
example (i : Fin 8) : storeOnly.Preserves i :=
  Code.preserves_of_writeEnd (by decide : storeOnly.writeEnd ≤ 0) (Nat.zero_le _)

/-- Compositional `rename` rules on a 400-register caller bank with default `maxRecDepth`. -/
private def highBank (j : Fin 8) : Fin 400 := ⟨320 + j.val, by omega⟩

private def callerProg : Code .standard 400 :=
  .seq (randSample.rename highBank) (.op (.const ⟨350, by decide⟩ 7))

example : ∀ i : Fin 400, (i.val < 320 ∨ (330 ≤ i.val ∧ i.val < 350) ∨ 351 ≤ i.val) →
    callerProg.Preserves i := by
  apply Code.preserves_of_preservesAllPred
  simp only [callerProg, Code.preservesAll]
  rw [Code.preservesAll_rename_of_false (f := highBank) (by decide)]
  rfl

example : ¬callerProg.ReadsWidth := by
  apply Code.not_readsWidth_of_readsWidthBool
  simp only [callerProg, Code.readsWidthBool, Code.readsWidthBool_rename]
  rfl

end CslibFrontierTests.WordRAMPreservesMask

end WordRAMPreservesMaskSection

/-! ## WordRAMRecordTally -/

namespace CslibFrontierTests.WordRAMRecordTally

/-!
Tally a repeated address below the stream and an address above it whose counter only has room
for its single increment. The stream itself is preserved.
-/

open Cslib.WordRAM

example :
    let mem (a : ℕ) := if a = 0 then 2 else if a = 4 ∨ a = 6 then 6 else 0
    (RecordTally.code.eval 3 4 (RecordTally.initial 2 3 mem)).map
      (fun (y, ticks) => (y.mem 0, y.mem 2, y.mem 3, y.mem 4, y.mem 6, ticks)) =
        some (4, 0, 0, 6, 7, 26) := by
  decide

example :
    let mem (a : ℕ) := if a = 0 then 2 else if a = 4 ∨ a = 6 then 6 else 0
    ∃ y, Exec 3 RecordTally.code (RecordTally.initial 2 3 mem) y 26 ∧
      y.mem 0 = 4 ∧ y.mem 6 = 7 ∧ Fits 3 (y.regs 2) ∧
      (∀ i < 3, Fits 3 (y.mem (2 + i))) ∧ (∀ a ∈ [0, 0, 6], Fits 3 (y.mem a)) := by
  let mem (a : ℕ) := if a = 0 then 2 else if a = 4 ∨ a = 6 then 6 else 0
  obtain ⟨y, hy, hm, h2, hstream, hcnt⟩ := RecordTally.address_counts_exec 3 [0, 0, 6]
    (RecordTally.initial 2 3 mem) rfl rfl rfl (by decide)
    (fun i hi => by
      match i, hi with
      | 0, _ | 1, _ | 2, _ => rfl
      | _ + 3, hi =>
        simp only [List.length_cons, List.length_nil] at hi
        omega)
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> decide)
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> dsimp [mem, RecordTally.initial] <;> decide)
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> decide)
    (by decide)
  have hm0 : y.mem 0 = 4 := by
    rw [hm 0]
    decide
  have hm6 : y.mem 6 = 7 := by
    rw [hm 6]
    decide
  exact ⟨y, hy, hm0, hm6, h2, hstream, hcnt⟩

end CslibFrontierTests.WordRAMRecordTally

/-! ## WordRAMRegisterFrames -/

section WordRAMRegisterFramesSection

/-!
# Contiguous register banks and dirty caller frames

A two-register routine copies its input in an interior bank. The theorem applies the shared
interval frame to the actual one-instruction execution; dirty caller registers and memory
remain unrestricted. Registers inside the bank can change, as the negative control checks.
-/

namespace CslibFrontierTests.WordRAMRegisterFrames

open Cslib.WordRAM

private def bank (i : Fin 2) : Fin 6 := ⟨2 + i.val, by omega⟩

private def copy : Code .standard 2 := .op (.copy 0 1)

/-- Both sides of an interior bank are framed by the actual charged execution. -/
theorem copy_frame (w : ℕ) (x : Data 6) :
    ∃ y, ExecWithin w (copy.rename bank) x y 1 ∧ y.regs 2 = x.regs 3 ∧
      y.mem = x.mem ∧ ∀ i, i.val < 2 ∨ 4 ≤ i.val → y.regs i = x.regs i := by
  let y := x.set 2 (x.regs 3)
  have he : ExecWithin w (copy.rename bank) x y 1 := ExecWithin.copy
  exact ⟨y, he, by simp only [y, Data.set_regs, Function.update_self], rfl,
    fun i hi => he.regs_eq (copy.preserves_rename_of_offset bank (fun _ => rfl) i hi)⟩

private def dirty : Data 6 := (Data.init [999]).set 0 717 |>.set 2 4 |>.set 3 7 |>.set 5 991

#guard match (copy.rename bank).eval 3 1 dirty with
  | some (y, _) => y.regs 2 == 7 && y.regs 0 == 717 && y.regs 5 == 991 && y.mem 1 == 999
  | none => false

-- An owned destination is writable; it cannot satisfy the outside-interval premise.
example : ¬(copy.rename bank).Preserves 2 := by decide
example : ¬((2 : Fin 6).val < 2 ∨ 4 ≤ (2 : Fin 6).val) := by decide

end CslibFrontierTests.WordRAMRegisterFrames

end WordRAMRegisterFramesSection

/-! ## WordRAMRegisterLoad -/

namespace CslibFrontierTests.WordRAMRegisterLoad

/-! Load two words into nonconsecutive destinations and preserve an unrelated register. -/

open Cslib.WordRAM

example :
    let x : Data 5 := ⟨![1, 1, 0, 7, 0], fun a => if a = 1 then 4 else 6⟩
    ((RegisterLoad.code (0 : Fin 5) 1 ![4, 2]).eval 3 0 x).map
      (fun (y, ticks) => (y.regs 0, y.regs 4, y.regs 2, y.regs 3, y.mem 1, ticks)) =
        some (3, 4, 6, 7, 4, 5) := by
  decide

end CslibFrontierTests.WordRAMRegisterLoad

/-! ## WordRAMRectangularWireGather -/

namespace CslibFrontierTests.WordRAMRectangularWireGather

open Cslib.WordRAM

example :
    let L : RectangularWireGather.Layout := ⟨0, 3, 2, 2, 8⟩
    let mem (a : ℕ) := a % 5
    ∃ y, Exec 4 RectangularWireGather.code (RectangularWireGather.initial L mem) y 46 ∧
      y.mem 8 = 0 ∧ y.mem 9 = 1 ∧ y.mem 10 = 3 ∧ y.mem 11 = 4 ∧
      (∀ r, Fits 4 (y.regs r)) ∧ ∀ i < 4, Fits 4 (y.mem (8 + i)) := by
  let L : RectangularWireGather.Layout := ⟨0, 3, 2, 2, 8⟩
  let mem (a : ℕ) := a % 5
  obtain ⟨y, he, hImg, _, hRegs, hOut⟩ := RectangularWireGather.code_exec 4 L mem
    (Or.inr (by decide)) (by decide) (by decide) (by decide) (by decide)
    (fun i hi => by
      dsimp [L, RectangularWireGather.count] at hi
      match i with
      | 0 | 1 | 2 | 3 => decide
      | _ + 4 => omega)
  refine ⟨y, he, ?_, ?_, ?_, ?_, hRegs, hOut⟩
  · simpa [L, mem, RectangularWireGather.sourceAt] using hImg 0 (by decide)
  · simpa [L, mem, RectangularWireGather.sourceAt] using hImg 1 (by decide)
  · simpa [L, mem, RectangularWireGather.sourceAt] using hImg 2 (by decide)
  · simpa [L, mem, RectangularWireGather.sourceAt] using hImg 3 (by decide)

end CslibFrontierTests.WordRAMRectangularWireGather

/-! ## WordRAMStructuredRename -/

section WordRAMStructuredRenameSection

/-! # Register renaming on generic Word-RAM programs -/

namespace CslibFrontierTests.WordRAMStructuredRename

open Cslib.WordRAM

-- Existing Word-RAM programs can use the constructor arguments by name.
example {B : Basis} {r : ℕ} (a b : Code B r) (t : Cond r) :
    Code.branch (c := t) (pos := Code.seq (c₁ := a) (c₂ := b)) (neg := Code.loop (c := t) b) =
      Cslib.Program.Code.branch t (.seq a b) (.loop t b) := rfl

private def copyUntilEqual : Cslib.Program.Code (GenericOp .standard 2) (Cond 2) :=
  .loopUntil (.eq 0 1) (.op (.inl (.copy 0 1)))

/-- A two-register routine run on registers 1 and 2, starting with distinct values, executes
one iteration and the exit test. Its caller retains the other registers and memory. -/
example (x : Data 3) (hdiff : x.regs 1 ≠ x.regs 2) :
    Cslib.Program.Exec (instructionSet 8 .standard 3)
      (copyUntilEqual.map (GenericOp.rename Fin.succ) (Cond.rename Fin.succ))
      x (((x.comap Fin.succ).set 0 (x.regs 2)).extend Fin.succ x) 4 :=
  Exec.rename (Fin.succ_injective 2) <| .loopUntil_iter hdiff (.op rfl) (.loopUntil_exit rfl)

/-- A shared program renames the destination and bound register of a random draw. -/
example : ((Code.rand 0 1 : Code .standard 2).map
    (GenericOp.rename Fin.succ) (Cond.rename Fin.succ)) = .op (.inr (1, 2)) := rfl

-- Compiled evaluation uses the array-backed interpreter. The initially false until test needs
-- one iteration of fuel, and the zero-cost empty statement leaves the total at four.
private def dirty : Data 2 := ⟨fun i => i.val, fun _ => 17⟩

private def copyAndSkip : Code .standard 2 := .seq copyUntilEqual .skip


#guard (copyAndSkip.eval 8 0 dirty).isNone
#guard (copyAndSkip.eval 8 1 dirty).map (fun (x, t) => (x.regs 0, x.mem 0, t)) == some (1, 17, 4)
#guard ((Code.rand 0 1 : Code .standard 2).eval 8 1 dirty).isNone

end CslibFrontierTests.WordRAMStructuredRename

end WordRAMStructuredRenameSection

/-! ## WordRAMFitsBoundaries -/

namespace CslibFrontierTests.WordRAMFitsBoundaries

open Cslib.WordRAM

-- `ScratchInput.exec_fromAddresses` installs a fitting framed input and certifies window fits.
example :
    let x : Data 8 := Data.init [5]
    ∃ y, ExecWithin 3 (ScratchInput.fromAddresses 0 2 2) x y 26 ∧
      y.mem 2 = 1 ∧ y.mem 3 = 5 ∧ ∀ j < 2, Fits 3 (y.mem (2 + j)) := by
  let x : Data 8 := Data.init [5]
  obtain ⟨y, hy, hm, hfit⟩ := ScratchInput.exec_fromAddresses (w := 3) (start := 0) (dst := 2)
    (span := 2) x [5] (by decide)
    (fun v hv => by
      simp only [List.mem_singleton] at hv
      subst hv
      decide)
    (by decide) (by decide) (fun j _ => by simp [x])
  have hm2 : y.mem 2 = 1 :=
    (congrFun hm 2).trans (ScratchInput.installPrefix_read (j := 0) (by decide))
  have hm3 : y.mem 3 = 5 :=
    (congrFun hm 3).trans (ScratchInput.installPrefix_read (j := 1) (by decide))
  exact ⟨y, hy, hm2, hm3, hfit⟩

-- `BitFrame.Loop.exec` certifies descriptor-table and output-bit fits with fitting shift index.
example :
    let mem (a : ℕ) := if a = 0 then 1 else if a = 1 then 1 else 0
    let x : Data 10 := ⟨![2, 0, 1, 0, 0, 0, 0, 0, 0, 0], mem⟩
    ∃ y, ExecWithin 2 BitFrame.Loop.code x y 22 ∧
      (∀ k < 2, Fits 2 (y.mem (0 + k))) ∧ ∀ j < 1, Fits 2 (y.mem (2 + j)) := by
  let pins : List BitFrame.Source := [.bit 0 1]
  let mem (a : ℕ) := if a = 0 then 1 else if a = 1 then 1 else 0
  let x : Data 10 := ⟨![2, 0, 1, 0, 0, 0, 0, 0, 0, 0], mem⟩
  obtain ⟨y, hy, -, htab, hout⟩ := BitFrame.Loop.exec (w := 2) pins x rfl (by decide) (by decide)
    (by decide)
    (fun i hi => by
      match i, hi with
      | 0, _ => exact ⟨rfl, rfl⟩
      | _ + 1, hi =>
        simp only [pins, List.length_cons, List.length_nil] at hi
        omega)
    (fun a i h => by
      simp only [pins, List.mem_singleton, BitFrame.Source.bit.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      dsimp [x, mem]
      decide)
    (fun a i h => by
      simp only [pins, List.mem_singleton, BitFrame.Source.bit.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      decide)
  exact ⟨y, hy, htab, hout⟩

-- `ClaimColumns.table_exec` bounds `count` at `n = 0` and remains valid at `w = 0`
-- without `Fits 0 1`.
example :
    let x : Data 10 := ⟨fun _ => 0, fun _ => 0⟩
    (∃ y, ExecWithin 0 (ClaimColumns.table 0) x y 1 ∧ Fits 0 (y.regs (ClaimColumns.bank 1))) ∧
    ¬ Fits 0 1 := by
  let x : Data 10 := ⟨fun _ => 0, fun _ => 0⟩
  obtain ⟨y, hy, -, -, -, hlen, -⟩ := ClaimColumns.table_exec (w := 0) (source := 0) (count := 0)
    (output := 0) (limit := 0) 0 x ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by decide) (by decide)
    (by decide) (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  exact ⟨⟨y, hy, hlen⟩, by decide⟩

-- `RepeatEach.exec` certifies all 8 registers, source flags, and written halves fit in `w` bits.
example :
    let mem (a : ℕ) := if a = 0 then 3 else 0
    ∃ y, ExecWithin 2 RepeatEach.code (RepeatEach.initial 0 1 1 2 mem) y 19 ∧
      y.mem 1 = 3 ∧ y.mem 2 = 3 ∧ (∀ i, Fits 2 (y.regs i)) ∧
      (∀ j < 1, Fits 2 (y.mem (0 + j))) ∧ ∀ k : Fin 2, Fits 2 (y.mem (1 + k.val)) := by
  let mem (a : ℕ) := if a = 0 then 3 else 0
  obtain ⟨y, hy, hvals, -, hregs, hsrc, hdst⟩ := RepeatEach.exec (w := 2) (src := 0) (dst := 1)
    (sites := 1) (halves := 2) mem (Or.inl (by decide)) (by decide) (by decide)
    (fun j hj => by
      have : j = 0 := by omega
      subst this
      dsimp [mem]
      decide)
    (by decide) (by decide)
  exact ⟨y, hy, by simpa [mem] using hvals ⟨0, by decide⟩,
    by simpa [mem] using hvals ⟨1, by decide⟩, hregs, hsrc, hdst⟩

end CslibFrontierTests.WordRAMFitsBoundaries
