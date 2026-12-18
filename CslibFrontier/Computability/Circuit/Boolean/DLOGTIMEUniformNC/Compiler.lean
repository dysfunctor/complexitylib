/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC0
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace

import CslibFrontier.Computability.Circuit.Boolean.Encoding.LogSpace
import CslibFrontier.Computability.Circuit.Boolean.RevHeap
import CslibFrontier.Computability.Circuit.Boolean.UniformTC.GateKit
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.Nat.Bitwise.CommonPrefix
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Power-of-2-aligned 4-stage De Morgan compiler for `TCⁱ` and `ACⁱ[q]`

Compiles any `Unbounded.extSignature` circuit `C` (with `3 ≤ r`, `n + C.size ≤ 2 ^ r`, and
`C.FanInAtMost (2 ^ r)`) into a fan-in-2 De Morgan circuit of exact power-of-2 size
`2 ^ (4 * r + 9 + mode.qPad)` and depth `O(r * C.depth)`, parameterized by an extended gate mode
(`ExtGateMode.maj` or `ExtGateMode.mod q`).

Every source gate `g < 2 ^ r` occupies an aligned block of `4 * stagePow mode (2 ^ r)` gates
structured into four power-of-2-aligned stages (`stage ∈ 0..3`):
* **Stage 0 (Leaves & constants):** `2 ^ (2 * r)` pairs `(j, v)` per side (`trueLeaf`, `falseLeaf`)
  querying edge existence `(g, j, v)` directly — requiring no search over `v` and no arity lookup —
  plus `false` and `true` constants.
* **Stage 1 (Dual CSA trees):** reverse-heap 4-to-2 carry-save trees over `2 ^ (2 * r)` leaves and
  word width `W = 2 * r + 1` for both `trueCount` (`side = 0`) and `falseCount` (`side = 1`).
* **Stage 2 (Dual `W`-bit ripple-carry adders):** resolves the carry-save pair into exact `W`-bit
  binary numerals for `trueCount` and `falseCount`.
* **Stage 3 (Uniform gate evaluator & selector):** computes `anyT` (`OR`), `anyF` (`AND`/`NOT`),
  `falseCount ≤ trueCount` (`MAJ`), and (for `q ≥ 2`) an MSB-to-LSB `q`-state residue automaton
  (`MOD_q`), then selects by `sourceKind C g ∈ 0..3` at `(step = W, gloc = 3)`.

The per-gate generator `blockGatePow` is parameterized once over `powR = 2 ^ r` using pure
polynomial arithmetic, so both `compileGates` and the linear-workspace certificate
`blockGatePow_inSpace` share a single definition without duplicating the compiler.

## Main definitions

* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC.ExtGateMode`, `.interp`, `.qPad`: extended gate mode
  (`MAJ` or `MOD_q`) and Stage-3 local-offset bit width.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC.blockGatePow`, `compileGates`, `compiledCircuit`:
  power-of-2-aligned 4-stage De Morgan compiler.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC.blockDepth`: multiplicative depth factor per source
  gate layer.

## Main results

* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC.code_compiledCircuit`: exact raw serialization of
  `compiledCircuit`.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC.eval_compiledCircuit`: exact semantic equivalence with
  `C.eval mode.interp` for `3 ≤ r`, `n + C.size ≤ 2 ^ r`, and `C.FanInAtMost (2 ^ r)`.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC.depth_compiledCircuit_le`: uniform depth bound
  `blockDepth mode r * C.depth` for `3 ≤ r` and `C.size ≤ 2 ^ r`.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC.blockGatePow_inSpace`: linear-workspace certificate for
  `blockGatePow`.
-/

public section

namespace Cslib.Circuits.Boolean.DLOGTIMEUniformNC

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.UniformTC
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### Part 1: Extended gate mode and power-of-2 block geometry -/

/-- Extended gate family supported by the uniform De Morgan compilers (`MAJ` or `MOD_q`). -/
inductive ExtGateMode where
  /-- Majority gates (`TCⁱ`). -/
  | maj
  /-- Modular counting gates (`ACⁱ[q]`). -/
  | mod (q : ℕ)
  deriving DecidableEq, Repr

/-- Boolean gate family associated with `ExtGateMode`. -/
@[expose] def ExtGateMode.gateFn : ExtGateMode → (m : ℕ) → BitString m → Bool
  | .maj => majority
  | .mod q => modGate q

/-- Extended unbounded interpretation associated with `ExtGateMode`. -/
@[expose] def ExtGateMode.interp (mode : ExtGateMode) :
    Interpretation Unbounded.extSignature Bool :=
  Unbounded.extInterpretation mode.gateFn

/-- Bit width of Stage-3 local gate index `gloc < 2 ^ mode.qPad`. -/
@[expose] def ExtGateMode.qPad : ExtGateMode → ℕ
  | .maj => 4
  | .mod q => Nat.size (8 * q * q + 16)

private theorem ExtGateMode.qPad_ge_four (mode : ExtGateMode) : 4 ≤ mode.qPad := by
  cases mode with
  | maj => exact le_rfl
  | mod q =>
    have h1 : 8 * q * q + 16 < 2 ^ Nat.size (8 * q * q + 16) := Nat.size_le.mp le_rfl
    have hpow : 2 ^ 4 < 2 ^ Nat.size (8 * q * q + 16) := by omega
    exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow)

private theorem ExtGateMode.mod_gloc_bound (q : ℕ) :
    8 + 4 * q * q < 2 ^ (ExtGateMode.mod q).qPad := by
  have h1 : 8 * q * q + 16 < 2 ^ Nat.size (8 * q * q + 16) := Nat.size_le.mp le_rfl
  dsimp only [ExtGateMode.qPad]
  nlinarith

/-- Per-stage gate stride as a cubic polynomial in `powR = 2 ^ r`:
`stagePow mode (2 ^ r) = 2 ^ (3 * r + 7 + mode.qPad)`. -/
@[expose] def stagePow (mode : ExtGateMode) (powR : ℕ) : ℕ :=
  powR * powR * powR * 2 ^ (7 + mode.qPad)

/-- Total gate count of the compiled De Morgan circuit (`2 ^ r * (4 * stagePow mode (2 ^ r))`). -/
@[expose] def totalGates (mode : ExtGateMode) (r : ℕ) : ℕ :=
  2 ^ r * (4 * stagePow mode (2 ^ r))

/-- Maps a source wire `v` to its compiled wire (`v` for inputs, Stage-3 output gate for source
gates), parameterized by `powR = 2 ^ r`. -/
@[expose] def mapWirePow (mode : ExtGateMode) (n r powR v : ℕ) : ℕ :=
  let stPow := stagePow mode powR
  if v < n then v
  else n + (v - n) * (4 * stPow) + (3 * stPow + ((2 * r + 1) * 2 ^ mode.qPad + 3))

private abbrev wordWidth (r : ℕ) : ℕ := 2 * r + 1
private abbrev stageShift (mode : ExtGateMode) (r : ℕ) : ℕ := 3 * r + 7 + mode.qPad

private def falseWire (base powR : ℕ) : ℕ := base + 2 * (powR * powR)
private def trueWire (base powR : ℕ) : ℕ := falseWire base powR + 1
private def leafWire (base powR side idx : ℕ) : ℕ := base + side * (powR * powR) + idx

private def stage1Wire (mode : ExtGateMode) (base powR k side bit gate : ℕ) : ℕ :=
  base + stagePow mode powR + (((k * 2 + side) * powR + bit) * 32 + gate)

private def stage2Wire (mode : ExtGateMode) (base powR bit side gate : ℕ) : ℕ :=
  base + 2 * stagePow mode powR + ((bit * 2 + side) * 16 + gate)

private def stage3Wire (mode : ExtGateMode) (base powR step gloc : ℕ) : ℕ :=
  base + 3 * stagePow mode powR + (step * 2 ^ mode.qPad + gloc)

private theorem two_pow_mul_self (r : ℕ) : 2 ^ r * 2 ^ r = 2 ^ (2 * r) := by
  rw [← pow_add, two_mul]

private theorem two_mul_two_pow_sq (r : ℕ) : 2 * (2 ^ r * 2 ^ r) = 2 ^ (2 * r + 1) := by
  rw [two_pow_mul_self, pow_succ']

private theorem stagePow_two_pow (mode : ExtGateMode) (r : ℕ) :
    stagePow mode (2 ^ r) = 2 ^ stageShift mode r := by
  dsimp only [stagePow, stageShift]
  rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega

private theorem wordWidth_lt_two_pow {r : ℕ} (hr : 3 ≤ r) : wordWidth r < 2 ^ r := by
  dsimp only [wordWidth]
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ']; omega

private theorem stage1_sub_lt (mode : ExtGateMode) (r : ℕ) {k side bit gate : ℕ}
    (hk : k < 2 ^ (2 * r)) (hside : side < 2) (hbit : bit < 2 ^ r) (hgate : gate < 32) :
    ((k * 2 + side) * 2 ^ r + bit) * 32 + gate < stagePow mode (2 ^ r) := by
  rw [stagePow_two_pow]
  have hks : k * 2 + side < 2 ^ (2 * r + 1) := by rw [pow_succ]; omega
  have hksb : (k * 2 + side) * 2 ^ r + bit < 2 ^ (3 * r + 1) := by
    have h1 := Nat.mul_le_mul_right (2 ^ r) hks
    rw [Nat.succ_mul, ← Nat.pow_add, show 2 * r + 1 + r = 3 * r + 1 by omega] at h1
    omega
  have h32 : ((k * 2 + side) * 2 ^ r + bit) * 32 + gate < 2 ^ (3 * r + 6) := by
    have h1 := Nat.mul_le_mul_right 32 hksb
    rw [Nat.succ_mul, show (32 : ℕ) = 2 ^ 5 by decide, ← Nat.pow_add,
      show 3 * r + 1 + 5 = 3 * r + 6 by omega] at h1
    omega
  have hle : 2 ^ (3 * r + 6) ≤ 2 ^ stageShift mode r :=
    Nat.pow_le_pow_right two_pos (by dsimp only [stageShift]; omega)
  omega

private theorem stage2_sub_lt (mode : ExtGateMode) (r : ℕ) {bit side gate : ℕ}
    (hbit : bit < 2 ^ r) (hside : side < 2) (hgate : gate < 16) :
    (bit * 2 + side) * 16 + gate < stagePow mode (2 ^ r) := by
  rw [stagePow_two_pow]
  have hbs : bit * 2 + side < 2 ^ (r + 1) := by rw [pow_succ]; omega
  have h16 : (bit * 2 + side) * 16 + gate < 2 ^ (r + 5) := by
    have h1 := Nat.mul_le_mul_right 16 hbs
    rw [Nat.succ_mul, show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add,
      show r + 1 + 4 = r + 5 by omega] at h1
    omega
  have hle : 2 ^ (r + 5) ≤ 2 ^ stageShift mode r :=
    Nat.pow_le_pow_right two_pos (by dsimp only [stageShift]; omega)
  omega

private theorem stage3_sub_lt (mode : ExtGateMode) (r : ℕ) {step gloc : ℕ}
    (hstep : step < 2 ^ r) (hgloc : gloc < 2 ^ mode.qPad) :
    step * 2 ^ mode.qPad + gloc < stagePow mode (2 ^ r) := by
  rw [stagePow_two_pow]
  have h1 := Nat.mul_le_mul_right (2 ^ mode.qPad) hstep
  rw [Nat.succ_mul, ← Nat.pow_add] at h1
  have hle : 2 ^ (r + mode.qPad) ≤ 2 ^ stageShift mode r :=
    Nat.pow_le_pow_right two_pos (by dsimp only [stageShift]; omega)
  omega

private theorem stage0_true_lt (mode : ExtGateMode) (r : ℕ) :
    2 ^ (2 * r + 1) + 1 < stagePow mode (2 ^ r) := by
  rw [stagePow_two_pow]
  have hle : 2 ^ (2 * r + 2) ≤ 2 ^ stageShift mode r :=
    Nat.pow_le_pow_right two_pos (by dsimp only [stageShift]; omega)
  have h2 : 2 ^ (2 * r + 2) = 2 * 2 ^ (2 * r + 1) := by rw [pow_succ']
  have hpos : 1 ≤ 2 ^ (2 * r + 1) := Nat.one_le_two_pow
  omega

private theorem stageOffset_add_lt_stride (mode : ExtGateMode) {r st sub : ℕ}
    (hst : st < 4) (hsub : sub < stagePow mode (2 ^ r)) :
    st * stagePow mode (2 ^ r) + sub < 4 * stagePow mode (2 ^ r) := by
  have h1 := Nat.mul_le_mul_right (stagePow mode (2 ^ r)) hst
  rw [Nat.succ_mul] at h1
  omega

private theorem mapWirePow_lt_block_base (mode : ExtGateMode) {n r g v : ℕ}
    (hr : 3 ≤ r) (hv : v < n + g) :
    mapWirePow mode n r (2 ^ r) v < n + g * (4 * stagePow mode (2 ^ r)) := by
  dsimp only [mapWirePow]
  split_ifs with hlt
  · omega
  · have hmul := Nat.mul_le_mul_right (4 * stagePow mode (2 ^ r)) (show v - n + 1 ≤ g by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hq4 : 16 ≤ 2 ^ mode.qPad := by
      simpa using Nat.pow_le_pow_right two_pos mode.qPad_ge_four
    have hout := stageOffset_add_lt_stride mode (st := 3) (by decide)
      (stage3_sub_lt mode r (wordWidth_lt_two_pow hr) (by omega : 3 < 2 ^ mode.qPad))
    dsimp only [wordWidth] at hout
    omega

/-! ### Part 2: Unified `powR`-parameterized 4-stage gate generator and compiled circuit -/

private def csaNodeWire (mode : ExtGateMode) (base powR side nodeIdx word bit : ℕ) : ℕ :=
  let p2 := powR * powR
  if nodeIdx < p2 then
    if word = 0 ∧ bit = 0 then leafWire base powR side nodeIdx else falseWire base powR
  else
    let k := nodeIdx - p2
    if word = 0 then stage1Wire mode base powR k side bit 24
    else if bit = 0 then falseWire base powR
    else stage1Wire mode base powR k side (bit - 1) 29

private def modPrevWire (mode : ExtGateMode) (base powR q step u : ℕ) : ℕ :=
  if step = 0 then
    if u = 0 then trueWire base powR else falseWire base powR
  else
    stage3Wire mode base powR (step - 1) (8 + 4 * (u * q + (q - 1)) + 3)

private def stage3ModGate (mode : ExtGateMode) (base r powR step gloc : ℕ) : Op × List ℕ :=
  match mode with
  | .mod (q' + 2) =>
    let q := q' + 2
    let bitW := stage2Wire (.mod q) base powR (wordWidth r - 1 - step) 0 9
    if gloc = 7 then (.not, [bitW])
    else if gloc < 8 + 4 * q * q then
      let rem := gloc - 8
      let su := rem / 4
      let c := rem % 4
      let s := su / q
      let u := su % q
      let gBase := stage3Wire (.mod q) base powR step (8 + 4 * su)
      let pW := modPrevWire (.mod q) base powR q step u
      if c = 0 then
        if (2 * u) % q = s then (.and, [pW, stage3Wire (.mod q) base powR step 7])
        else (.const false, [])
      else if c = 1 then
        if (2 * u + 1) % q = s then (.and, [pW, bitW])
        else (.const false, [])
      else if c = 2 then (.or, [gBase, gBase + 1])
      else
        let prevAcc := if u = 0 then falseWire base powR
          else stage3Wire (.mod q) base powR step (8 + 4 * (s * q + (u - 1)) + 3)
        (.or, [prevAcc, gBase + 2])
    else (.const false, [])
  | _ => (.const false, [])

private def stage3BodyGate (mode : ExtGateMode) (base r powR step gloc : ℕ) : Op × List ℕ :=
  if gloc = 0 then
    (.or, [stage2Wire mode base powR step 0 9,
      if step = 0 then falseWire base powR else stage3Wire mode base powR (step - 1) 0])
  else if gloc = 1 then
    (.or, [stage2Wire mode base powR step 1 9,
      if step = 0 then falseWire base powR else stage3Wire mode base powR (step - 1) 1])
  else if gloc = 2 then (.not, [stage2Wire mode base powR step 1 9])
  else if gloc = 3 then
    (.and, [stage2Wire mode base powR step 0 9, stage3Wire mode base powR step 2])
  else if gloc = 4 then
    (.or, [stage2Wire mode base powR step 0 9, stage3Wire mode base powR step 2])
  else if gloc = 5 then
    (.and, [stage3Wire mode base powR step 4,
      if step = 0 then trueWire base powR else stage3Wire mode base powR (step - 1) 6])
  else if gloc = 6 then
    (.or, [stage3Wire mode base powR step 3, stage3Wire mode base powR step 5])
  else stage3ModGate mode base r powR step gloc

private def stage3RowWGate (mode : ExtGateMode) (base r powR kind gloc : ℕ) : Op × List ℕ :=
  let W := wordWidth r
  if gloc = 0 then (.not, [stage3Wire mode base powR (W - 1) 0])
  else if gloc = 1 then (.not, [stage3Wire mode base powR (W - 1) 1])
  else if gloc = 2 then
    match mode with
    | .maj => (.or, [stage3Wire .maj base powR (W - 1) 6,
        stage3Wire .maj base powR (W - 1) 6])
    | .mod 0 => (.or, [stage3Wire (.mod 0) base powR (W - 1) 0,
        stage3Wire (.mod 0) base powR (W - 1) 0])
    | .mod 1 => (.const false, [])
    | .mod (q' + 2) => (.not, [stage3Wire (.mod (q' + 2)) base powR (W - 1)
        (8 + 4 * (q' + 1) + 3)])
  else if gloc = 3 then
    let selW :=
      if kind = 0 then stage3Wire mode base powR W 0
      else if kind = 1 then stage3Wire mode base powR W 1
      else if kind = 2 then stage3Wire mode base powR (W - 1) 0
      else stage3Wire mode base powR W 2
    (.and, [selW, selW])
  else (.const false, [])

private def stage3Gate (mode : ExtGateMode) (base r powR kind step gloc : ℕ) : Op × List ℕ :=
  if step < wordWidth r then stage3BodyGate mode base r powR step gloc
  else if step = wordWidth r then stage3RowWGate mode base r powR kind gloc
  else (.const false, [])

/-- Closed-form De Morgan gate at local offset `loc < 4 * stagePow mode powR` inside block `g`,
parameterized by `powR = 2 ^ r`, source gate kind `kind`, and Stage-0 edge bit `edge`. -/
def blockGatePow (mode : ExtGateMode) (n r powR g kind : ℕ) (edge : Bool) (loc : ℕ) :
    Op × List ℕ :=
  let p2 := powR * powR
  let stPow := stagePow mode powR
  let base := n + g * (4 * stPow)
  let st := loc / stPow
  let sub := loc % stPow
  if st = 0 then
    if sub < 2 * p2 then
      let side := sub / p2
      let v := sub % p2 % powR
      let mv := mapWirePow mode n r powR v
      if edge then
        if side = 0 then (.and, [mv, mv]) else (.not, [mv])
      else (.const false, [])
    else if sub = 2 * p2 + 1 then (.const true, [])
    else (.const false, [])
  else if st = 1 then
    let gate := sub % 32
    let q0 := sub / 32
    let bit := q0 % powR
    let q1 := q0 / powR
    let side := q1 % 2
    let k := q1 / 2
    if k < p2 - 1 ∧ bit < wordWidth r ∧ gate < 30 then
      if gate < 15 then
        fullAdderGate (stage1Wire mode base powR k side bit 0)
          (csaNodeWire mode base powR side (2 * k) 0 bit)
          (csaNodeWire mode base powR side (2 * k) 1 bit)
          (csaNodeWire mode base powR side (2 * k + 1) 0 bit) gate
      else
        fullAdderGate (stage1Wire mode base powR k side bit 15)
          (stage1Wire mode base powR k side bit 9)
          (if bit = 0 then falseWire base powR
            else stage1Wire mode base powR k side (bit - 1) 14)
          (csaNodeWire mode base powR side (2 * k + 1) 1 bit) (gate - 15)
    else (.const false, [])
  else if st = 2 then
    let gate := sub % 16
    let q0 := sub / 16
    let side := q0 % 2
    let bit := q0 / 2
    if bit < wordWidth r ∧ gate < 15 then
      let rootK := p2 - 2
      fullAdderGate (stage2Wire mode base powR bit side 0)
        (stage1Wire mode base powR rootK side bit 24)
        (if bit = 0 then falseWire base powR
          else stage1Wire mode base powR rootK side (bit - 1) 29)
        (if bit = 0 then falseWire base powR
          else stage2Wire mode base powR (bit - 1) side 14) gate
    else (.const false, [])
  else if st = 3 then
    stage3Gate mode base r powR kind (sub / 2 ^ mode.qPad) (sub % 2 ^ mode.qPad)
  else (.const false, [])

/-- Edge predicate of a source circuit `C`: `true` iff gate `g < C.size` reads wire `v` at slot `j`.
-/
@[expose] def sourceHasEdge {n : ℕ} (C : Circuit Unbounded.extSignature n 1) (g j v : ℕ) : Bool :=
  if hg : g < C.size then
    let line := C.program.lines ⟨g, hg⟩
    if hj : j < line.op.arity then
      decide ((line.wires ⟨j, hj⟩).toNat = v)
    else false
  else false

/-- Gate-kind code of a source circuit `C` (`0..3` for `g < C.size`, `0` for padded blocks). -/
@[expose] def sourceKind {n : ℕ} (C : Circuit Unbounded.extSignature n 1) (g : ℕ) : ℕ :=
  if hg : g < C.size then
    (TC0GateKind.ofExtOp (C.program.lines ⟨g, hg⟩).op).toNat
  else 0

/-- Complete compiled gate list of length `totalGates mode r`. -/
@[expose] def compileGates (mode : ExtGateMode) (n r : ℕ)
    (C : Circuit Unbounded.extSignature n 1) : List (Op × List ℕ) :=
  let powR := 2 ^ r
  let p2 := powR * powR
  let stPow := stagePow mode powR
  let stride := 4 * stPow
  (List.range (totalGates mode r)).map fun idx =>
    let g := idx / stride
    let loc := idx % stride
    let idx0 := loc % stPow % p2
    blockGatePow mode n r powR g (sourceKind C g)
      (sourceHasEdge C g (idx0 / powR) (idx0 % powR)) loc

private theorem length_compileGates (mode : ExtGateMode) (n r : ℕ)
    (C : Circuit Unbounded.extSignature n 1) :
    (compileGates mode n r C).length = totalGates mode r := by
  simp [compileGates]

private theorem getElem?_compileGates (mode : ExtGateMode) {n r g loc : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hg : g < 2 ^ r)
    (hloc : loc < 4 * stagePow mode (2 ^ r)) :
    (compileGates mode n r C)[g * (4 * stagePow mode (2 ^ r)) + loc]? =
      some (blockGatePow mode n r (2 ^ r) g (sourceKind C g)
        (sourceHasEdge C g (loc % stagePow mode (2 ^ r) % (2 ^ r * 2 ^ r) / 2 ^ r)
          (loc % stagePow mode (2 ^ r) % (2 ^ r * 2 ^ r) % 2 ^ r)) loc) := by
  have hlt : g * (4 * stagePow mode (2 ^ r)) + loc < totalGates mode r := by
    have h1 := Nat.mul_le_mul_right (4 * stagePow mode (2 ^ r)) hg
    rw [Nat.succ_mul] at h1
    dsimp only [totalGates]; omega
  simp only [compileGates, List.getElem?_map, List.getElem?_range hlt, Option.map_some,
    Nat.mul_add_div_of_lt _ hloc, Nat.mul_add_mod_of_lt hloc]

/-! ### Part 3: Well-formedness of `compileGates` and `compiledCircuit` -/

private abbrev GateWf (bound : ℕ) (g : Op × List ℕ) : Prop :=
  g.2.length = signature.Arity g.1 ∧ ∀ w ∈ g.2, w < bound

private theorem gateWf_const {bound : ℕ} {b : Bool} : GateWf bound (.const b, []) :=
  ⟨rfl, fun _ h => by cases h⟩

private theorem gateWf_not {bound a : ℕ} (ha : a < bound) : GateWf bound (.not, [a]) :=
  ⟨rfl, fun _ h => (List.mem_singleton.mp h) ▸ ha⟩

private theorem gateWf_bin {bound a b : ℕ} {op : Op} (hop : signature.Arity op = 2)
    (ha : a < bound) (hb : b < bound) : GateWf bound (op, [a, b]) :=
  ⟨hop.symm, fun _ h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> assumption⟩

private theorem falseWire_lt_stage1 (mode : ExtGateMode) (base r : ℕ) :
    falseWire base (2 ^ r) < base + stagePow mode (2 ^ r) := by
  dsimp only [falseWire]; rw [two_mul_two_pow_sq]
  have := stage0_true_lt mode r; omega

private theorem trueWire_lt_stage1 (mode : ExtGateMode) (base r : ℕ) :
    trueWire base (2 ^ r) < base + stagePow mode (2 ^ r) := by
  dsimp only [trueWire, falseWire]; rw [two_mul_two_pow_sq]
  have := stage0_true_lt mode r; omega

private theorem falseWire_lt_stage3 (mode : ExtGateMode) (base r step gloc : ℕ) :
    falseWire base (2 ^ r) < stage3Wire mode base (2 ^ r) step gloc := by
  dsimp only [stage3Wire]; have := falseWire_lt_stage1 mode base r; omega

private theorem trueWire_lt_stage3 (mode : ExtGateMode) (base r step gloc : ℕ) :
    trueWire base (2 ^ r) < stage3Wire mode base (2 ^ r) step gloc := by
  dsimp only [stage3Wire]; have := trueWire_lt_stage1 mode base r; omega

private theorem stage2Wire_lt_stage3 (mode : ExtGateMode) {base r b s g' step gloc : ℕ}
    (hb : b < 2 ^ r) (hs : s < 2) (hg' : g' < 16) :
    stage2Wire mode base (2 ^ r) b s g' < stage3Wire mode base (2 ^ r) step gloc := by
  dsimp only [stage2Wire, stage3Wire]
  have := stage2_sub_lt mode r hb hs hg'; omega

private theorem stage3Wire_lt_of_step_lt (mode : ExtGateMode) {base r s1 g1 step gloc : ℕ}
    (hs1 : s1 < step) (hg1 : g1 < 2 ^ mode.qPad) :
    stage3Wire mode base (2 ^ r) s1 g1 < stage3Wire mode base (2 ^ r) step gloc := by
  dsimp only [stage3Wire]
  have hmul := Nat.mul_le_mul_right (2 ^ mode.qPad) hs1
  rw [Nat.succ_mul] at hmul; omega

private theorem stage1Wire_add (mode : ExtGateMode) (base powR k side bit a b : ℕ) :
    stage1Wire mode base powR k side bit a + b = stage1Wire mode base powR k side bit (a + b) := by
  dsimp only [stage1Wire]; omega

private theorem stage2Wire_add (mode : ExtGateMode) (base powR bit side a b : ℕ) :
    stage2Wire mode base powR bit side a + b = stage2Wire mode base powR bit side (a + b) := by
  dsimp only [stage2Wire]; omega

private theorem stage3Wire_add (mode : ExtGateMode) (base powR step a b : ℕ) :
    stage3Wire mode base powR step a + b = stage3Wire mode base powR step (a + b) := by
  dsimp only [stage3Wire]; omega

private theorem stage3Wire_idx (mode : ExtGateMode) (n r g step gloc : ℕ) :
    n + (g * (4 * stagePow mode (2 ^ r)) + (3 * stagePow mode (2 ^ r) +
      (step * 2 ^ mode.qPad + gloc))) =
      stage3Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) step gloc := by
  dsimp only [stage3Wire]; omega

private theorem csaNodeWire_lt (mode : ExtGateMode) {base r side nodeIdx word bit k : ℕ}
    (hr : 3 ≤ r) (hside : side < 2) (hbit : bit < wordWidth r)
    (hnode : nodeIdx < 2 ^ (2 * r) + k) :
    csaNodeWire mode base (2 ^ r) side nodeIdx word bit <
      stage1Wire mode base (2 ^ r) k side bit 0 := by
  have hbit_r : bit < 2 ^ r := lt_trans hbit (wordWidth_lt_two_pow hr)
  have hfW := falseWire_lt_stage1 mode base r
  dsimp only [csaNodeWire]
  rw [two_pow_mul_self]
  by_cases hlt : nodeIdx < 2 ^ (2 * r)
  · rw [ite_eq_left hlt]
    by_cases hwb : word = 0 ∧ bit = 0
    · rw [ite_eq_left hwb]
      dsimp only [leafWire, stage1Wire]; rw [two_pow_mul_self]
      have h1 : side * 2 ^ (2 * r) + nodeIdx < 2 ^ (2 * r + 1) := by
        rw [pow_succ']; rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl <;> omega
      have := stage0_true_lt mode r; omega
    · rw [ite_eq_right hwb]; dsimp only [stage1Wire]; omega
  · rw [ite_eq_right hlt]
    have hm := Nat.mul_le_mul_right (2 ^ r)
      (show (nodeIdx - 2 ^ (2 * r)) * 2 + side + 1 ≤ k * 2 + side by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    by_cases hw : word = 0
    · rw [ite_eq_left hw]; dsimp only [stage1Wire]; omega
    · rw [ite_eq_right hw]
      by_cases hb : bit = 0
      · rw [ite_eq_left hb]; dsimp only [stage1Wire]; omega
      · rw [ite_eq_right hb]; dsimp only [stage1Wire]; omega

private theorem stage3ModGate_wf (mode : ExtGateMode) (base r step gloc : ℕ)
    (hr : 3 ≤ r) (hstep : step < wordWidth r) (hgl7 : 7 ≤ gloc) :
    GateWf (stage3Wire mode base (2 ^ r) step gloc)
      (stage3ModGate mode base r (2 ^ r) step gloc) := by
  cases mode with
  | maj => exact gateWf_const
  | mod q =>
    match q with
    | 0 | 1 => exact gateWf_const
    | q' + 2 =>
      dsimp only [stage3ModGate]
      set q := q' + 2
      have hW_lt : wordWidth r < 2 ^ r := wordWidth_lt_two_pow hr
      have h2_lt := stage2Wire_lt_stage3 (.mod q) (base := base) (r := r)
        (b := wordWidth r - 1 - step) (s := 0) (g' := 9) (step := step) (gloc := gloc)
        (by omega) (by decide) (by decide)
      by_cases h7 : gloc = 7
      · rw [ite_eq_left h7]
        exact gateWf_not h2_lt
      · rw [ite_eq_right h7]
        by_cases hqlt : gloc < 8 + 4 * q * q
        · rw [ite_eq_left hqlt]
          set rem := gloc - 8
          set su := rem / 4
          set c := rem % 4
          set s := su / q
          set u := su % q
          have hrem : gloc = 8 + 4 * su + c := by omega
          have hprev_lt : modPrevWire (.mod q) base (2 ^ r) q step u <
              stage3Wire (.mod q) base (2 ^ r) step gloc := by
            dsimp only [modPrevWire]
            split_ifs
            · exact trueWire_lt_stage3 (.mod q) base r step gloc
            · exact falseWire_lt_stage3 (.mod q) base r step gloc
            · have hu_lt : u < q := Nat.mod_lt su (by omega)
              have hmul := Nat.mul_le_mul_right q hu_lt
              rw [Nat.succ_mul] at hmul
              have hb := ExtGateMode.mod_gloc_bound q
              have h4q : 4 * (q * q) = 4 * q * q := by ring
              exact stage3Wire_lt_of_step_lt (.mod q) (by omega) (by omega)
          rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with hc | hc | hc | hc
          · simp only [hc, ↓reduceIte]
            split_ifs
            · exact gateWf_bin rfl hprev_lt (by dsimp only [stage3Wire]; omega)
            · exact gateWf_const
          · simp only [hc, Nat.one_ne_zero, ↓reduceIte]
            split_ifs
            · exact gateWf_bin rfl hprev_lt h2_lt
            · exact gateWf_const
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]
            exact gateWf_bin rfl (by dsimp only [stage3Wire]; omega)
              (by dsimp only [stage3Wire]; omega)
          · simp only [hc, Nat.reduceEqDiff, ↓reduceIte]
            refine gateWf_bin rfl ?_ (by dsimp only [stage3Wire]; omega)
            split_ifs
            · exact falseWire_lt_stage3 (.mod q) base r step gloc
            · have : s * q + u = su := Nat.div_add_mod' su q
              dsimp only [stage3Wire]
              omega
        · rw [ite_eq_right hqlt]
          exact gateWf_const

private theorem stage3Gate_wf (mode : ExtGateMode) (base r kind step gloc : ℕ) (hr : 3 ≤ r) :
    GateWf (stage3Wire mode base (2 ^ r) step gloc)
      (stage3Gate mode base r (2 ^ r) kind step gloc) := by
  have hW_lt : wordWidth r < 2 ^ r := wordWidth_lt_two_pow hr
  have hW_pos : 1 ≤ wordWidth r := by
    dsimp only [wordWidth]
    omega
  have hq4 : 16 ≤ 2 ^ mode.qPad := by
    simpa using Nat.pow_le_pow_right two_pos mode.qPad_ge_four
  dsimp only [stage3Gate]
  by_cases hstep : step < wordWidth r
  · rw [ite_eq_left hstep]
    dsimp only [stage3BodyGate]
    match gloc with
    | 0 | 1 =>
      simp only [Nat.one_ne_zero, ↓reduceIte]
      refine gateWf_bin rfl (stage2Wire_lt_stage3 mode (by omega) (by decide) (by decide)) ?_
      split_ifs
      · exact falseWire_lt_stage3 mode base r step _
      · exact stage3Wire_lt_of_step_lt mode (by omega) (by omega)
    | 2 =>
      exact gateWf_not (stage2Wire_lt_stage3 mode (by omega) (by decide) (by decide))
    | 3 | 4 =>
      simp only [Nat.reduceEqDiff, ↓reduceIte]
      exact gateWf_bin rfl (stage2Wire_lt_stage3 mode (by omega) (by decide) (by decide))
        (by dsimp only [stage3Wire]; omega)
    | 5 =>
      refine gateWf_bin rfl (by dsimp only [stage3Wire]; omega) ?_
      split_ifs
      · exact trueWire_lt_stage3 mode base r step _
      · exact stage3Wire_lt_of_step_lt mode (by omega) (by omega)
    | 6 =>
      exact gateWf_bin rfl (by dsimp only [stage3Wire]; omega) (by dsimp only [stage3Wire]; omega)
    | gloc' + 7 =>
      split_ifs <;> first
        | contradiction
        | omega
        | exact stage3ModGate_wf mode base r step (gloc' + 7) hr hstep (by omega)
  · rw [ite_eq_right hstep]
    by_cases hstepW : step = wordWidth r
    · subst hstepW
      rw [ite_eq_left rfl]
      dsimp only [stage3RowWGate]
      match gloc with
      | 0 | 1 =>
        simp only [Nat.one_ne_zero, ↓reduceIte]
        exact gateWf_not (stage3Wire_lt_of_step_lt mode (by omega) (by omega))
      | 2 =>
        cases mode with
        | maj =>
          exact gateWf_bin rfl (stage3Wire_lt_of_step_lt .maj (by omega) (by decide))
            (stage3Wire_lt_of_step_lt .maj (by omega) (by decide))
        | mod q =>
          match q with
          | 0 =>
            exact gateWf_bin rfl (stage3Wire_lt_of_step_lt (.mod 0) (by omega) (by decide))
              (stage3Wire_lt_of_step_lt (.mod 0) (by omega) (by decide))
          | 1 => exact gateWf_const
          | q' + 2 =>
            have hb := ExtGateMode.mod_gloc_bound (q' + 2)
            have h4q : 4 * (q' + 2) ≤ 4 * (q' + 2) * (q' + 2) := by
              rw [Nat.mul_assoc]
              exact Nat.mul_le_mul_left 4 (Nat.le_mul_self _)
            exact gateWf_not (stage3Wire_lt_of_step_lt (.mod (q' + 2)) (by omega) (by omega))
      | 3 =>
        have hlt3 {k : ℕ} (hk : k < 3) :
            stage3Wire mode base (2 ^ r) (wordWidth r) k <
              stage3Wire mode base (2 ^ r) (wordWidth r) 3 := by
          dsimp only [stage3Wire]
          omega
        refine gateWf_bin rfl ?_ ?_ <;>
          split_ifs <;> first
            | exact hlt3 (by decide)
            | exact stage3Wire_lt_of_step_lt mode (by omega) (by omega)
      | gloc' + 4 =>
        split_ifs <;> first | contradiction | omega | exact gateWf_const
    · rw [ite_eq_right hstepW]
      exact gateWf_const

private theorem blockGatePow_wf (mode : ExtGateMode) {n r g kind loc : ℕ} {edge : Bool}
    (hr : 3 ≤ r)
    (hEdge : edge = true → loc % stagePow mode (2 ^ r) % (2 ^ r * 2 ^ r) % 2 ^ r < n + g) :
    GateWf (n + g * (4 * stagePow mode (2 ^ r)) + loc)
      (blockGatePow mode n r (2 ^ r) g kind edge loc) := by
  dsimp only [blockGatePow]
  set base := n + g * (4 * stagePow mode (2 ^ r))
  set stPow := stagePow mode (2 ^ r)
  set sub := loc % stPow
  have hW_lt : wordWidth r < 2 ^ r := wordWidth_lt_two_pow hr
  have hfW_lt := falseWire_lt_stage1 mode base r
  generalize hst : loc / stPow = st
  have hloc_eq : loc = st * stPow + sub := by
    rw [← hst]
    exact (Nat.div_add_mod' loc stPow).symm
  match st with
  | 0 =>
    simp only [↓reduceIte]
    split_ifs with hsub0 hedge hside0
    · have hmw := (mapWirePow_lt_block_base mode hr (hEdge hedge)).trans_le
        (Nat.le_add_right _ loc)
      exact gateWf_bin rfl hmw hmw
    · exact gateWf_not ((mapWirePow_lt_block_base mode hr (hEdge hedge)).trans_le
        (Nat.le_add_right _ loc))
    all_goals exact gateWf_const
  | 1 =>
    simp only [Nat.one_ne_zero, ↓reduceIte]
    set gate := sub % 32
    set bit := sub / 32 % 2 ^ r
    set side := sub / 32 / 2 ^ r % 2
    set k := sub / 32 / 2 ^ r / 2
    have hsub_eq : sub = ((k * 2 + side) * 2 ^ r + bit) * 32 + gate := by
      dsimp only [gate, bit, side, k]
      rw [Nat.div_add_mod', Nat.div_add_mod', Nat.div_add_mod']
    by_cases hcond : k < 2 ^ r * 2 ^ r - 1 ∧ bit < wordWidth r ∧ gate < 30
    · rw [ite_eq_left hcond]
      rw [two_pow_mul_self] at hcond
      have hbase1 : base + loc = stage1Wire mode base (2 ^ r) k side bit 0 + gate := by
        dsimp only [stage1Wire, base, stPow] at hloc_eq ⊢
        rw [hloc_eq, hsub_eq]
        omega
      by_cases hfa : gate < 15
      · rw [ite_eq_left hfa, hbase1]
        exact fullAdderGate_wf
          (csaNodeWire_lt mode hr (Nat.mod_lt _ (by decide)) hcond.2.1 (by omega))
          (csaNodeWire_lt mode hr (Nat.mod_lt _ (by decide)) hcond.2.1 (by omega))
          (csaNodeWire_lt mode hr (Nat.mod_lt _ (by decide)) hcond.2.1 (by omega))
      · rw [ite_eq_right hfa,
          show base + loc = stage1Wire mode base (2 ^ r) k side bit 15 + (gate - 15) by
            dsimp only [stage1Wire] at hbase1 ⊢
            omega]
        refine fullAdderGate_wf (by dsimp only [stage1Wire]; omega) ?_ ?_
        · split_ifs
          all_goals dsimp only [stage1Wire]
          all_goals omega
        · refine (csaNodeWire_lt mode hr (k := k) (side := side) (bit := bit)
              (Nat.mod_lt _ (by decide)) hcond.2.1 (by omega)).trans ?_
          rw [← Nat.zero_add 15, ← stage1Wire_add]
          exact Nat.lt_add_of_pos_right (by decide)
    · rw [ite_eq_right hcond]
      exact gateWf_const
  | 2 =>
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    set gate := sub % 16
    set side := sub / 16 % 2
    set bit := sub / 16 / 2
    have hsub_eq : sub = (bit * 2 + side) * 16 + gate := by
      dsimp only [gate, side, bit]
      rw [Nat.div_add_mod', Nat.div_add_mod']
    by_cases hcond : bit < wordWidth r ∧ gate < 15
    · rw [ite_eq_left hcond,
        show base + loc = stage2Wire mode base (2 ^ r) bit side 0 + gate by
          dsimp only [stage2Wire, base, stPow] at hloc_eq ⊢
          rw [hloc_eq, hsub_eq]
          omega]
      have h1_lt {k' b' g' : ℕ} (hk' : k' < 2 ^ (2 * r)) (hb' : b' < 2 ^ r) (hg' : g' < 32) :
          stage1Wire mode base (2 ^ r) k' side b' g' < stage2Wire mode base (2 ^ r) bit side 0 := by
        have := stage1_sub_lt mode r hk' (Nat.mod_lt (sub / 16) (by decide)) hb' hg'
        dsimp only [stage1Wire, stage2Wire, side]
        omega
      have hP2 := Nat.pow_le_pow_right two_pos (show 1 ≤ 2 * r by omega)
      rw [two_pow_mul_self]
      refine fullAdderGate_wf (h1_lt (by omega) (by omega) (by decide)) ?_ ?_
      · split_ifs
        · dsimp only [stage2Wire]
          omega
        · exact h1_lt (by omega) (by omega) (by decide)
      · split_ifs
        all_goals dsimp only [stage2Wire]
        all_goals omega
    · rw [ite_eq_right hcond]
      exact gateWf_const
  | 3 =>
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    have h3eq : base + loc =
        stage3Wire mode base (2 ^ r) (sub / 2 ^ mode.qPad) (sub % 2 ^ mode.qPad) := by
      dsimp only [stage3Wire]
      rw [hloc_eq, Nat.div_add_mod' sub (2 ^ mode.qPad)]
      omega
    rw [h3eq]
    exact stage3Gate_wf mode base r kind (sub / 2 ^ mode.qPad) (sub % 2 ^ mode.qPad) hr
  | st' + 4 =>
    split_ifs <;> first | contradiction | omega | exact gateWf_const

private theorem isCodeFrom_compileGates (mode : ExtGateMode) {n r : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) :
    Program.IsCodeFrom signature n 0 (compileGates mode n r C) := by
  refine Program.isCodeFrom_of_getElem fun idx hidx => ?_
  rw [length_compileGates] at hidx
  set S := 4 * stagePow mode (2 ^ r)
  have hS : 0 < S := by
    rw [show S = 4 * 2 ^ stageShift mode r by rw [← stagePow_two_pow]]
    positivity
  have hg : idx / S < 2 ^ r := (Nat.div_lt_iff_lt_mul hS).mpr hidx
  have hidx_eq : idx = idx / S * S + idx % S := (Nat.div_add_mod' idx S).symm
  have hget := getElem?_compileGates mode C hg (Nat.mod_lt idx hS)
  rw [← hidx_eq, List.getElem?_eq_getElem (by rw [length_compileGates]; exact hidx),
    Option.some.injEq] at hget
  have hbound : n + 0 + idx = n + idx / S * S + idx % S := by omega
  rw [hget, hbound]
  refine blockGatePow_wf mode hr fun hv => ?_
  dsimp only [sourceHasEdge] at hv
  split_ifs at hv with hcg hja
  rw [decide_eq_true_eq] at hv
  rw [← hv]
  cases hw : (C.program.lines ⟨idx / S, hcg⟩).wires ⟨_, hja⟩ with
  | input i => rw [Wire.toNat_input]; exact lt_of_lt_of_le i.isLt (Nat.le_add_right n _)
  | gate g' =>
    rw [Wire.toNat_gate]
    have hlt := Program.lt_of_lines_wires_eq_gate C.program ⟨idx / S, hcg⟩ ⟨_, hja⟩ g' hw
    exact Nat.add_lt_add_left hlt n

private theorem isSome_ofCode_compiled (mode : ExtGateMode) {n r : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hC_sz : C.size ≤ 2 ^ r) :
    (Circuit.ofCode n 1 (compileGates mode n r C,
      [mapWirePow mode n r (2 ^ r) (C.outputs 0).toNat]) :
        Option (Circuit signature n 1)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨isCodeFrom_compileGates mode C hr, rfl, fun i hi => ?_⟩
  simp only [List.mem_singleton] at hi
  subst hi
  rw [length_compileGates]
  exact mapWirePow_lt_block_base mode hr
    ((C.outputs 0).toNat_lt.trans_le (Nat.add_le_add_left hC_sz n))

/-- The compiled power-of-2-aligned fan-in-2 De Morgan circuit for `C`. -/
def compiledCircuit (mode : ExtGateMode) {n r : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hC_sz : C.size ≤ 2 ^ r) :
    Circuit signature n 1 :=
  (Circuit.ofCode n 1 (compileGates mode n r C,
    [mapWirePow mode n r (2 ^ r) (C.outputs 0).toNat])).get
    (isSome_ofCode_compiled mode C hr hC_sz)

/-- Exact raw code `(compileGates, [mapWirePow ...])` of `compiledCircuit`. -/
theorem code_compiledCircuit (mode : ExtGateMode) {n r : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hC_sz : C.size ≤ 2 ^ r) :
    (compiledCircuit mode C hr hC_sz).code =
      (compileGates mode n r C, [mapWirePow mode n r (2 ^ r) (C.outputs 0).toNat]) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

private theorem outputs_compiledCircuit (mode : ExtGateMode) {n r : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hC_sz : C.size ≤ 2 ^ r) :
    ((compiledCircuit mode C hr hC_sz).outputs 0).toNat =
      mapWirePow mode n r (2 ^ r) (C.outputs 0).toNat := by
  have h := congrArg Prod.snd (code_compiledCircuit mode C hr hC_sz)
  simp only [Circuit.code, List.ofFn_succ, List.ofFn_zero, Fin.isValue, List.cons.injEq,
    and_true] at h
  exact h

/-! ### Part 4: Stage getter helpers -/

private theorem blockGate_stage0_false (mode : ExtGateMode) (n r g kind : ℕ) (edge : Bool) :
    blockGatePow mode n r (2 ^ r) g kind edge (2 ^ (2 * r + 1)) = (.const false, []) := by
  have hlt := stage0_true_lt mode r
  dsimp only [blockGatePow]
  rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), two_mul_two_pow_sq]
  simp only [↓reduceIte, lt_self_iff_false, show 2 ^ (2 * r + 1) ≠ 2 ^ (2 * r + 1) + 1 by omega]

private theorem blockGate_stage0_true (mode : ExtGateMode) (n r g kind : ℕ) (edge : Bool) :
    blockGatePow mode n r (2 ^ r) g kind edge (2 ^ (2 * r + 1) + 1) = (.const true, []) := by
  have hlt := stage0_true_lt mode r
  dsimp only [blockGatePow]
  rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, two_mul_two_pow_sq]
  simp only [↓reduceIte, show ¬ 2 ^ (2 * r + 1) + 1 < 2 ^ (2 * r + 1) by omega]

private theorem getElem?_compiled_stage0_leaf (mode : ExtGateMode) {n r g side j v : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hg : g < 2 ^ r)
    (hside : side < 2) (hj : j < 2 ^ r) (hv : v < 2 ^ r) :
    (compileGates mode n r C)[g * (4 * stagePow mode (2 ^ r)) +
        (side * 2 ^ (2 * r) + (j * 2 ^ r + v))]? =
      some (if sourceHasEdge C g j v then
          if side = 0 then (.and, [mapWirePow mode n r (2 ^ r) v, mapWirePow mode n r (2 ^ r) v])
          else (.not, [mapWirePow mode n r (2 ^ r) v])
        else (.const false, [])) := by
  have hidx : j * 2 ^ r + v < 2 ^ (2 * r) := by
    have h1 := Nat.mul_le_mul_right (2 ^ r) hj
    rw [Nat.succ_mul, ← Nat.pow_add, show r + r = 2 * r by omega] at h1; omega
  have hsub : side * 2 ^ (2 * r) + (j * 2 ^ r + v) < 2 ^ (2 * r + 1) := by
    rw [pow_succ']; rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl <;> omega
  have hsh : side * 2 ^ (2 * r) + (j * 2 ^ r + v) < stagePow mode (2 ^ r) := by
    have := stage0_true_lt mode r; omega
  have hloc : side * 2 ^ (2 * r) + (j * 2 ^ r + v) < 4 * stagePow mode (2 ^ r) := by omega
  have hget := getElem?_compileGates mode C hg hloc
  rw [Nat.mod_eq_of_lt hsh, two_pow_mul_self, Nat.mul_add_mod_of_lt hidx,
    Nat.mul_add_div_of_lt _ hv, Nat.mul_add_mod_of_lt hv] at hget
  rw [hget]; congr 1
  dsimp only [blockGatePow]
  rw [Nat.div_eq_of_lt hsh, Nat.mod_eq_of_lt hsh, two_pow_mul_self, ← pow_succ']
  simp only [↓reduceIte, hsub, Nat.mul_add_div_of_lt _ hidx, Nat.mul_add_mod_of_lt hidx,
    Nat.mul_add_mod_of_lt hv]

private theorem getElem?_compiled_stage1_fa0 (mode : ExtGateMode) {n r g k side j : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    (hk : k < 2 ^ (2 * r) - 1) (hside : side < 2) (hj : j < wordWidth r) :
    let base := n + g * (4 * stagePow mode (2 ^ r))
    ∀ off < 15, (compileGates mode n r C)[stage1Wire mode base (2 ^ r) k side j 0 - n + off]? =
      some (fullAdderGate (stage1Wire mode base (2 ^ r) k side j 0)
        (csaNodeWire mode base (2 ^ r) side (2 * k) 0 j)
        (csaNodeWire mode base (2 ^ r) side (2 * k) 1 j)
        (csaNodeWire mode base (2 ^ r) side (2 * k + 1) 0 j) off) := by
  intro base off hoff
  have hj_r : j < 2 ^ r := lt_trans hj (wordWidth_lt_two_pow hr)
  have hsub := stage1_sub_lt mode r (k := k) (side := side) (bit := j) (gate := off)
    (by omega) hside hj_r (by omega)
  have hget := getElem?_compileGates mode C hg
    (stageOffset_add_lt_stride mode (st := 1) (by decide) hsub)
  have hidx : stage1Wire mode base (2 ^ r) k side j 0 - n + off =
      g * (4 * stagePow mode (2 ^ r)) +
        (1 * stagePow mode (2 ^ r) + (((k * 2 + side) * 2 ^ r + j) * 32 + off)) := by
    dsimp only [stage1Wire, base]
    omega
  rw [hidx, hget]
  congr 1
  dsimp only [blockGatePow]
  rw [Nat.mul_add_div_of_lt _ hsub, Nat.mul_add_mod_of_lt hsub,
    Nat.mul_add_mod_of_lt (by omega : off < 32), Nat.mul_add_div_of_lt _ (by omega : off < 32),
    Nat.mul_add_mod_of_lt hj_r, Nat.mul_add_div_of_lt _ hj_r,
    Nat.mul_add_mod_of_lt hside, Nat.mul_add_div_of_lt _ hside, two_pow_mul_self]
  simp only [Nat.one_ne_zero, ↓reduceIte, hk, hj, show off < 30 by omega, hoff, and_self]
  rfl

private theorem getElem?_compiled_stage1_fa1 (mode : ExtGateMode) {n r g k side j : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    (hk : k < 2 ^ (2 * r) - 1) (hside : side < 2) (hj : j < wordWidth r) :
    let base := n + g * (4 * stagePow mode (2 ^ r))
    ∀ off < 15, (compileGates mode n r C)[stage1Wire mode base (2 ^ r) k side j 15 - n + off]? =
      some (fullAdderGate (stage1Wire mode base (2 ^ r) k side j 15)
        (stage1Wire mode base (2 ^ r) k side j 9)
        (if j = 0 then falseWire base (2 ^ r) else stage1Wire mode base (2 ^ r) k side (j - 1) 14)
        (csaNodeWire mode base (2 ^ r) side (2 * k + 1) 1 j) off) := by
  intro base off hoff
  have hj_r : j < 2 ^ r := lt_trans hj (wordWidth_lt_two_pow hr)
  have hsub := stage1_sub_lt mode r (k := k) (side := side) (bit := j) (gate := 15 + off)
    (by omega) hside hj_r (by omega)
  have hget := getElem?_compileGates mode C hg
    (stageOffset_add_lt_stride mode (st := 1) (by decide) hsub)
  have hidx : stage1Wire mode base (2 ^ r) k side j 15 - n + off =
      g * (4 * stagePow mode (2 ^ r)) +
        (1 * stagePow mode (2 ^ r) + (((k * 2 + side) * 2 ^ r + j) * 32 + (15 + off))) := by
    dsimp only [stage1Wire, base]
    omega
  rw [hidx, hget]
  congr 1
  dsimp only [blockGatePow]
  rw [Nat.mul_add_div_of_lt _ hsub, Nat.mul_add_mod_of_lt hsub,
    Nat.mul_add_mod_of_lt (by omega : 15 + off < 32),
    Nat.mul_add_div_of_lt _ (by omega : 15 + off < 32),
    Nat.mul_add_mod_of_lt hj_r, Nat.mul_add_div_of_lt _ hj_r,
    Nat.mul_add_mod_of_lt hside, Nat.mul_add_div_of_lt _ hside, two_pow_mul_self]
  simp only [Nat.one_ne_zero, ↓reduceIte, hk, hj, show 15 + off < 30 by omega,
    show ¬ 15 + off < 15 by omega, and_self, Nat.add_sub_cancel_left]
  rfl

private theorem getElem?_compiled_stage2_fa (mode : ExtGateMode) {n r g side k : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    (hside : side < 2) (hk : k < wordWidth r) :
    let base := n + g * (4 * stagePow mode (2 ^ r))
    ∀ off < 15, (compileGates mode n r C)[stage2Wire mode base (2 ^ r) k side 0 - n + off]? =
      some (fullAdderGate (stage2Wire mode base (2 ^ r) k side 0)
        (stage1Wire mode base (2 ^ r) (2 ^ (2 * r) - 2) side k 24)
        (if k = 0 then falseWire base (2 ^ r)
          else stage1Wire mode base (2 ^ r) (2 ^ (2 * r) - 2) side (k - 1) 29)
        (if k = 0 then falseWire base (2 ^ r)
          else stage2Wire mode base (2 ^ r) (k - 1) side 14) off) := by
  intro base off hoff
  have hk_r : k < 2 ^ r := lt_trans hk (wordWidth_lt_two_pow hr)
  have hsub := stage2_sub_lt mode r (bit := k) (side := side) (gate := off) hk_r hside (by omega)
  have hget := getElem?_compileGates mode C hg
    (stageOffset_add_lt_stride mode (st := 2) (by decide) hsub)
  have hidx : stage2Wire mode base (2 ^ r) k side 0 - n + off =
      g * (4 * stagePow mode (2 ^ r)) +
        (2 * stagePow mode (2 ^ r) + ((k * 2 + side) * 16 + off)) := by
    dsimp only [stage2Wire, base]
    omega
  rw [hidx, hget]
  congr 1
  dsimp only [blockGatePow]
  rw [Nat.mul_add_div_of_lt _ hsub, Nat.mul_add_mod_of_lt hsub,
    Nat.mul_add_mod_of_lt (by omega : off < 16), Nat.mul_add_div_of_lt _ (by omega : off < 16),
    Nat.mul_add_mod_of_lt hside, Nat.mul_add_div_of_lt _ hside, two_pow_mul_self]
  simp only [Nat.reduceEqDiff, ↓reduceIte, hk, hoff, and_self]
  rfl

private theorem getElem?_compiled_stage3 (mode : ExtGateMode) {n r g step gloc : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hg : g < 2 ^ r)
    (hs : step < 2 ^ r) (hg3 : gloc < 2 ^ mode.qPad) :
    (compileGates mode n r C)[g * (4 * stagePow mode (2 ^ r)) +
        (3 * stagePow mode (2 ^ r) + (step * 2 ^ mode.qPad + gloc))]? =
      some (stage3Gate mode (n + g * (4 * stagePow mode (2 ^ r))) r (2 ^ r)
        (sourceKind C g) step gloc) := by
  have hsub := stage3_sub_lt mode r hs hg3
  have hget := getElem?_compileGates mode C hg
    (stageOffset_add_lt_stride mode (st := 3) (by decide) hsub)
  rw [hget]; congr 1
  dsimp only [blockGatePow]
  rw [Nat.mul_add_div_of_lt _ hsub, Nat.mul_add_mod_of_lt hsub,
    Nat.mul_add_div_of_lt _ hg3, Nat.mul_add_mod_of_lt hg3]
  simp only [Nat.reduceEqDiff, ↓reduceIte]

private theorem getElem?_compiled_stage3_body (mode : ExtGateMode) {n r g step gloc : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    (hstep : step < wordWidth r) (hg3 : gloc < 2 ^ mode.qPad) :
    (compileGates mode n r C)[g * (4 * stagePow mode (2 ^ r)) +
        (3 * stagePow mode (2 ^ r) + (step * 2 ^ mode.qPad + gloc))]? =
      some (stage3BodyGate mode (n + g * (4 * stagePow mode (2 ^ r))) r (2 ^ r) step gloc) := by
  have h := getElem?_compiled_stage3 mode C hg (hstep.trans (wordWidth_lt_two_pow hr)) hg3
  dsimp only [stage3Gate] at h
  rwa [ite_eq_left hstep] at h

private theorem getElem?_compiled_stage3_rowW (mode : ExtGateMode) {n r g gloc : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    (hg3 : gloc < 2 ^ mode.qPad) :
    (compileGates mode n r C)[g * (4 * stagePow mode (2 ^ r)) +
        (3 * stagePow mode (2 ^ r) + (wordWidth r * 2 ^ mode.qPad + gloc))]? =
      some (stage3RowWGate mode (n + g * (4 * stagePow mode (2 ^ r))) r (2 ^ r)
        (sourceKind C g) gloc) := by
  have h := getElem?_compiled_stage3 mode C hg (wordWidth_lt_two_pow hr) hg3
  dsimp only [stage3Gate] at h
  rwa [ite_eq_right (lt_irrefl _), ite_eq_left rfl] at h

private def modSubGate (mode : ExtGateMode) (base powR r q t s u su : ℕ) : ℕ → Op × List ℕ
  | 0 => if (2 * u) % q = s then
      (.and, [modPrevWire mode base powR q t u, stage3Wire mode base powR t 7])
    else (.const false, [])
  | 1 => if (2 * u + 1) % q = s then
      (.and, [modPrevWire mode base powR q t u,
        stage2Wire mode base powR (wordWidth r - 1 - t) 0 9])
    else (.const false, [])
  | 2 => (.or, [stage3Wire mode base powR t (8 + 4 * su),
      stage3Wire mode base powR t (8 + 4 * su) + 1])
  | _ => (.or, [if u = 0 then falseWire base powR
      else stage3Wire mode base powR t (8 + 4 * (s * q + (u - 1)) + 3),
      stage3Wire mode base powR t (8 + 4 * su) + 2])

private theorem getElem?_compiled_stage3_mod_sub {mode : ExtGateMode} {q' n r g t s u : ℕ}
    (hmode : mode = .mod (q' + 2)) (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hg : g < 2 ^ r) (ht : t < wordWidth r) (hs : s < q' + 2) (hu : u < q' + 2)
    (c : ℕ) (hc : c < 4) :
    (compileGates mode n r C)[g * (4 * stagePow mode (2 ^ r)) +
        (3 * stagePow mode (2 ^ r) + (t * 2 ^ mode.qPad + (8 + 4 * (s * (q' + 2) + u) + c)))]? =
      some (modSubGate mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) r (q' + 2) t s u
        (s * (q' + 2) + u) c) := by
  subst hmode
  set su := s * (q' + 2) + u
  have hqb := ExtGateMode.mod_gloc_bound (q' + 2)
  have hmul := Nat.mul_le_mul_right (q' + 2) hs
  rw [Nat.succ_mul] at hmul
  have h4q : 4 * ((q' + 2) * (q' + 2)) = 4 * (q' + 2) * (q' + 2) := by ring
  have h := getElem?_compiled_stage3_body (.mod (q' + 2)) (gloc := 8 + 4 * su + c) C hr hg ht
    (by omega)
  rw [h]
  congr 1
  dsimp only [stage3BodyGate, stage3ModGate]
  have hgl_lt : 8 + 4 * su + c < 8 + 4 * (q' + 2) * (q' + 2) := by
    dsimp only [su] at h4q hmul ⊢
    omega
  simp only [show 8 + 4 * su + c ≠ 0 by omega, show 8 + 4 * su + c ≠ 1 by omega,
    show 8 + 4 * su + c ≠ 2 by omega, show 8 + 4 * su + c ≠ 3 by omega,
    show 8 + 4 * su + c ≠ 4 by omega, show 8 + 4 * su + c ≠ 5 by omega,
    show 8 + 4 * su + c ≠ 6 by omega, show 8 + 4 * su + c ≠ 7 by omega, hgl_lt, ↓reduceIte]
  have hrem : 8 + 4 * su + c - 8 = su * 4 + c := by omega
  have hsu_div : su / (q' + 2) = s := Nat.mul_add_div_of_lt s hu
  have hsu_mod : su % (q' + 2) = u := Nat.mul_add_mod_of_lt hu
  dsimp only [modSubGate]
  rw [hrem, Nat.mul_add_div_of_lt su hc, Nat.mul_add_mod_of_lt hc, hsu_div, hsu_mod]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> rfl

private theorem extGateMode_cases (mode : ExtGateMode) :
    mode = .maj ∨ mode = .mod 0 ∨ mode = .mod 1 ∨ ∃ q', mode = .mod (q' + 2) := by
  cases mode with
  | maj => exact .inl rfl
  | mod q =>
    match q with
    | 0 => exact .inr (.inl rfl)
    | 1 => exact .inr (.inr (.inl rfl))
    | q' + 2 => exact .inr (.inr (.inr ⟨q', rfl⟩))

private theorem stage3RowWGate_two_maj {mode : ExtGateMode} (hmode : mode = .maj)
    (base r powR kind : ℕ) :
    stage3RowWGate mode base r powR kind 2 =
      (.or, [stage3Wire mode base powR (wordWidth r - 1) 6,
        stage3Wire mode base powR (wordWidth r - 1) 6]) := by subst hmode; rfl

private theorem stage3RowWGate_two_mod0 {mode : ExtGateMode} (hmode : mode = .mod 0)
    (base r powR kind : ℕ) :
    stage3RowWGate mode base r powR kind 2 =
      (.or, [stage3Wire mode base powR (wordWidth r - 1) 0,
        stage3Wire mode base powR (wordWidth r - 1) 0]) := by subst hmode; rfl

private theorem stage3RowWGate_two_mod1 {mode : ExtGateMode} (hmode : mode = .mod 1)
    (base r powR kind : ℕ) :
    stage3RowWGate mode base r powR kind 2 = (.const false, []) := by subst hmode; rfl

private theorem stage3RowWGate_two_mod_ge2 {mode : ExtGateMode} {q' : ℕ}
    (hmode : mode = .mod (q' + 2)) (base r powR kind : ℕ) :
    stage3RowWGate mode base r powR kind 2 =
      (.not, [stage3Wire mode base powR (wordWidth r - 1) (8 + 4 * (q' + 1) + 3)]) := by
  subst hmode; rfl

private theorem revHeapNode_step_spec {r lvl q : ℕ}
    (hlvl : lvl + 1 ≤ 2 * r) (hq : q < 2 ^ (2 * r - (lvl + 1))) :
    let node := revHeapNode (2 * r) (lvl + 1) q
    let k := node - 2 ^ (2 * r)
    2 ^ (2 * r) ≤ node ∧ k < 2 ^ (2 * r) - 1 ∧
      2 * k = revHeapNode (2 * r) lvl (2 * q) ∧
      2 * k + 1 = revHeapNode (2 * r) lvl (2 * q + 1) ∧
      2 * q + 1 < 2 ^ (2 * r - lvl) := by
  refine ⟨revHeapNode_succ_ge hlvl, revHeapNode_succ_sub_lt hlvl hq,
    two_mul_revHeapNode_succ_sub hlvl, ?_, ?_⟩
  · rw [two_mul_revHeapNode_succ_sub hlvl, revHeapNode_add_one]
  · rw [show 2 * r - lvl = 2 * r - (lvl + 1) + 1 by omega, pow_succ']; omega

/-! ### Part 5: Semantic correctness of `compiledCircuit` -/

private abbrev csaWordVal (mode : ExtGateMode) (tr : List Bool) (base r side nodeIdx word : ℕ) :
    ℕ :=
  traceWordVal tr (wordWidth r) (csaNodeWire mode base (2 ^ r) side nodeIdx word)

private theorem eval_compiled_falseWire (mode : ExtGateMode) {n r g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    {x : List Bool} (hx : x.length = n) :
    (evalCode interpretation false x (compileGates mode n r C)).getD
      (falseWire (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r)) false = false := by
  have hwfD : Program.IsCodeFrom signature x.length 0 (compileGates mode n r C) :=
    hx ▸ isCodeFrom_compileGates mode C hr
  have hS_lt : 2 ^ (2 * r + 1) < 4 * stagePow mode (2 ^ r) := by
    have := stage0_true_lt mode r; omega
  have hget := getElem?_compileGates mode C hg hS_lt
  rw [blockGate_stage0_false] at hget
  simpa only [hx, falseWire, two_mul_two_pow_sq, Nat.add_assoc] using getD_evalCode_const hwfD hget

private theorem eval_compiled_trueWire (mode : ExtGateMode) {n r g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    {x : List Bool} (hx : x.length = n) :
    (evalCode interpretation false x (compileGates mode n r C)).getD
      (trueWire (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r)) false = true := by
  have hwfD : Program.IsCodeFrom signature x.length 0 (compileGates mode n r C) :=
    hx ▸ isCodeFrom_compileGates mode C hr
  have hS_lt : 2 ^ (2 * r + 1) + 1 < 4 * stagePow mode (2 ^ r) := by
    have := stage0_true_lt mode r; omega
  have hget := getElem?_compileGates mode C hg hS_lt
  rw [blockGate_stage0_true] at hget
  simpa only [hx, trueWire, falseWire, two_mul_two_pow_sq, Nat.add_assoc] using
    getD_evalCode_const hwfD hget

private theorem stage3_ev_const {mode : ExtGateMode} {n r g step gloc : ℕ} {b : Bool}
    {C : Circuit Unbounded.extSignature n 1} {x : List Bool} (hr : 3 ≤ r) (hx : x.length = n)
    (hget : (compileGates mode n r C)[g * (4 * stagePow mode (2 ^ r)) +
      (3 * stagePow mode (2 ^ r) + (step * 2 ^ mode.qPad + gloc))]? = some (.const b, [])) :
    (evalCode interpretation false x (compileGates mode n r C)).getD
      (stage3Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) step gloc) false = b := by
  have hwfD : Program.IsCodeFrom signature x.length 0 (compileGates mode n r C) := by
    rw [hx]; exact isCodeFrom_compileGates mode C hr
  simpa only [hx, stage3Wire_idx] using getD_evalCode_const hwfD hget

private theorem stage3_ev_not {mode : ExtGateMode} {n r g step gloc a : ℕ}
    {C : Circuit Unbounded.extSignature n 1} {x : List Bool} (hr : 3 ≤ r) (hx : x.length = n)
    (hget : (compileGates mode n r C)[g * (4 * stagePow mode (2 ^ r)) +
      (3 * stagePow mode (2 ^ r) + (step * 2 ^ mode.qPad + gloc))]? = some (.not, [a])) :
    (evalCode interpretation false x (compileGates mode n r C)).getD
      (stage3Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) step gloc) false =
      !(evalCode interpretation false x (compileGates mode n r C)).getD a false := by
  have hwfD : Program.IsCodeFrom signature x.length 0 (compileGates mode n r C) := by
    rw [hx]; exact isCodeFrom_compileGates mode C hr
  simpa only [hx, stage3Wire_idx] using getD_evalCode_not hwfD hget

private theorem stage3_ev_and {mode : ExtGateMode} {n r g step gloc a b : ℕ}
    {C : Circuit Unbounded.extSignature n 1} {x : List Bool} (hr : 3 ≤ r) (hx : x.length = n)
    (hget : (compileGates mode n r C)[g * (4 * stagePow mode (2 ^ r)) +
      (3 * stagePow mode (2 ^ r) + (step * 2 ^ mode.qPad + gloc))]? = some (.and, [a, b])) :
    (evalCode interpretation false x (compileGates mode n r C)).getD
      (stage3Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) step gloc) false =
      ((evalCode interpretation false x (compileGates mode n r C)).getD a false &&
        (evalCode interpretation false x (compileGates mode n r C)).getD b false) := by
  have hwfD : Program.IsCodeFrom signature x.length 0 (compileGates mode n r C) := by
    rw [hx]; exact isCodeFrom_compileGates mode C hr
  simpa only [hx, stage3Wire_idx] using getD_evalCode_and hwfD hget

private theorem stage3_ev_or {mode : ExtGateMode} {n r g step gloc a b : ℕ}
    {C : Circuit Unbounded.extSignature n 1} {x : List Bool} (hr : 3 ≤ r) (hx : x.length = n)
    (hget : (compileGates mode n r C)[g * (4 * stagePow mode (2 ^ r)) +
      (3 * stagePow mode (2 ^ r) + (step * 2 ^ mode.qPad + gloc))]? = some (.or, [a, b])) :
    (evalCode interpretation false x (compileGates mode n r C)).getD
      (stage3Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) step gloc) false =
      ((evalCode interpretation false x (compileGates mode n r C)).getD a false ||
        (evalCode interpretation false x (compileGates mode n r C)).getD b false) := by
  have hwfD : Program.IsCodeFrom signature x.length 0 (compileGates mode n r C) := by
    rw [hx]; exact isCodeFrom_compileGates mode C hr
  simpa only [hx, stage3Wire_idx] using getD_evalCode_or hwfD hget

private theorem eval_block_stage1_csa (mode : ExtGateMode) {n r g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    {x : List Bool} (hx : x.length = n) (side : ℕ) (hside : side < 2) :
    let gs := compileGates mode n r C
    let tr := evalCode interpretation false x gs
    let base := n + g * (4 * stagePow mode (2 ^ r))
    let P := 2 ^ (2 * r)
    let W := wordWidth r
    let rootNode := P + (P - 2)
    (csaWordVal mode tr base r side rootNode 0 +
      csaWordVal mode tr base r side rootNode 1) % 2 ^ W =
      (∑ idx ∈ Finset.range P, (tr.getD (leafWire base (2 ^ r) side idx) false).toNat) % 2 ^ W := by
  intro gs tr base P W rootNode
  have hwfD : Program.IsCodeFrom signature x.length 0 gs := hx ▸ isCodeFrom_compileGates mode C hr
  have hfalse : tr.getD (falseWire base (2 ^ r)) false = false :=
    eval_compiled_falseWire mode C hr hg hx
  have hW_pos : 1 ≤ W := by
    dsimp only [W, wordWidth]
    omega
  have htree : ∀ lvl ≤ 2 * r, ∀ q < 2 ^ (2 * r - lvl),
      (csaWordVal mode tr base r side (revHeapNode (2 * r) lvl q) 0 +
        csaWordVal mode tr base r side (revHeapNode (2 * r) lvl q) 1) % 2 ^ W =
      (∑ idx ∈ Finset.Ico (q * 2 ^ lvl) ((q + 1) * 2 ^ lvl),
        (tr.getD (leafWire base (2 ^ r) side idx) false).toNat) % 2 ^ W := by
    intro lvl hlvl
    induction lvl with
    | zero =>
      intro q hq
      have hqP : q < 2 ^ (2 * r) := by simpa only [Nat.sub_zero] using hq
      rw [revHeapNode_zero, pow_zero, mul_one, mul_one, Nat.Ico_succ_singleton,
        Finset.sum_singleton]
      have hB : csaWordVal mode tr base r side q 1 = 0 :=
        traceWordVal_eq_zero fun _ _ => by
          simp only [csaNodeWire, two_pow_mul_self, hqP, one_ne_zero, false_and, ↓reduceIte, hfalse]
      have hA : csaWordVal mode tr base r side q 0 =
          (tr.getD (leafWire base (2 ^ r) side q) false).toNat := by
        rw [csaWordVal, traceWordVal_bit0 hW_pos fun b _ hb0 => by
          simp only [csaNodeWire, two_pow_mul_self, hqP, hb0, and_false, ↓reduceIte, hfalse]]
        simp only [csaNodeWire, two_pow_mul_self, hqP, true_and, ↓reduceIte]
      rw [hA, hB, Nat.add_zero]
    | succ lvl ih =>
      intro q hq
      set node := revHeapNode (2 * r) (lvl + 1) q
      set k := node - 2 ^ (2 * r)
      obtain ⟨hge, hk_lt, h2k, h2k1, hq2⟩ := revHeapNode_step_spec hlvl hq
      have hsum_eq : (csaWordVal mode tr base r side node 0 +
          csaWordVal mode tr base r side node 1) % 2 ^ W =
          ((csaWordVal mode tr base r side (2 * k) 0 + csaWordVal mode tr base r side (2 * k) 1) +
            (csaWordVal mode tr base r side (2 * k + 1) 0 +
              csaWordVal mode tr base r side (2 * k + 1) 1)) % 2 ^ W := by
        refine traceWordVal_csa42_mod
          (s1 := fun b => stage1Wire mode base (2 ^ r) k side b 9)
          (c1 := fun b => stage1Wire mode base (2 ^ r) k side b 14)
          (s2 := fun b => stage1Wire mode base (2 ^ r) k side b 24)
          (c2 := fun b => stage1Wire mode base (2 ^ r) k side b 29)
          (fun b hb => ?_) (fun b hb => ?_) (fun b _ => ?_) (fun b _ => ?_)
        · simpa only [stage1Wire_add, Nat.zero_add] using
            eval_fullAdderGate hwfD hx (baseA := stage1Wire mode base (2 ^ r) k side b 0)
              (by dsimp only [stage1Wire, base]; omega)
              (getElem?_compiled_stage1_fa0 mode C hr hg hk_lt hside hb)
        · have hfa := eval_fullAdderGate hwfD hx (baseA := stage1Wire mode base (2 ^ r) k side b 15)
            (by dsimp only [stage1Wire, base]; omega)
            (getElem?_compiled_stage1_fa1 mode C hr hg hk_lt hside hb)
          rw [stage1Wire_add, stage1Wire_add] at hfa
          dsimp only [base, tr] at hfa ⊢
          have hc1 : tr.getD (if b = 0 then falseWire base (2 ^ r)
              else stage1Wire mode base (2 ^ r) k side (b - 1) 14) false =
              if b = 0 then false
              else tr.getD (stage1Wire mode base (2 ^ r) k side (b - 1) 14) false := by
            split_ifs <;> [exact hfalse; rfl]
          dsimp only [base, tr] at hc1
          rwa [hc1] at hfa
        · have hge' : ¬ node < 2 ^ (2 * r) := Nat.not_lt.mpr hge
          simp only [csaNodeWire, two_pow_mul_self, hge', ↓reduceIte, k]
        · have hge' : ¬ node < 2 ^ (2 * r) := Nat.not_lt.mpr hge
          dsimp only [csaNodeWire]
          rw [two_pow_mul_self, ite_eq_right hge', ite_eq_right one_ne_zero]
          split_ifs <;> [exact hfalse; rfl]
      rw [hsum_eq, Nat.add_mod, h2k1, h2k, ih (by omega) (2 * q) (by omega),
        ih (by omega) (2 * q + 1) hq2, ← Nat.add_mod,
        show q * 2 ^ (lvl + 1) = 2 * q * 2 ^ lvl by rw [pow_succ']; ring,
        show (q + 1) * 2 ^ (lvl + 1) = (2 * q + 1 + 1) * 2 ^ lvl by rw [pow_succ']; ring,
        Finset.sum_Ico_consecutive _ (Nat.mul_le_mul_right _ (by omega))
          (Nat.mul_le_mul_right _ (by omega))]
  have htop := htree (2 * r) le_rfl 0 (by simp only [Nat.sub_self, pow_zero, Nat.one_pos])
  rwa [revHeapNode_top (by omega), Nat.zero_mul, Nat.zero_add, one_mul,
    Nat.Ico_zero_eq_range] at htop

private theorem eval_block_stage2_ripple (mode : ExtGateMode) {n r g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r)
    {x : List Bool} (hx : x.length = n) (side : ℕ) (hside : side < 2) :
    let gs := compileGates mode n r C
    let tr := evalCode interpretation false x gs
    let base := n + g * (4 * stagePow mode (2 ^ r))
    let P := 2 ^ (2 * r)
    let W := wordWidth r
    let sumBits : BitString W := fun b => tr.getD (stage2Wire mode base (2 ^ r) b.val side 9) false
    (BitString.equivFin W sumBits : ℕ) =
      ∑ idx ∈ Finset.range P, (tr.getD (leafWire base (2 ^ r) side idx) false).toNat := by
  intro gs tr base P W sumBits
  have hwfD : Program.IsCodeFrom signature x.length 0 gs := hx ▸ isCodeFrom_compileGates mode C hr
  have hfalse : tr.getD (falseWire base (2 ^ r)) false = false :=
    eval_compiled_falseWire mode C hr hg hx
  set rootK := 2 ^ (2 * r) - 2
  set rootNode := 2 ^ (2 * r) + (2 ^ (2 * r) - 2)
  let A : BitString W := fun b => tr.getD (stage1Wire mode base (2 ^ r) rootK side b.val 24) false
  let B : BitString W := fun b =>
    if b.val = 0 then false
    else tr.getD (stage1Wire mode base (2 ^ r) rootK side (b.val - 1) 29) false
  have hA_eq : (BitString.equivFin W A : ℕ) = csaWordVal mode tr base r side rootNode 0 := by
    dsimp only [csaWordVal, traceWordVal]
    congr 2
    funext b
    simp only [csaNodeWire, two_pow_mul_self, show ¬ rootNode < 2 ^ (2 * r) by omega,
      ↓reduceIte, A, rootNode, Nat.add_sub_cancel_left, rootK]
  have hB_eq : (BitString.equivFin W B : ℕ) = csaWordVal mode tr base r side rootNode 1 := by
    dsimp only [csaWordVal, traceWordVal]
    congr 2
    funext b
    dsimp only [csaNodeWire, B]
    rw [two_pow_mul_self, ite_eq_right (show ¬ rootNode < 2 ^ (2 * r) by omega),
      ite_eq_right one_ne_zero]
    simp only [rootNode, Nat.add_sub_cancel_left, rootK]
    split_ifs <;> [exact hfalse.symm; rfl]
  have hrip : ∀ k ≤ W,
      (BitString.equivFin W sumBits : ℕ) % 2 ^ k +
        (if k = 0 then 0
          else (tr.getD (stage2Wire mode base (2 ^ r) (k - 1) side 14) false).toNat) * 2 ^ k =
      (BitString.equivFin W A : ℕ) % 2 ^ k + (BitString.equivFin W B : ℕ) % 2 ^ k := by
    intro k hk
    induction k with
    | zero => simp only [pow_zero, Nat.mod_one, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    | succ k ih =>
      have hk_lt : k < W := by omega
      have hfa := eval_fullAdderGate hwfD hx (baseA := stage2Wire mode base (2 ^ r) k side 0)
        (by dsimp only [stage2Wire, base]; omega)
        (getElem?_compiled_stage2_fa mode C hr hg hside hk_lt)
      rw [stage2Wire_add, stage2Wire_add, Nat.zero_add, Nat.zero_add] at hfa
      have hb_eq : tr.getD (if k = 0 then falseWire base (2 ^ r)
          else stage1Wire mode base (2 ^ r) rootK side (k - 1) 29) false = B ⟨k, hk_lt⟩ := by
        dsimp only [B]
        split_ifs <;> [exact hfalse; rfl]
      set cin := if k = 0 then false
        else tr.getD (stage2Wire mode base (2 ^ r) (k - 1) side 14) false
      have hc_eq : tr.getD (if k = 0 then falseWire base (2 ^ r)
          else stage2Wire mode base (2 ^ r) (k - 1) side 14) false = cin := by
        dsimp only [cin]
        split_ifs <;> [exact hfalse; rfl]
      have hprev := ih (by omega)
      rw [show (if k = 0 then 0 else
          (tr.getD (stage2Wire mode base (2 ^ r) (k - 1) side 14) false).toNat) = cin.toNat by
        dsimp only [cin]
        split_ifs <;> rfl] at hprev
      have hmul := congrArg (· * 2 ^ k)
        (toNat_xor_add_two_mul_toNat_maj3 (A ⟨k, hk_lt⟩) (B ⟨k, hk_lt⟩) cin)
      dsimp only [base, tr, rootK] at hb_eq hc_eq hfa
      rw [Nat.mod_two_pow_succ_testBit _ k, Nat.mod_two_pow_succ_testBit _ k,
        Nat.mod_two_pow_succ_testBit _ k, BitString.testBit_equivFin sumBits ⟨k, hk_lt⟩,
        BitString.testBit_equivFin A ⟨k, hk_lt⟩, BitString.testBit_equivFin B ⟨k, hk_lt⟩,
        show sumBits ⟨k, hk_lt⟩ = tr.getD (stage2Wire mode base (2 ^ r) k side 9) false from rfl]
      dsimp only [base, tr]
      rw [hfa.1, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, hfa.2, hb_eq, hc_eq,
        pow_succ' 2 k]
      dsimp only [A, rootK, base, tr] at hmul ⊢
      linarith
  have hfin := hrip W le_rfl
  have hltS := (BitString.equivFin W sumBits).isLt
  rw [Nat.mod_eq_of_lt hltS, Nat.mod_eq_of_lt (BitString.equivFin W A).isLt,
    Nat.mod_eq_of_lt (BitString.equivFin W B).isLt] at hfin
  have hmod_sum : (BitString.equivFin W sumBits : ℕ) % 2 ^ W =
      ((BitString.equivFin W A : ℕ) + (BitString.equivFin W B : ℕ)) % 2 ^ W := by
    rw [← hfin, Nat.add_mul_mod_self_right]
  rw [Nat.mod_eq_of_lt hltS, hA_eq, hB_eq,
    eval_block_stage1_csa mode C hr hg hx side hside] at hmod_sum
  have hsum_lt :
      (∑ idx ∈ Finset.range P, (tr.getD (leafWire base (2 ^ r) side idx) false).toNat) < 2 ^ W := by
    have hle :
        (∑ idx ∈ Finset.range P, (tr.getD (leafWire base (2 ^ r) side idx) false).toNat) ≤ P :=
      (Finset.sum_le_sum fun _ _ => Bool.toNat_le _).trans_eq (by simp)
    have hPW : P < 2 ^ W := by
      dsimp only [P, W, wordWidth]
      rw [pow_succ']
      have := Nat.two_pow_pos (2 * r)
      omega
    omega
  rwa [Nat.mod_eq_of_lt hsum_lt] at hmod_sum

private theorem eval_block_stage0_counts (mode : ExtGateMode) {n r g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hC_sz : n + C.size ≤ 2 ^ r) (hC_fi : C.FanInAtMost (2 ^ r))
    (hg : g < C.size) {x : List Bool} (hx : x.length = n) :
    let gs := compileGates mode n r C
    let tr := evalCode interpretation false x gs
    let base := n + g * (4 * stagePow mode (2 ^ r))
    let line := C.program.lines ⟨g, hg⟩
    (∑ idx ∈ Finset.range (2 ^ (2 * r)), (tr.getD (leafWire base (2 ^ r) 0 idx) false).toNat) =
      (Finset.univ.filter fun a : Fin line.op.arity =>
        tr.getD (mapWirePow mode n r (2 ^ r) (line.wires a).toNat) false = true).card ∧
    (∑ idx ∈ Finset.range (2 ^ (2 * r)), (tr.getD (leafWire base (2 ^ r) 1 idx) false).toNat) =
      (Finset.univ.filter fun a : Fin line.op.arity =>
        tr.getD (mapWirePow mode n r (2 ^ r) (line.wires a).toNat) false = false).card := by
  intro gs tr base line
  have hwfD : Program.IsCodeFrom signature x.length 0 gs := hx ▸ isCodeFrom_compileGates mode C hr
  have hg_lt : g < 2 ^ r := by omega
  have har : line.op.arity ≤ 2 ^ r := Program.fanInAtMost_iff.mp hC_fi ⟨g, hg⟩
  have hleaf_val (side j v : ℕ) (hside : side < 2) (hj : j < 2 ^ r) (hv : v < 2 ^ r) :
      tr.getD (leafWire base (2 ^ r) side (j * 2 ^ r + v)) false =
        if sourceHasEdge C g j v then
          if side = 0 then tr.getD (mapWirePow mode n r (2 ^ r) v) false
          else !tr.getD (mapWirePow mode n r (2 ^ r) v) false
        else false := by
    have hget := getElem?_compiled_stage0_leaf mode C hg_lt hside hj hv
    have hwire : n + (g * (4 * stagePow mode (2 ^ r)) + (side * 2 ^ (2 * r) + (j * 2 ^ r + v))) =
        leafWire base (2 ^ r) side (j * 2 ^ r + v) := by
      dsimp only [leafWire, base]
      rw [two_pow_mul_self]
      omega
    split_ifs at hget ⊢ with he hs0
    · simpa only [hx, hwire, Bool.and_self] using getD_evalCode_and hwfD hget
    · simpa only [hx, hwire] using getD_evalCode_not hwfD hget
    · simpa only [hx, hwire] using getD_evalCode_const hwfD hget
  have hcount (side : ℕ) (hside : side < 2) :
      (∑ idx ∈ Finset.range (2 ^ (2 * r)), (tr.getD (leafWire base (2 ^ r) side idx) false).toNat) =
        (Finset.univ.filter fun a : Fin line.op.arity =>
          tr.getD (mapWirePow mode n r (2 ^ r) (line.wires a).toNat) false =
            decide (side = 0)).card := by
    rw [show 2 ^ (2 * r) = 2 ^ r * 2 ^ r by rw [two_mul, pow_add], Finset.sum_range_mul_blocks]
    let gVal (j : ℕ) : ℕ :=
      if hj : j < line.op.arity then
        if tr.getD (mapWirePow mode n r (2 ^ r) (line.wires ⟨j, hj⟩).toNat) false =
            decide (side = 0)
        then 1 else 0
      else 0
    have hinner : ∀ j ∈ Finset.range (2 ^ r),
        (∑ v : Fin (2 ^ r),
          (tr.getD (leafWire base (2 ^ r) side (j * 2 ^ r + v.val)) false).toNat) = gVal j := by
      intro j hjR
      have hj_lt := Finset.mem_range.mp hjR
      dsimp only [gVal]
      by_cases hj : j < line.op.arity
      · rw [dite_eq_left hj]
        have hv0 : (line.wires ⟨j, hj⟩).toNat < 2 ^ r :=
          lt_of_lt_of_le (line.wires ⟨j, hj⟩).toNat_lt hC_sz
        rw [Finset.sum_eq_single ⟨(line.wires ⟨j, hj⟩).toNat, hv0⟩]
        · rw [hleaf_val side j _ hside hj_lt hv0,
            ite_eq_left (by simp only [sourceHasEdge, hg, ↓reduceDIte, hj, line, decide_true])]
          by_cases hs0 : side = 0 <;>
            · simp only [hs0, ↓reduceIte, decide_true, decide_false]
              cases tr.getD (mapWirePow mode n r (2 ^ r) (line.wires ⟨j, hj⟩).toNat) false <;> rfl
        · intro v _ hne
          have hne' : (line.wires ⟨j, hj⟩).toNat ≠ v.val := fun h => hne (Fin.ext h.symm)
          rw [hleaf_val side j v.val hside hj_lt v.isLt,
            show sourceHasEdge C g j v.val = false by
              simp only [sourceHasEdge, hg, ↓reduceDIte, hj, line, decide_eq_false_iff_not]
              exact hne']
          rfl
        · exact fun h => absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hj]
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [hleaf_val side j v.val hside hj_lt v.isLt,
          show sourceHasEdge C g j v.val = false by
            simp only [sourceHasEdge, hg, ↓reduceDIte, hj, line]]
        rfl
    rw [Finset.sum_congr rfl hinner, ← Fin.sum_univ_eq_sum_range gVal,
      Fin.sum_eq_sum_range_of_eq_zero har gVal (fun j hj => by
        dsimp only [gVal]
        exact dite_eq_right (by omega)),
      ← Fin.sum_univ_eq_sum_range gVal, Finset.card_filter]
    exact Finset.sum_congr rfl fun a _ => by simp only [gVal, a.isLt, ↓reduceDIte]
  exact ⟨by simpa using hcount 0 (by decide), by simpa using hcount 1 (by decide)⟩

private def modeTargetBool : ExtGateMode → ℕ → ℕ → Bool
  | .maj, Tval, Fval => decide (Fval ≤ Tval)
  | .mod q, Tval, _ => decide (Tval % q ≠ 0)

private theorem modeTargetBool_maj {mode : ExtGateMode} (hmode : mode = .maj) (T F : ℕ) :
    modeTargetBool mode T F = decide (F ≤ T) := by subst hmode; rfl

private theorem modeTargetBool_mod {mode : ExtGateMode} {q : ℕ} (hmode : mode = .mod q) (T F : ℕ) :
    modeTargetBool mode T F = decide (T % q ≠ 0) := by subst hmode; rfl

private theorem bool_mod_step_iff (p b : Bool) (u s q : ℕ) :
    ((if 2 * u % q = s then p && !b else false) = true ∨
      (if (2 * u + 1) % q = s then p && b else false) = true) ↔
      p = true ∧ (2 * u + b.toNat) % q = s := by
  cases b <;>
    simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, ite_self,
      Bool.false_eq_true, or_false, false_or, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] <;>
    split_ifs <;> simp_all

private theorem eval_stage3_mod_ge2 {mode : ExtGateMode} {q' n r g : ℕ}
    (hmode : mode = .mod (q' + 2)) (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hg_lt : g < 2 ^ r) {x : List Bool} (hx : x.length = n) :
    let gs := compileGates mode n r C
    let tr := evalCode interpretation false x gs
    let base := n + g * (4 * stagePow mode (2 ^ r))
    let W := wordWidth r
    let Tbits : BitString W := fun b => tr.getD (stage2Wire mode base (2 ^ r) b.val 0 9) false
    tr.getD (stage3Wire mode base (2 ^ r) W 2) false =
      decide ((BitString.equivFin W Tbits : ℕ) % (q' + 2) ≠ 0) := by
  intro gs tr base W Tbits
  set q := q' + 2
  set Tval := (BitString.equivFin W Tbits : ℕ)
  have hqb : 8 + 4 * q * q < 2 ^ mode.qPad := hmode ▸ ExtGateMode.mod_gloc_bound q
  have hfalse : tr.getD (falseWire base (2 ^ r)) false = false :=
    eval_compiled_falseWire mode C hr hg_lt hx
  have htrue : tr.getD (trueWire base (2 ^ r)) false = true :=
    eval_compiled_trueWire mode C hr hg_lt hx
  have hacc (t : ℕ) (ht_lt : t < W) (s : ℕ) (hs : s < q) :
      let bitW := stage2Wire mode base (2 ^ r) (W - 1 - t) 0 9
      ∀ k ≤ q, tr.getD (if k = 0 then falseWire base (2 ^ r)
          else stage3Wire mode base (2 ^ r) t (8 + 4 * (s * q + (k - 1)) + 3)) false = true ↔
        ∃ u < k, tr.getD (modPrevWire mode base (2 ^ r) q t u) false = true ∧
          (2 * u + (tr.getD bitW false).toNat) % q = s := by
    intro bitW
    have hnot_bit : tr.getD (stage3Wire mode base (2 ^ r) t 7) false = !tr.getD bitW false := by
      have hg7 := getElem?_compiled_stage3_body mode C hr hg_lt ht_lt (gloc := 7) (by omega)
      rw [show stage3BodyGate mode base r (2 ^ r) t 7 = (.not, [bitW]) by subst hmode; rfl] at hg7
      exact stage3_ev_not hr hx hg7
    intro k hk
    induction k with
    | zero =>
      simp only [↓reduceIte, hfalse, Bool.false_eq_true, false_iff, not_exists]
      exact fun _ h => Nat.not_lt_zero _ h.1
    | succ u ihu =>
      have hsub := getElem?_compiled_stage3_mod_sub hmode C hr hg_lt ht_lt hs (by omega : u < q)
      set su := s * q + u
      have hc0 : tr.getD (stage3Wire mode base (2 ^ r) t (8 + 4 * su)) false =
          if 2 * u % q = s then
            tr.getD (modPrevWire mode base (2 ^ r) q t u) false && !tr.getD bitW false
          else false := by
        have hg0 := hsub 0 (by decide)
        simp only [modSubGate] at hg0
        split_ifs at hg0 ⊢
        · simpa only [Nat.add_zero, tr, gs, base, q, hnot_bit] using stage3_ev_and hr hx hg0
        · simpa only [Nat.add_zero] using stage3_ev_const hr hx hg0
      have hc1 : tr.getD (stage3Wire mode base (2 ^ r) t (8 + 4 * su) + 1) false =
          if (2 * u + 1) % q = s then
            tr.getD (modPrevWire mode base (2 ^ r) q t u) false && tr.getD bitW false
          else false := by
        have hg1 := hsub 1 (by decide)
        simp only [modSubGate] at hg1
        split_ifs at hg1 ⊢
        · simpa only [← stage3Wire_add, bitW] using stage3_ev_and hr hx hg1
        · simpa only [← stage3Wire_add] using stage3_ev_const hr hx hg1
      have hc2 := stage3_ev_or hr hx (hsub 2 (by decide))
      rw [← stage3Wire_add] at hc2
      have hc3 := stage3_ev_or hr hx (hsub 3 (by decide))
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [hc3, Bool.or_eq_true, ihu (by omega), hc2, Bool.or_eq_true, hc0, hc1, bool_mod_step_iff]
      exact ⟨fun | .inl ⟨u', hu', h⟩ => ⟨u', by omega, h⟩ | .inr h => ⟨u, Nat.lt_succ_self u, h⟩,
        fun ⟨u', hu', h⟩ => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu')).elim
          (fun hlt => .inl ⟨u', hlt, h⟩) (fun heq => .inr (heq ▸ h))⟩
  have hdfa : ∀ t ≤ W, ∀ s < q,
      tr.getD (modPrevWire mode base (2 ^ r) q t s) false =
        decide ((Tval / 2 ^ (W - t)) % q = s) := by
    intro t ht
    induction t with
    | zero =>
      intro s _
      dsimp only [modPrevWire]
      rw [ite_eq_left rfl, Nat.sub_zero, Nat.div_eq_of_lt (BitString.equivFin W Tbits).isLt,
        Nat.zero_mod]
      split_ifs with hs0
      · subst hs0
        simpa using htrue
      · simpa [Ne.symm hs0] using hfalse
    | succ t iht =>
      intro s hs
      have hstep := hacc t (by omega) s hs q le_rfl
      rw [ite_eq_right (by omega)] at hstep
      dsimp only [modPrevWire]
      rw [ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel, Bool.eq_iff_iff, hstep,
        decide_eq_true_iff,
        show Tval / 2 ^ (W - (t + 1)) =
            2 * (Tval / 2 ^ (W - t)) + (Tval.testBit (W - 1 - t)).toNat by
          rw [show W - t = (W - (t + 1)) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul,
            show W - 1 - t = W - (t + 1) by omega, Nat.toNat_testBit, Nat.div_add_mod],
        ← show tr.getD (stage2Wire mode base (2 ^ r) (W - 1 - t) 0 9) false =
            Tval.testBit (W - 1 - t) from
          (BitString.testBit_equivFin Tbits ⟨W - 1 - t, by omega⟩).symm]
      refine ⟨fun ⟨u, hu, htu, hmod⟩ => ?_, fun hmod =>
        ⟨(Tval / 2 ^ (W - t)) % q, Nat.mod_lt _ (by omega),
          by rw [iht (by omega) _ (Nat.mod_lt _ (by omega)), decide_eq_true_iff],
          by rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, hmod]⟩⟩
      rw [iht (by omega) u hu, decide_eq_true_iff] at htu
      rw [Nat.add_mod, Nat.mul_mod, htu, ← Nat.mod_eq_of_lt hu, ← Nat.mul_mod, ← Nat.add_mod]
      exact hmod
  have h0 := hdfa W le_rfl 0 (by omega)
  dsimp only [modPrevWire] at h0
  rw [ite_eq_right (Nat.succ_ne_zero (2 * r)), Nat.sub_self, pow_zero, Nat.div_one,
    Nat.zero_mul, Nat.zero_add] at h0
  have hget := getElem?_compiled_stage3_rowW mode C hr hg_lt (gloc := 2) (by omega)
  rw [stage3RowWGate_two_mod_ge2 hmode] at hget
  simpa only [tr, gs, base, W, q, show q' + 1 = q' + 2 - 1 by omega, h0, ne_eq, decide_not] using
    stage3_ev_not hr hx hget

private theorem eval_block_stage3_any (mode : ExtGateMode) {n r g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg_lt : g < 2 ^ r)
    {x : List Bool} (hx : x.length = n) (side : ℕ) (hside : side < 2) :
    let tr := evalCode interpretation false x (compileGates mode n r C)
    let base := n + g * (4 * stagePow mode (2 ^ r))
    let B : BitString (wordWidth r) := fun b =>
      tr.getD (stage2Wire mode base (2 ^ r) b.val side 9) false
    ∀ k ≤ wordWidth r,
      tr.getD (if k = 0 then falseWire base (2 ^ r)
          else stage3Wire mode base (2 ^ r) (k - 1) side) false =
        decide ((BitString.equivFin (wordWidth r) B : ℕ) % 2 ^ k ≠ 0) := by
  intro tr base B k hk
  have hq4 : 16 ≤ 2 ^ mode.qPad := by
    simpa using Nat.pow_le_pow_right two_pos mode.qPad_ge_four
  have hfalse : tr.getD (falseWire base (2 ^ r)) false = false :=
    eval_compiled_falseWire mode C hr hg_lt hx
  induction k with
  | zero =>
    simp only [↓reduceIte, pow_zero, Nat.mod_one, ne_eq, not_true_eq_false, decide_false, hfalse]
  | succ k ih =>
    have hk_lt : k < wordWidth r := by omega
    have hget := getElem?_compiled_stage3_body mode C hr hg_lt hk_lt (gloc := side) (by omega)
    have hev : tr.getD (stage3Wire mode base (2 ^ r) k side) false =
        (tr.getD (stage2Wire mode base (2 ^ r) k side 9) false ||
          tr.getD (if k = 0 then falseWire base (2 ^ r)
            else stage3Wire mode base (2 ^ r) (k - 1) side) false) := by
      rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl <;>
        · dsimp only [stage3BodyGate] at hget
          simp only [Nat.one_ne_zero, ↓reduceIte] at hget
          exact stage3_ev_or hr hx hget
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hev, ih (by omega), show tr.getD (stage2Wire mode base (2 ^ r) k side 9) false =
        B ⟨k, hk_lt⟩ from rfl, ← BitString.testBit_equivFin B ⟨k, hk_lt⟩,
      Nat.mod_two_pow_succ_testBit _ k]
    cases (BitString.equivFin (wordWidth r) B : ℕ).testBit k <;> simp

private theorem eval_block_stage3_ge (mode : ExtGateMode) {n r g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg_lt : g < 2 ^ r)
    {x : List Bool} (hx : x.length = n) :
    let tr := evalCode interpretation false x (compileGates mode n r C)
    let base := n + g * (4 * stagePow mode (2 ^ r))
    let W := wordWidth r
    let Tbits : BitString W := fun b => tr.getD (stage2Wire mode base (2 ^ r) b.val 0 9) false
    let Fbits : BitString W := fun b => tr.getD (stage2Wire mode base (2 ^ r) b.val 1 9) false
    ∀ k ≤ W,
      tr.getD (if k = 0 then trueWire base (2 ^ r)
          else stage3Wire mode base (2 ^ r) (k - 1) 6) false =
        decide ((BitString.equivFin W Fbits : ℕ) % 2 ^ k ≤
          (BitString.equivFin W Tbits : ℕ) % 2 ^ k) := by
  intro tr base W Tbits Fbits k hk
  set Tval := (BitString.equivFin W Tbits : ℕ)
  set Fval := (BitString.equivFin W Fbits : ℕ)
  have hq4 : 16 ≤ 2 ^ mode.qPad := by
    simpa using Nat.pow_le_pow_right two_pos mode.qPad_ge_four
  have htrue : tr.getD (trueWire base (2 ^ r)) false = true :=
    eval_compiled_trueWire mode C hr hg_lt hx
  induction k with
  | zero => simp only [↓reduceIte, pow_zero, Nat.mod_one, le_refl, decide_true, htrue]
  | succ k ih =>
    have hk_lt : k < W := by omega
    have hg3 (gl : ℕ) (hgl : gl < 2 ^ mode.qPad) :=
      getElem?_compiled_stage3_body mode C hr hg_lt hk_lt hgl
    have hev2 := stage3_ev_not hr hx (hg3 2 (by omega))
    have hev3 := stage3_ev_and hr hx (hg3 3 (by omega))
    have hev4 := stage3_ev_or hr hx (hg3 4 (by omega))
    have hev5 := stage3_ev_and hr hx (hg3 5 (by omega))
    have hev6 := stage3_ev_or hr hx (hg3 6 (by omega))
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hev6, hev3, hev5, hev4, hev2, ih (by omega),
      show tr.getD (stage2Wire mode base (2 ^ r) k 0 9) false = Tval.testBit k from
        (BitString.testBit_equivFin Tbits ⟨k, hk_lt⟩).symm,
      show tr.getD (stage2Wire mode base (2 ^ r) k 1 9) false = Fval.testBit k from
        (BitString.testBit_equivFin Fbits ⟨k, hk_lt⟩).symm,
      Nat.mod_two_pow_succ_testBit Fval k, Nat.mod_two_pow_succ_testBit Tval k]
    have hfm := Nat.mod_lt Fval (Nat.two_pow_pos k)
    have htm := Nat.mod_lt Tval (Nat.two_pow_pos k)
    cases Tval.testBit k <;> cases Fval.testBit k <;> simp <;> omega

private theorem eval_block_stage3_select (mode : ExtGateMode) {n r g Tval Fval : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hC_sz : n + C.size ≤ 2 ^ r) (hg : g < C.size) {x : List Bool} (hx : x.length = n)
    (hT_eq : Tval = (Finset.univ.filter fun a : Fin (C.program.lines ⟨g, hg⟩).op.arity =>
      (evalCode interpretation false x (compileGates mode n r C)).getD
        (mapWirePow mode n r (2 ^ r) ((C.program.lines ⟨g, hg⟩).wires a).toNat) false = true).card)
    (hF_eq : Fval = (Finset.univ.filter fun a : Fin (C.program.lines ⟨g, hg⟩).op.arity =>
      (evalCode interpretation false x (compileGates mode n r C)).getD
        (mapWirePow mode n r (2 ^ r) ((C.program.lines ⟨g, hg⟩).wires a).toNat) false = false).card)
    (hanyT_W : (evalCode interpretation false x (compileGates mode n r C)).getD
      (stage3Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) (wordWidth r - 1) 0) false =
      decide (Tval ≠ 0))
    (hW_0 : (evalCode interpretation false x (compileGates mode n r C)).getD
      (stage3Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) (wordWidth r) 0) false =
      !decide (Tval ≠ 0))
    (hW_1 : (evalCode interpretation false x (compileGates mode n r C)).getD
      (stage3Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) (wordWidth r) 1) false =
      !decide (Fval ≠ 0))
    (hW_2 : (evalCode interpretation false x (compileGates mode n r C)).getD
      (stage3Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) (wordWidth r) 2) false =
      modeTargetBool mode Tval Fval) :
    (evalCode interpretation false x (compileGates mode n r C)).getD
      (stage3Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) (wordWidth r) 3) false =
      mode.interp (C.program.lines ⟨g, hg⟩).op fun a =>
        (evalCode interpretation false x (compileGates mode n r C)).getD
          (mapWirePow mode n r (2 ^ r) ((C.program.lines ⟨g, hg⟩).wires a).toNat) false := by
  set tr := evalCode interpretation false x (compileGates mode n r C)
  have hq4 : 16 ≤ 2 ^ mode.qPad := by
    simpa using Nat.pow_le_pow_right two_pos mode.qPad_ge_four
  have hget := getElem?_compiled_stage3_rowW mode C hr (by omega : g < 2 ^ r) (gloc := 3) (by omega)
  dsimp only [stage3RowWGate] at hget
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hget
  have hev := stage3_ev_and hr hx hget
  rw [Bool.and_self] at hev
  rw [hev]
  simp only [sourceKind, hg, ↓reduceDIte]
  rcases hline : C.program.lines ⟨g, hg⟩ with ⟨op, wires⟩
  rw [hline] at hT_eq hF_eq
  dsimp only [tr] at *
  have hTF_sum : Tval + Fval = op.arity := by
    rw [hT_eq, hF_eq]
    simpa only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin op.arity)))
        (p := fun a => (evalCode interpretation false x (compileGates mode n r C)).getD
          (mapWirePow mode n r (2 ^ r) (wires a).toNat) false = true)
  cases op with
  | ac op =>
    cases op with
    | not =>
      simp only [TC0GateKind.ofExtOp, TC0GateKind.toNat, ↓reduceIte, hW_0, ExtGateMode.interp,
        Unbounded.extInterpretation, Unbounded.interpretation]
      rw [hT_eq, Finset.card_filter, Fin.sum_univ_one]
      cases (evalCode interpretation false x (compileGates mode n r C)).getD
        (mapWirePow mode n r (2 ^ r) (wires 0).toNat) false <;> rfl
    | and m =>
      simp only [TC0GateKind.ofExtOp, TC0GateKind.toNat, Nat.one_ne_zero, ↓reduceIte, hW_1,
        ExtGateMode.interp, Unbounded.extInterpretation, Unbounded.interpretation_and]
      rw [hF_eq, Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, not_not,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff, decide_eq_true_iff]
      simp only [Finset.mem_univ, forall_true_left, Bool.eq_false_iff, not_not]
    | or m =>
      simp only [TC0GateKind.ofExtOp, TC0GateKind.toNat, Nat.reduceEqDiff, ↓reduceIte, hanyT_W,
        ExtGateMode.interp, Unbounded.extInterpretation, Unbounded.interpretation_or]
      rw [hT_eq, Bool.eq_iff_iff, decide_eq_true_iff, Finset.card_ne_zero, Finset.Nonempty,
        decide_eq_true_iff]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  | gate m =>
    simp only [TC0GateKind.ofExtOp, TC0GateKind.toNat, Nat.reduceEqDiff, ↓reduceIte, hW_2,
      ExtGateMode.interp, Unbounded.extInterpretation, ExtGateMode.gateFn]
    cases mode with
    | maj =>
      dsimp only [modeTargetBool]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, majority, threshold, decide_eq_true_iff,
        BitString.weight, ← hT_eq]
      dsimp only [Unbounded.ExtOp.arity] at hTF_sum
      omega
    | mod q =>
      dsimp only [modeTargetBool]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, modGate, decide_eq_true_iff, ← hT_eq]

private theorem eval_block_stage3 (mode : ExtGateMode) {n r g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hC_sz : n + C.size ≤ 2 ^ r) (hC_fi : C.FanInAtMost (2 ^ r))
    (hg : g < C.size) {x : List Bool} (hx : x.length = n) :
    let gs := compileGates mode n r C
    let tr := evalCode interpretation false x gs
    let line := C.program.lines ⟨g, hg⟩
    tr.getD (mapWirePow mode n r (2 ^ r) (n + g)) false =
      mode.interp line.op fun a =>
        tr.getD (mapWirePow mode n r (2 ^ r) (line.wires a).toNat) false := by
  intro gs tr line
  set base := n + g * (4 * stagePow mode (2 ^ r))
  set W := wordWidth r
  have hg_lt : g < 2 ^ r := by omega
  have hq4 : 16 ≤ 2 ^ mode.qPad := by
    simpa using Nat.pow_le_pow_right two_pos mode.qPad_ge_four
  let Tbits : BitString W := fun b => tr.getD (stage2Wire mode base (2 ^ r) b.val 0 9) false
  let Fbits : BitString W := fun b => tr.getD (stage2Wire mode base (2 ^ r) b.val 1 9) false
  set Tval := (BitString.equivFin W Tbits : ℕ)
  set Fval := (BitString.equivFin W Fbits : ℕ)
  obtain ⟨hcntT, hcntF⟩ := eval_block_stage0_counts mode C hr hC_sz hC_fi hg hx
  have hT_eq := (eval_block_stage2_ripple mode C hr hg_lt hx 0 (by decide)).trans hcntT
  have hF_eq := (eval_block_stage2_ripple mode C hr hg_lt hx 1 (by decide)).trans hcntF
  have hanyT_W : tr.getD (stage3Wire mode base (2 ^ r) (W - 1) 0) false = decide (Tval ≠ 0) := by
    have h := eval_block_stage3_any mode C hr hg_lt hx 0 (by decide) W le_rfl
    rwa [ite_eq_right (Nat.succ_ne_zero (2 * r)),
      Nat.mod_eq_of_lt (BitString.equivFin W Tbits).isLt] at h
  have hanyF_W : tr.getD (stage3Wire mode base (2 ^ r) (W - 1) 1) false = decide (Fval ≠ 0) := by
    have h := eval_block_stage3_any mode C hr hg_lt hx 1 (by decide) W le_rfl
    rwa [ite_eq_right (Nat.succ_ne_zero (2 * r)),
      Nat.mod_eq_of_lt (BitString.equivFin W Fbits).isLt] at h
  have hge_W : tr.getD (stage3Wire mode base (2 ^ r) (W - 1) 6) false = decide (Fval ≤ Tval) := by
    have h := eval_block_stage3_ge mode C hr hg_lt hx W le_rfl
    rwa [ite_eq_right (Nat.succ_ne_zero (2 * r)),
      Nat.mod_eq_of_lt (BitString.equivFin W Fbits).isLt,
      Nat.mod_eq_of_lt (BitString.equivFin W Tbits).isLt] at h
  have hW_0 : tr.getD (stage3Wire mode base (2 ^ r) W 0) false = !decide (Tval ≠ 0) := by
    have hget := getElem?_compiled_stage3_rowW mode C hr hg_lt (gloc := 0) (by omega)
    exact (stage3_ev_not hr hx hget).trans (congrArg Bool.not hanyT_W)
  have hW_1 : tr.getD (stage3Wire mode base (2 ^ r) W 1) false = !decide (Fval ≠ 0) := by
    have hget := getElem?_compiled_stage3_rowW mode C hr hg_lt (gloc := 1) (by omega)
    exact (stage3_ev_not hr hx hget).trans (congrArg Bool.not hanyF_W)
  have hW_2 : tr.getD (stage3Wire mode base (2 ^ r) W 2) false = modeTargetBool mode Tval Fval := by
    have hget := getElem?_compiled_stage3_rowW mode C hr hg_lt (gloc := 2) (by omega)
    rcases extGateMode_cases mode with hmode | hmode | hmode | ⟨q', hmode⟩
    · rw [stage3RowWGate_two_maj hmode] at hget
      have hev := stage3_ev_or hr hx hget
      rw [Bool.or_self] at hev
      rw [hev, hge_W, modeTargetBool_maj hmode]
    · rw [stage3RowWGate_two_mod0 hmode] at hget
      have hev := stage3_ev_or hr hx hget
      rw [Bool.or_self] at hev
      rw [hev, hanyT_W, modeTargetBool_mod hmode, Nat.mod_zero]
    · rw [stage3RowWGate_two_mod1 hmode] at hget
      rw [stage3_ev_const hr hx hget, modeTargetBool_mod hmode, Nat.mod_one]
      rfl
    · rw [eval_stage3_mod_ge2 hmode C hr hg_lt hx, modeTargetBool_mod hmode]
  rw [show mapWirePow mode n r (2 ^ r) (n + g) = stage3Wire mode base (2 ^ r) W 3 by
    dsimp only [mapWirePow, stage3Wire, base, W, wordWidth]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    omega]
  exact eval_block_stage3_select mode C hr hC_sz hg hx hT_eq hF_eq hanyT_W hW_0 hW_1 hW_2

/-- **Exact semantic correctness of `compiledCircuit`**: for any `Unbounded.extSignature` circuit
`C` with `3 ≤ r`, `n + C.size ≤ 2 ^ r`, and `C.FanInAtMost (2 ^ r)`, `compiledCircuit` computes
the exact same Boolean function as `C` under `mode.interp`. -/
theorem eval_compiledCircuit (mode : ExtGateMode) {n r : ℕ}
    (C : Circuit Unbounded.extSignature n 1)
    (hr : 3 ≤ r) (hC_sz : n + C.size ≤ 2 ^ r) (hC_fi : C.FanInAtMost (2 ^ r))
    (x : BitString n) :
    (compiledCircuit mode C hr (by omega)).eval interpretation x = C.eval mode.interp x := by
  set D := compiledCircuit mode C hr (by omega)
  have hgs : D.code.1 = compileGates mode n r C :=
    congrArg Prod.fst (code_compiledCircuit mode C hr (by omega))
  have htr : ∀ w : Wire n C.size,
      (evalCode interpretation false (List.ofFn x) (compileGates mode n r C)).getD
          (mapWirePow mode n r (2 ^ r) w.toNat) false =
        C.program.trace mode.interp x w := by
    refine C.program.wire_induction (fun i => ?_) (fun g ih => ?_)
    · rw [Wire.toNat_input]
      dsimp only [mapWirePow]
      rw [ite_eq_left i.isLt, getD_evalCode_of_lt _ _ _ _ (by simp)]
      simp [Program.trace]
    · rw [Wire.toNat_gate, eval_block_stage3 mode C hr hC_sz hC_fi g.isLt
        (List.length_ofFn (f := x)), C.program.trace_gate]
      congr 1 with a : 1
      exact ih a
  funext j
  rw [Subsingleton.elim j 0, Circuit.eval_eq_getD D interpretation false x 0, hgs,
    outputs_compiledCircuit, htr (C.outputs 0), Circuit.eval, Program.trace]
  rfl

/-! ### Part 6: Depth bound for `compiledCircuit` -/

/-- Uniform multiplicative depth factor per source gate layer. -/
@[expose] def blockDepth (mode : ExtGateMode) (r : ℕ) : ℕ :=
  match mode with
  | .mod (q' + 2) => 30 * r + (2 * r + 1) * (q' + 6) + 14
  | _ => 38 * r + 18

private theorem depth_compiled_falseWire (mode : ExtGateMode) {n r g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r) :
    (wireDepthsCode n (compileGates mode n r C)).getD
      (falseWire (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r)) 0 = 1 := by
  have hS_lt : 2 ^ (2 * r + 1) < 4 * stagePow mode (2 ^ r) := by
    have := stage0_true_lt mode r; omega
  have hget := getElem?_compileGates mode C hg hS_lt
  rw [blockGate_stage0_false] at hget
  simpa only [falseWire, two_mul_two_pow_sq, Nat.add_assoc] using
    getD_wireDepthsCode_const (isCodeFrom_compileGates mode C hr) hget

private theorem depth_compiled_trueWire (mode : ExtGateMode) {n r g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg : g < 2 ^ r) :
    (wireDepthsCode n (compileGates mode n r C)).getD
      (trueWire (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r)) 0 = 1 := by
  have hS_lt : 2 ^ (2 * r + 1) + 1 < 4 * stagePow mode (2 ^ r) := by
    have := stage0_true_lt mode r; omega
  have hget := getElem?_compileGates mode C hg hS_lt
  rw [blockGate_stage0_true] at hget
  simpa only [trueWire, falseWire, two_mul_two_pow_sq, Nat.add_assoc] using
    getD_wireDepthsCode_const (isCodeFrom_compileGates mode C hr) hget

private theorem stage3_wd_const {mode : ExtGateMode} {n r g step gloc : ℕ} {b : Bool}
    {C : Circuit Unbounded.extSignature n 1} (hr : 3 ≤ r)
    (hget : (compileGates mode n r C)[g * (4 * stagePow mode (2 ^ r)) +
      (3 * stagePow mode (2 ^ r) + (step * 2 ^ mode.qPad + gloc))]? = some (.const b, [])) :
    (wireDepthsCode n (compileGates mode n r C)).getD
      (stage3Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) step gloc) 0 = 1 := by
  simpa only [stage3Wire_idx] using
    getD_wireDepthsCode_const (isCodeFrom_compileGates mode C hr) hget

private theorem stage3_wd_not {mode : ExtGateMode} {n r g step gloc a : ℕ}
    {C : Circuit Unbounded.extSignature n 1} (hr : 3 ≤ r)
    (hget : (compileGates mode n r C)[g * (4 * stagePow mode (2 ^ r)) +
      (3 * stagePow mode (2 ^ r) + (step * 2 ^ mode.qPad + gloc))]? = some (.not, [a])) :
    (wireDepthsCode n (compileGates mode n r C)).getD
      (stage3Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) step gloc) 0 =
      (wireDepthsCode n (compileGates mode n r C)).getD a 0 + 1 := by
  simpa only [stage3Wire_idx] using getD_wireDepthsCode_not (isCodeFrom_compileGates mode C hr) hget

private theorem stage3_wd_and {mode : ExtGateMode} {n r g step gloc a b : ℕ}
    {C : Circuit Unbounded.extSignature n 1} (hr : 3 ≤ r)
    (hget : (compileGates mode n r C)[g * (4 * stagePow mode (2 ^ r)) +
      (3 * stagePow mode (2 ^ r) + (step * 2 ^ mode.qPad + gloc))]? = some (.and, [a, b])) :
    (wireDepthsCode n (compileGates mode n r C)).getD
      (stage3Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) step gloc) 0 =
      max ((wireDepthsCode n (compileGates mode n r C)).getD a 0)
        ((wireDepthsCode n (compileGates mode n r C)).getD b 0) + 1 := by
  simpa only [stage3Wire_idx] using getD_wireDepthsCode_and (isCodeFrom_compileGates mode C hr) hget

private theorem stage3_wd_or {mode : ExtGateMode} {n r g step gloc a b : ℕ}
    {C : Circuit Unbounded.extSignature n 1} (hr : 3 ≤ r)
    (hget : (compileGates mode n r C)[g * (4 * stagePow mode (2 ^ r)) +
      (3 * stagePow mode (2 ^ r) + (step * 2 ^ mode.qPad + gloc))]? = some (.or, [a, b])) :
    (wireDepthsCode n (compileGates mode n r C)).getD
      (stage3Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) step gloc) 0 =
      max ((wireDepthsCode n (compileGates mode n r C)).getD a 0)
        ((wireDepthsCode n (compileGates mode n r C)).getD b 0) + 1 := by
  simpa only [stage3Wire_idx] using getD_wireDepthsCode_or (isCodeFrom_compileGates mode C hr) hget

private theorem depth_stage3_mod_ge2 {mode : ExtGateMode} {q' n r g D_in : ℕ}
    (hmode : mode = .mod (q' + 2)) (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hg_lt : g < 2 ^ r)
    (hsum_d : ∀ b < wordWidth r,
      (wireDepthsCode n (compileGates mode n r C)).getD
        (stage2Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) b 0 9) 0 ≤
        D_in + 30 * r + 10) :
    (wireDepthsCode n (compileGates mode n r C)).getD
      (stage3Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) (wordWidth r) 2) 0 ≤
      D_in + 30 * r + 12 + wordWidth r * (q' + 6) + 1 := by
  set wd := wireDepthsCode n (compileGates mode n r C)
  set base := n + g * (4 * stagePow mode (2 ^ r))
  set q := q' + 2
  set W := wordWidth r
  have hqb : 8 + 4 * q * q < 2 ^ mode.qPad := hmode ▸ ExtGateMode.mod_gloc_bound q
  have hfalse_d := depth_compiled_falseWire mode C hr hg_lt
  have htrue_d := depth_compiled_trueWire mode C hr hg_lt
  have hdfa_d : ∀ t ≤ W, ∀ s < q,
      wd.getD (modPrevWire mode base (2 ^ r) q t s) 0 ≤ D_in + 30 * r + 12 + t * (q + 4) := by
    intro t ht
    induction t with
    | zero =>
      intro s _
      dsimp only [modPrevWire]
      rw [ite_eq_left rfl]
      dsimp only [wd, base]
      split_ifs <;> omega
    | succ t iht =>
      intro s hs
      have ht_lt : t < W := by omega
      have hnot_d : wd.getD (stage3Wire mode base (2 ^ r) t 7) 0 ≤ D_in + 30 * r + 11 := by
        have hg7 := getElem?_compiled_stage3_body mode C hr hg_lt ht_lt (gloc := 7) (by omega)
        rw [show stage3BodyGate mode base r (2 ^ r) t 7 =
            (.not, [stage2Wire mode base (2 ^ r) (W - 1 - t) 0 9]) by subst hmode; rfl] at hg7
        have h1 := stage3_wd_not hr hg7
        have h2 := hsum_d (W - 1 - t) (by omega)
        dsimp only [wd, base, W] at h1 h2 ⊢
        omega
      have hacc : ∀ k ≤ q, wd.getD (if k = 0 then falseWire base (2 ^ r)
              else stage3Wire mode base (2 ^ r) t (8 + 4 * (s * q + (k - 1)) + 3)) 0 ≤
          D_in + 30 * r + 12 + t * (q + 4) + 3 + k := by
        intro k hk
        induction k with
        | zero =>
          simp only [↓reduceIte, Nat.add_zero]
          dsimp only [wd, base]
          omega
        | succ u ihu =>
          have hsub := getElem?_compiled_stage3_mod_sub hmode C hr hg_lt ht_lt hs (by omega : u < q)
          set su := s * q + u
          have hpu := iht (by omega) u (by omega)
          have hs2 := hsum_d (W - 1 - t) (by omega)
          have hsub_le {c : ℕ} {P : Prop} [Decidable P] {a b : ℕ}
              (hg : (compileGates mode n r C)[g * (4 * stagePow mode (2 ^ r)) +
                  (3 * stagePow mode (2 ^ r) + (t * 2 ^ mode.qPad + (8 + 4 * su + c)))]? =
                some (if P then (.and, [a, b]) else (.const false, [])))
              (ha : wd.getD a 0 ≤ D_in + 30 * r + 12 + t * (q + 4))
              (hb : wd.getD b 0 ≤ D_in + 30 * r + 11) :
              wd.getD (stage3Wire mode base (2 ^ r) t (8 + 4 * su) + c) 0 ≤
                D_in + 30 * r + 12 + t * (q + 4) + 1 := by
            split_ifs at hg
            · have h := stage3_wd_and hr hg
              rw [← stage3Wire_add] at h
              dsimp only [wd, base, q, su] at h ha hb ⊢
              omega
            · have h := stage3_wd_const hr hg
              rw [← stage3Wire_add] at h
              dsimp only [wd, base, q, su] at h ⊢
              omega
          have hc0 := hsub_le (hsub 0 (by decide)) hpu hnot_d
          rw [Nat.add_zero] at hc0
          have hc1 := hsub_le (hsub 1 (by decide)) hpu (by
            dsimp only [wd, base, W] at hs2 ⊢
            omega)
          have hc2 := stage3_wd_or hr (hsub 2 (by decide))
          rw [← stage3Wire_add] at hc2
          have hc3 := stage3_wd_or hr (hsub 3 (by decide))
          have hp := ihu (by omega)
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          dsimp only [wd, base, q, su] at hc0 hc1 hc2 hc3 hp ⊢
          omega
      have hfin := hacc q le_rfl
      rw [ite_eq_right (by omega)] at hfin
      dsimp only [modPrevWire]
      rw [ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel,
        show (t + 1) * (q + 4) = t * (q + 4) + (q + 4) by ring]
      omega
  have h0 := hdfa_d W le_rfl 0 (by omega)
  dsimp only [modPrevWire] at h0
  rw [ite_eq_right (Nat.succ_ne_zero (2 * r)), Nat.zero_mul, Nat.zero_add] at h0
  have hget := getElem?_compiled_stage3_rowW mode C hr hg_lt (gloc := 2) (by omega)
  rw [stage3RowWGate_two_mod_ge2 hmode] at hget
  have hd := stage3_wd_not hr hget
  rw [show q + 4 = q' + 6 by omega] at h0
  dsimp only [wd, base, W, q] at h0 hd ⊢
  rw [show q' + 1 = q' + 2 - 1 by omega] at hd
  omega

private theorem depth_block_stage0_leaf (mode : ExtGateMode) {n r g D_in : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hC_sz : C.size ≤ 2 ^ r) (hg : g < C.size)
    (hchild : ∀ a : Fin (C.program.lines ⟨g, hg⟩).op.arity,
      (wireDepthsCode n (compileGates mode n r C)).getD
        (mapWirePow mode n r (2 ^ r) ((C.program.lines ⟨g, hg⟩).wires a).toNat) 0 ≤ D_in)
    {side idx : ℕ} (hside : side < 2) (hidx : idx < 2 ^ (2 * r)) :
    (wireDepthsCode n (compileGates mode n r C)).getD
      (leafWire (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) side idx) 0 ≤ D_in + 1 := by
  set base := n + g * (4 * stagePow mode (2 ^ r))
  have hwfD := isCodeFrom_compileGates mode C hr
  set j := idx / 2 ^ r
  set v := idx % 2 ^ r
  have hv : v < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos r)
  have hj : j < 2 ^ r := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mpr (by
    rwa [← Nat.pow_add, show r + r = 2 * r by omega])
  have hget := getElem?_compiled_stage0_leaf mode C (by omega : g < 2 ^ r) hside hj hv
  have hwire : n + (g * (4 * stagePow mode (2 ^ r)) + (side * 2 ^ (2 * r) + (j * 2 ^ r + v))) =
      leafWire base (2 ^ r) side idx := by
    dsimp only [leafWire, base]
    rw [two_pow_mul_self, Nat.div_add_mod' idx (2 ^ r)]
    omega
  by_cases he : sourceHasEdge C g j v = true
  · have hv_le : (wireDepthsCode n (compileGates mode n r C)).getD
        (mapWirePow mode n r (2 ^ r) v) 0 ≤ D_in := by
      simp only [sourceHasEdge, hg, ↓reduceDIte] at he
      split_ifs at he with hja
      rw [decide_eq_true_eq] at he
      exact he ▸ hchild ⟨j, hja⟩
    rw [ite_eq_left he] at hget
    split_ifs at hget
    · have h := getD_wireDepthsCode_and hwfD hget
      rw [hwire] at h
      omega
    · have h := getD_wireDepthsCode_not hwfD hget
      rw [hwire] at h
      omega
  · rw [ite_eq_right he] at hget
    have h := getD_wireDepthsCode_const hwfD hget
    rw [hwire] at h
    omega

private theorem depth_block_stage1_csa (mode : ExtGateMode) {n r g D_in : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hC_sz : C.size ≤ 2 ^ r) (hg : g < C.size)
    (hchild : ∀ a : Fin (C.program.lines ⟨g, hg⟩).op.arity,
      (wireDepthsCode n (compileGates mode n r C)).getD
        (mapWirePow mode n r (2 ^ r) ((C.program.lines ⟨g, hg⟩).wires a).toNat) 0 ≤ D_in)
    (side : ℕ) (hside : side < 2) :
    ∀ lvl ≤ 2 * r, ∀ q < 2 ^ (2 * r - lvl), ∀ word < 2, ∀ b < wordWidth r,
      (wireDepthsCode n (compileGates mode n r C)).getD
        (csaNodeWire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) side
          (revHeapNode (2 * r) lvl q) word b) 0 ≤ D_in + 1 + 12 * lvl := by
  intro lvl hlvl
  set base := n + g * (4 * stagePow mode (2 ^ r))
  have hwfD := isCodeFrom_compileGates mode C hr
  have hg_lt : g < 2 ^ r := by omega
  have hfalse_d := depth_compiled_falseWire mode C hr hg_lt
  induction lvl with
  | zero =>
    intro q hq word _ b _
    have hqP : q < 2 ^ (2 * r) := by simpa only [Nat.sub_zero] using hq
    rw [revHeapNode_zero]
    dsimp only [csaNodeWire]
    rw [two_pow_mul_self, ite_eq_left hqP]
    split_ifs
    · exact depth_block_stage0_leaf mode C hr hC_sz hg hchild hside hqP
    · dsimp only [base]
      omega
  | succ lvl ih =>
    intro q hq word hword b hb
    set node := revHeapNode (2 * r) (lvl + 1) q
    set k := node - 2 ^ (2 * r)
    obtain ⟨hge, hk_lt, h2k, h2k1, hq2⟩ := revHeapNode_step_spec hlvl hq
    have hlay0 (j : ℕ) (hj : j < wordWidth r) :
        (wireDepthsCode n (compileGates mode n r C)).getD
          (stage1Wire mode base (2 ^ r) k side j 9) 0 ≤ D_in + 1 + 12 * lvl + 6 ∧
        (wireDepthsCode n (compileGates mode n r C)).getD
          (stage1Wire mode base (2 ^ r) k side j 14) 0 ≤ D_in + 1 + 12 * lvl + 3 := by
      have hfa := depth_fullAdderGate hwfD (baseA := stage1Wire mode base (2 ^ r) k side j 0)
        (by dsimp only [stage1Wire, base]; omega)
        (getElem?_compiled_stage1_fa0 mode C hr hg_lt hk_lt hside hj)
      rw [stage1Wire_add, stage1Wire_add, Nat.zero_add, Nat.zero_add] at hfa
      have ha := ih (by omega) (2 * q) (by omega) 0 (by decide) j hj
      have hb1 := ih (by omega) (2 * q) (by omega) 1 (by decide) j hj
      have hc := ih (by omega) (2 * q + 1) hq2 0 (by decide) j hj
      rw [← h2k] at ha hb1
      rw [← h2k1] at hc
      dsimp only [base, k, node] at ha hb1 hc hfa ⊢
      omega
    have hlay1 (j : ℕ) (hj : j < wordWidth r) :
        (wireDepthsCode n (compileGates mode n r C)).getD
          (stage1Wire mode base (2 ^ r) k side j 24) 0 ≤ D_in + 1 + 12 * (lvl + 1) ∧
        (wireDepthsCode n (compileGates mode n r C)).getD
          (stage1Wire mode base (2 ^ r) k side j 29) 0 ≤ D_in + 1 + 12 * (lvl + 1) := by
      have hfa := depth_fullAdderGate hwfD (baseA := stage1Wire mode base (2 ^ r) k side j 15)
        (by dsimp only [stage1Wire, base]; omega)
        (getElem?_compiled_stage1_fa1 mode C hr hg_lt hk_lt hside hj)
      rw [stage1Wire_add, stage1Wire_add] at hfa
      simp only [Nat.reduceAdd] at hfa
      have ha := (hlay0 j hj).1
      have hb1 : (wireDepthsCode n (compileGates mode n r C)).getD
          (if j = 0 then falseWire base (2 ^ r)
            else stage1Wire mode base (2 ^ r) k side (j - 1) 14) 0 ≤ D_in + 1 + 12 * lvl + 6 := by
        split_ifs
        · dsimp only [base]
          omega
        · have := (hlay0 (j - 1) (by omega)).2
          omega
      have hc := ih (by omega) (2 * q + 1) hq2 1 (by decide) j hj
      rw [← h2k1] at hc
      dsimp only [base, k, node] at ha hb1 hc hfa ⊢
      omega
    dsimp only [csaNodeWire]
    rw [two_pow_mul_self, ite_eq_right (Nat.not_lt.mpr hge)]
    split_ifs
    · exact (hlay1 b hb).1
    · dsimp only [base]
      omega
    · exact (hlay1 (b - 1) (by omega)).2

private theorem depth_block_stage2_ripple (mode : ExtGateMode) {n r g D_in : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hC_sz : C.size ≤ 2 ^ r) (hg : g < C.size)
    (hchild : ∀ a : Fin (C.program.lines ⟨g, hg⟩).op.arity,
      (wireDepthsCode n (compileGates mode n r C)).getD
        (mapWirePow mode n r (2 ^ r) ((C.program.lines ⟨g, hg⟩).wires a).toNat) 0 ≤ D_in)
    (side : ℕ) (hside : side < 2) (b : ℕ) (hb : b < wordWidth r) :
    (wireDepthsCode n (compileGates mode n r C)).getD
      (stage2Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) b side 9) 0 ≤
      D_in + 30 * r + 10 := by
  set base := n + g * (4 * stagePow mode (2 ^ r))
  have hwfD := isCodeFrom_compileGates mode C hr
  have hg_lt : g < 2 ^ r := by omega
  have hfalse_d := depth_compiled_falseWire mode C hr hg_lt
  have hroot (word : ℕ) (hword : word < 2) (j : ℕ) (hj : j < wordWidth r) :
      (wireDepthsCode n (compileGates mode n r C)).getD
        (if word = 0 then stage1Wire mode base (2 ^ r) (2 ^ (2 * r) - 2) side j 24
          else if j = 0 then falseWire base (2 ^ r)
          else stage1Wire mode base (2 ^ r) (2 ^ (2 * r) - 2) side (j - 1) 29) 0 ≤
        D_in + 1 + 24 * r := by
    have h := depth_block_stage1_csa mode C hr hC_sz hg hchild side hside
      (2 * r) le_rfl 0 (by simp) word hword j hj
    rw [revHeapNode_top (by omega)] at h
    dsimp only [csaNodeWire] at h
    rw [two_pow_mul_self, ite_eq_right (by omega), Nat.add_sub_cancel_left] at h
    dsimp only [base] at h ⊢
    omega
  have hfa_step (k : ℕ) (hk : k < wordWidth r)
      (hC : (wireDepthsCode n (compileGates mode n r C)).getD
        (if k = 0 then falseWire base (2 ^ r)
          else stage2Wire mode base (2 ^ r) (k - 1) side 14) 0 ≤ D_in + 1 + 24 * r + 3 * k) :
      (wireDepthsCode n (compileGates mode n r C)).getD
        (stage2Wire mode base (2 ^ r) k side 9) 0 ≤ D_in + 1 + 24 * r + 3 * k + 6 ∧
      (wireDepthsCode n (compileGates mode n r C)).getD
        (stage2Wire mode base (2 ^ r) k side 14) 0 ≤ D_in + 1 + 24 * r + 3 * (k + 1) := by
    have hfa := depth_fullAdderGate hwfD (baseA := stage2Wire mode base (2 ^ r) k side 0)
      (by dsimp only [stage2Wire, base]; omega)
      (getElem?_compiled_stage2_fa mode C hr hg_lt hside hk)
    rw [stage2Wire_add, stage2Wire_add, Nat.zero_add, Nat.zero_add] at hfa
    have hA := by simpa only [↓reduceIte] using hroot 0 (by decide) k hk
    have hB := by simpa only [one_ne_zero, ↓reduceIte] using hroot 1 (by decide) k hk
    dsimp only [base] at hA hB hC hfa ⊢
    omega
  have hrip_c : ∀ k ≤ wordWidth r,
      (wireDepthsCode n (compileGates mode n r C)).getD
        (if k = 0 then falseWire base (2 ^ r)
          else stage2Wire mode base (2 ^ r) (k - 1) side 14) 0 ≤ D_in + 1 + 24 * r + 3 * k := by
    intro k hk
    induction k with
    | zero =>
      simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero]
      dsimp only [base]
      omega
    | succ k ih =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact (hfa_step k (by omega) (ih (by omega))).2
  have hsum := (hfa_step b hb (hrip_c b (by omega))).1
  dsimp only [wordWidth] at hb
  dsimp only [base] at hsum ⊢
  omega

private theorem depth_block_stage3_any_ge (mode : ExtGateMode) {n r g D_in : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hg_lt : g < 2 ^ r)
    (hsum_d : ∀ side < 2, ∀ b < wordWidth r,
      (wireDepthsCode n (compileGates mode n r C)).getD
        (stage2Wire mode (n + g * (4 * stagePow mode (2 ^ r))) (2 ^ r) b side 9) 0 ≤
        D_in + 30 * r + 10) :
    let base := n + g * (4 * stagePow mode (2 ^ r))
    (∀ side < 2, ∀ k ≤ wordWidth r,
      (wireDepthsCode n (compileGates mode n r C)).getD
        (if k = 0 then falseWire base (2 ^ r) else stage3Wire mode base (2 ^ r) (k - 1) side) 0 ≤
        D_in + 30 * r + 10 + k) ∧
    (∀ k ≤ wordWidth r,
      (wireDepthsCode n (compileGates mode n r C)).getD
        (if k = 0 then trueWire base (2 ^ r) else stage3Wire mode base (2 ^ r) (k - 1) 6) 0 ≤
        D_in + 30 * r + 12 + 4 * k) := by
  intro base
  have hq4 : 16 ≤ 2 ^ mode.qPad := by
    simpa using Nat.pow_le_pow_right two_pos mode.qPad_ge_four
  have hfalse_d := depth_compiled_falseWire mode C hr hg_lt
  have htrue_d := depth_compiled_trueWire mode C hr hg_lt
  refine ⟨fun side hside k hk => ?_, fun k hk => ?_⟩
  · induction k with
    | zero =>
      simp only [↓reduceIte, Nat.add_zero]
      dsimp only [base]
      omega
    | succ k ih =>
      have hget := getElem?_compiled_stage3_body mode C hr hg_lt (by omega : k < wordWidth r)
        (gloc := side) (by omega)
      have hd : (wireDepthsCode n (compileGates mode n r C)).getD
          (stage3Wire mode base (2 ^ r) k side) 0 =
          max ((wireDepthsCode n (compileGates mode n r C)).getD
            (stage2Wire mode base (2 ^ r) k side 9) 0)
            ((wireDepthsCode n (compileGates mode n r C)).getD
              (if k = 0 then falseWire base (2 ^ r)
                else stage3Wire mode base (2 ^ r) (k - 1) side) 0) + 1 := by
        rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl <;>
          · dsimp only [stage3BodyGate] at hget
            simp only [Nat.one_ne_zero, ↓reduceIte] at hget
            exact stage3_wd_or hr hget
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1 := hsum_d side hside k (by omega)
      have h2 := ih (by omega)
      dsimp only [base] at hd h1 h2 ⊢
      omega
  · induction k with
    | zero =>
      simp only [↓reduceIte, Nat.mul_zero, Nat.add_zero]
      dsimp only [base]
      omega
    | succ k ih =>
      have hg3 (gl : ℕ) (hgl : gl < 2 ^ mode.qPad) :=
        getElem?_compiled_stage3_body mode C hr hg_lt (by omega : k < wordWidth r) hgl
      have h2 := stage3_wd_not hr (hg3 2 (by omega))
      have h3 := stage3_wd_and hr (hg3 3 (by omega))
      have h4 := stage3_wd_or hr (hg3 4 (by omega))
      have h5 := stage3_wd_and hr (hg3 5 (by omega))
      have h6 := stage3_wd_or hr (hg3 6 (by omega))
      have hT := hsum_d 0 (by decide) k (by omega)
      have hF := hsum_d 1 (by decide) k (by omega)
      have hp := ih (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      dsimp only [base] at h2 h3 h4 h5 h6 hT hF hp ⊢
      omega

private theorem depth_block_le (mode : ExtGateMode) {n r g : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r)
    (hC_sz : C.size ≤ 2 ^ r) (hg : g < C.size) {D_in : ℕ}
    (hchild : ∀ a : Fin (C.program.lines ⟨g, hg⟩).op.arity,
      (wireDepthsCode n (compileGates mode n r C)).getD
        (mapWirePow mode n r (2 ^ r) ((C.program.lines ⟨g, hg⟩).wires a).toNat) 0 ≤ D_in) :
    (wireDepthsCode n (compileGates mode n r C)).getD (mapWirePow mode n r (2 ^ r) (n + g)) 0 ≤
      D_in + blockDepth mode r := by
  set base := n + g * (4 * stagePow mode (2 ^ r))
  set W := wordWidth r
  have hg_lt : g < 2 ^ r := by omega
  have hq4 : 16 ≤ 2 ^ mode.qPad := by
    simpa using Nat.pow_le_pow_right two_pos mode.qPad_ge_four
  have hsum_d (side : ℕ) (hside : side < 2) (b : ℕ) (hb : b < W) :=
    depth_block_stage2_ripple mode C hr hC_sz hg hchild side hside b hb
  obtain ⟨hany_d, hge_d⟩ := depth_block_stage3_any_ge mode C hr hg_lt hsum_d
  have hW_ne : W ≠ 0 := Nat.succ_ne_zero (2 * r)
  have hT_W := hany_d 0 (by decide) W le_rfl
  rw [ite_eq_right hW_ne] at hT_W
  have hge_W := hge_d W le_rfl
  rw [ite_eq_right hW_ne] at hge_W
  have hW_not (side : ℕ) (hside : side < 2) :
      (wireDepthsCode n (compileGates mode n r C)).getD
        (stage3Wire mode base (2 ^ r) W side) 0 ≤ D_in + 30 * r + 10 + W + 1 := by
    have hget := getElem?_compiled_stage3_rowW mode C hr hg_lt (gloc := side) (by omega)
    have h1 := hany_d side hside W le_rfl
    rw [ite_eq_right hW_ne] at h1
    rcases (by omega : side = 0 ∨ side = 1) with rfl | rfl <;>
      · dsimp only [stage3RowWGate] at hget
        simp only [Nat.one_ne_zero, ↓reduceIte] at hget
        have h2 := stage3_wd_not hr hget
        dsimp only [base, W] at h1 h2 ⊢
        omega
  have hW_2 : (wireDepthsCode n (compileGates mode n r C)).getD
      (stage3Wire mode base (2 ^ r) W 2) 0 + 1 ≤ D_in + blockDepth mode r := by
    have hget := getElem?_compiled_stage3_rowW mode C hr hg_lt (gloc := 2) (by omega)
    rcases extGateMode_cases mode with hmode | hmode | hmode | ⟨q', hmode⟩
    · rw [stage3RowWGate_two_maj hmode] at hget
      have h := stage3_wd_or hr hget
      rw [show blockDepth mode r = 38 * r + 18 by rw [hmode]; rfl]
      dsimp only [base, W, wordWidth] at h hge_W ⊢
      omega
    · rw [stage3RowWGate_two_mod0 hmode] at hget
      have h := stage3_wd_or hr hget
      rw [show blockDepth mode r = 38 * r + 18 by rw [hmode]; rfl]
      dsimp only [base, W, wordWidth] at h hT_W ⊢
      omega
    · rw [stage3RowWGate_two_mod1 hmode] at hget
      have h := stage3_wd_const hr hget
      rw [show blockDepth mode r = 38 * r + 18 by rw [hmode]; rfl]
      dsimp only [base, W] at h ⊢
      omega
    · have h := depth_stage3_mod_ge2 hmode C hr hg_lt (hsum_d 0 (by decide))
      rw [show blockDepth mode r = 30 * r + (2 * r + 1) * (q' + 6) + 14 by rw [hmode]; rfl]
      dsimp only [base, W, wordWidth] at h ⊢
      omega
  rw [show mapWirePow mode n r (2 ^ r) (n + g) = stage3Wire mode base (2 ^ r) W 3 by
    dsimp only [mapWirePow, stage3Wire, base, W, wordWidth]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    omega]
  have hget := getElem?_compiled_stage3_rowW mode C hr hg_lt (gloc := 3) (by omega)
  dsimp only [stage3RowWGate] at hget
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hget
  have hd := stage3_wd_and hr hget
  rw [max_self] at hd
  have hlo : D_in + 30 * r + 10 + W + 2 ≤ D_in + blockDepth mode r := by
    rcases mode with _ | _ | _ | q' <;> dsimp only [blockDepth, W, wordWidth] <;> nlinarith
  have hW0 := hW_not 0 (by decide)
  have hW1 := hW_not 1 (by decide)
  dsimp only [base, W] at hd hW_2 hT_W hW0 hW1 ⊢
  split_ifs at hd <;> omega

/-- **Multiplicative depth bound for `compiledCircuit`**:
`(compiledCircuit mode C hr hC_sz).depth ≤ blockDepth mode r * C.depth`. -/
theorem depth_compiledCircuit_le (mode : ExtGateMode) {n r : ℕ}
    (C : Circuit Unbounded.extSignature n 1) (hr : 3 ≤ r) (hC_sz : C.size ≤ 2 ^ r) :
    (compiledCircuit mode C hr hC_sz).depth ≤ blockDepth mode r * C.depth := by
  set D := compiledCircuit mode C hr hC_sz
  rw [← depthCode_code, code_compiledCircuit]
  simp only [depthCode, List.foldl_cons, List.foldl_nil, Nat.zero_max]
  have hwire : ∀ w : Wire n C.size,
      (wireDepthsCode n (compileGates mode n r C)).getD (mapWirePow mode n r (2 ^ r) w.toNat) 0 ≤
        blockDepth mode r * C.program.wireDepths w := by
    refine C.program.wire_induction (fun i => ?_) (fun g ih => ?_)
    · rw [Wire.toNat_input, Program.wireDepths_input, Nat.mul_zero]
      dsimp only [mapWirePow, wireDepthsCode]
      rw [ite_eq_left i.isLt, getD_evalCode_of_lt _ _ _ _ (by simp [i.isLt])]; simp
    · rw [Wire.toNat_gate]
      change (wireDepthsCode n (compileGates mode n r C)).getD
        (mapWirePow mode n r (2 ^ r) (n + g.val)) 0 ≤ blockDepth mode r * C.program.depths g
      have hchild : ∀ a : Fin (C.program.lines g).op.arity,
          (wireDepthsCode n (compileGates mode n r C)).getD
            (mapWirePow mode n r (2 ^ r) ((C.program.lines g).wires a).toNat) 0 ≤
            blockDepth mode r * (C.program.depths g - 1) := fun a =>
        (ih a).trans (Nat.mul_le_mul_left _ (by have := C.program.wireDepths_lines_lt g a; omega))
      exact (depth_block_le mode C hr hC_sz g.isLt hchild).trans_eq
        (by rw [← Nat.mul_add_one, Nat.sub_add_cancel (C.program.depths_pos g)])
  refine (hwire (C.outputs 0)).trans (Nat.mul_le_mul_left _ ?_)
  rw [← Circuit.depthWith_one, Circuit.depthWith_eq_sup]
  simpa only [Program.wireDepthsWith_one] using
    Finset.le_sup (f := fun j => Program.wireDepthsWith 1 C.program (C.outputs j))
      (Finset.mem_univ (0 : Fin 1))

/-! ### Part 7: Linear-workspace certificate for `blockGatePow` -/

section GateInSpace

attribute [local fun_prop] budget_decideAnd
  Boolean.unaryGate_inSpace Boolean.binaryGate_inSpace

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

@[local fun_prop]
private theorem fullAdderGate_inSpace {baseA a b c off : α → ℕ}
    (hbaseA : ComputableInSpaceWithOutput baseA encIn encNat Bs)
    (ha : ComputableInSpaceWithOutput a encIn encNat Bs)
    (hb : ComputableInSpaceWithOutput b encIn encNat Bs)
    (hc : ComputableInSpaceWithOutput c encIn encNat Bs)
    (hoff : ComputableInSpaceWithOutput off encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => fullAdderGate (baseA x) (a x) (b x) (c x) (off x))
      encIn encGate Bs := by
  unfold fullAdderGate
  refine budget_iteProp ?_ ?_ ?_ <;> space

@[local fun_prop]
private theorem stagePow_inSpace (mode : ExtGateMode) {powR : α → ℕ}
    (hpowR : ComputableInSpaceWithOutput powR encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => stagePow mode (powR x)) encIn encNat Bs := by
  space [stagePow]

@[local fun_prop]
private theorem mapWirePow_inSpace (mode : ExtGateMode) {n r powR v : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
      (hr : ComputableInSpaceWithOutput r encIn encNat Bs)
    (hpowR : ComputableInSpaceWithOutput powR encIn encNat Bs)
      (hv : ComputableInSpaceWithOutput v encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun x => mapWirePow mode (n x) (r x) (powR x) (v x)) encIn encNat Bs := by
  space [mapWirePow]

@[local fun_prop]
private theorem falseWire_inSpace {base powR : α → ℕ}
    (hb : ComputableInSpaceWithOutput base encIn encNat Bs)
      (hp : ComputableInSpaceWithOutput powR encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => falseWire (base x) (powR x)) encIn encNat Bs := by
  space [falseWire]

@[local fun_prop]
private theorem trueWire_inSpace {base powR : α → ℕ}
    (hb : ComputableInSpaceWithOutput base encIn encNat Bs)
      (hp : ComputableInSpaceWithOutput powR encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => trueWire (base x) (powR x)) encIn encNat Bs := by
  space [trueWire]

@[local fun_prop]
private theorem leafWire_inSpace {base powR side idx : α → ℕ}
    (hb : ComputableInSpaceWithOutput base encIn encNat Bs)
      (hp : ComputableInSpaceWithOutput powR encIn encNat Bs)
    (hs : ComputableInSpaceWithOutput side encIn encNat Bs)
      (hi : ComputableInSpaceWithOutput idx encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun x => leafWire (base x) (powR x) (side x) (idx x)) encIn encNat Bs := by
  space [leafWire]

@[local fun_prop]
private theorem stage1Wire_inSpace (mode : ExtGateMode) {base powR k side bit gate : α → ℕ}
    (hb : ComputableInSpaceWithOutput base encIn encNat Bs)
      (hp : ComputableInSpaceWithOutput powR encIn encNat Bs)
    (hk : ComputableInSpaceWithOutput k encIn encNat Bs)
      (hsi : ComputableInSpaceWithOutput side encIn encNat Bs)
    (hbi : ComputableInSpaceWithOutput bit encIn encNat Bs)
      (hga : ComputableInSpaceWithOutput gate encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun x => stage1Wire mode (base x) (powR x) (k x) (side x) (bit x) (gate x))
      encIn encNat Bs := by
  space [stage1Wire]

@[local fun_prop]
private theorem stage2Wire_inSpace (mode : ExtGateMode) {base powR bit side gate : α → ℕ}
    (hb : ComputableInSpaceWithOutput base encIn encNat Bs)
      (hp : ComputableInSpaceWithOutput powR encIn encNat Bs)
    (hbi : ComputableInSpaceWithOutput bit encIn encNat Bs)
      (hsi : ComputableInSpaceWithOutput side encIn encNat Bs)
    (hga : ComputableInSpaceWithOutput gate encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun x => stage2Wire mode (base x) (powR x) (bit x) (side x) (gate x))
      encIn encNat Bs := by
  space [stage2Wire]

@[local fun_prop]
private theorem stage3Wire_inSpace (mode : ExtGateMode) {base powR step gloc : α → ℕ}
    (hb : ComputableInSpaceWithOutput base encIn encNat Bs)
      (hp : ComputableInSpaceWithOutput powR encIn encNat Bs)
    (hsp : ComputableInSpaceWithOutput step encIn encNat Bs)
      (hgl : ComputableInSpaceWithOutput gloc encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => stage3Wire mode (base x) (powR x) (step x) (gloc x))
      encIn encNat Bs := by
  space [stage3Wire]

@[local fun_prop]
private theorem csaNodeWire_inSpace (mode : ExtGateMode) {base powR side nodeIdx word bit : α → ℕ}
    (hb : ComputableInSpaceWithOutput base encIn encNat Bs)
      (hp : ComputableInSpaceWithOutput powR encIn encNat Bs)
    (hsi : ComputableInSpaceWithOutput side encIn encNat Bs)
      (hni : ComputableInSpaceWithOutput nodeIdx encIn encNat Bs)
    (hwo : ComputableInSpaceWithOutput word encIn encNat Bs)
      (hbi : ComputableInSpaceWithOutput bit encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun x => csaNodeWire mode (base x) (powR x) (side x) (nodeIdx x) (word x) (bit x))
      encIn encNat Bs := by
  space [csaNodeWire]

@[local fun_prop]
private theorem modPrevWire_inSpace (mode : ExtGateMode) (q : ℕ) {base powR step u : α → ℕ}
    (hb : ComputableInSpaceWithOutput base encIn encNat Bs)
      (hp : ComputableInSpaceWithOutput powR encIn encNat Bs)
    (hsp : ComputableInSpaceWithOutput step encIn encNat Bs)
      (hu : ComputableInSpaceWithOutput u encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => modPrevWire mode (base x) (powR x) q (step x) (u x))
      encIn encNat Bs := by
  space [modPrevWire]

@[local fun_prop]
private theorem stage3ModGate_inSpace (mode : ExtGateMode) {base r powR step gloc : α → ℕ}
    (hb : ComputableInSpaceWithOutput base encIn encNat Bs)
      (hr : ComputableInSpaceWithOutput r encIn encNat Bs)
    (hp : ComputableInSpaceWithOutput powR encIn encNat Bs)
      (hsp : ComputableInSpaceWithOutput step encIn encNat Bs)
    (hgl : ComputableInSpaceWithOutput gloc encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun x => stage3ModGate mode (base x) (r x) (powR x) (step x) (gloc x))
      encIn encGate Bs := by
  cases mode with
  | maj => space [stage3ModGate]
  | mod q =>
    match q with
    | 0 | 1 | _ + 2 => space [stage3ModGate]

@[local fun_prop]
private theorem stage3BodyGate_inSpace (mode : ExtGateMode) {base r powR step gloc : α → ℕ}
    (hb : ComputableInSpaceWithOutput base encIn encNat Bs)
      (hr : ComputableInSpaceWithOutput r encIn encNat Bs)
    (hp : ComputableInSpaceWithOutput powR encIn encNat Bs)
      (hsp : ComputableInSpaceWithOutput step encIn encNat Bs)
    (hgl : ComputableInSpaceWithOutput gloc encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun x => stage3BodyGate mode (base x) (r x) (powR x) (step x) (gloc x))
      encIn encGate Bs := by
  space [stage3BodyGate]

@[local fun_prop]
private theorem stage3RowWGate_inSpace (mode : ExtGateMode) {base r powR kind gloc : α → ℕ}
    (hb : ComputableInSpaceWithOutput base encIn encNat Bs)
      (hr : ComputableInSpaceWithOutput r encIn encNat Bs)
    (hp : ComputableInSpaceWithOutput powR encIn encNat Bs)
      (hk : ComputableInSpaceWithOutput kind encIn encNat Bs)
    (hgl : ComputableInSpaceWithOutput gloc encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun x => stage3RowWGate mode (base x) (r x) (powR x) (kind x) (gloc x))
      encIn encGate Bs := by
  cases mode with
  | maj => space [stage3RowWGate]
  | mod q =>
    match q with
    | 0 | 1 | _ + 2 => space [stage3RowWGate]

@[local fun_prop]
private theorem stage3Gate_inSpace (mode : ExtGateMode) {base r powR kind step gloc : α → ℕ}
    (hb : ComputableInSpaceWithOutput base encIn encNat Bs)
      (hr : ComputableInSpaceWithOutput r encIn encNat Bs)
    (hp : ComputableInSpaceWithOutput powR encIn encNat Bs)
      (hk : ComputableInSpaceWithOutput kind encIn encNat Bs)
    (hsp : ComputableInSpaceWithOutput step encIn encNat Bs)
      (hgl : ComputableInSpaceWithOutput gloc encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun x => stage3Gate mode (base x) (r x) (powR x) (kind x) (step x) (gloc x))
      encIn encGate Bs := by
  space [stage3Gate]

/-- **Linear-workspace certificate for `blockGatePow`**: given inputs computable within workspace
budget `Bs`, `blockGatePow` is computable within budget `Bs`. -/
theorem blockGatePow_inSpace (mode : ExtGateMode) {n r powR g kind loc : α → ℕ} {edge : α → Bool}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hr : ComputableInSpaceWithOutput r encIn encNat Bs)
    (hpowR : ComputableInSpaceWithOutput powR encIn encNat Bs)
    (hg : ComputableInSpaceWithOutput g encIn encNat Bs)
    (hkind : ComputableInSpaceWithOutput kind encIn encNat Bs)
    (hedge : ComputableInSpaceWithOutput edge encIn encBool Bs)
    (hloc : ComputableInSpaceWithOutput loc encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun x => blockGatePow mode (n x) (r x) (powR x) (g x) (kind x) (edge x) (loc x))
      encIn encGate Bs := by
  space [blockGatePow]

end GateInSpace

end Cslib.Circuits.Boolean.DLOGTIMEUniformNC
