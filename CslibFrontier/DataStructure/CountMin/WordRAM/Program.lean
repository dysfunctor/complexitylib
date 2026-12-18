/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.ExactNotation
public import CslibFrontier.DataStructure.CountMin.WordRAM.Model
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Tactic.UpdateSimp

/-!
# Deterministic Word-RAM Count-Min sketch programs and `O(d)` execution bounds

This module implements the fixed, runtime-parameterized Word-RAM Count-Min sketch subroutine over
`Cslib.WordRAM.Basis.exact`:

* `allocSpanCode` (`8` instructions): reserves `[base, base + sketchSpace d M)` from runtime
  parameters `(d, w₀, M)` in `(rKey, rVal, rAns)` without writing memory.
* `initSetupCode` (`6` instructions): stores the 3-word header `[d, w₀, M]` at `base + 0..2`.
* `hashRowCode` (`10` instructions): loads row seed `b = mem[base + 3 + r]` and computes
  `counterAddr base d M r (multiplyShift w₀ M b x)` inline in `rTmp1` with no overflow whenever
  `0 < w₀`, `M ≤ w₀`, and `2 * w₀ ≤ w`.
* `opCode`: reads `(d, w₀, M)` from the 3-word header and dispatches on `rTag`:
  * `update(x, c)` (`rTag = 0`): updates all `d` rows in `17 * d + 19` instructions;
  * `query(x)` (`rTag = 1`): reads all `d` rows and maintains the running minimum in at most
    `20 * d + 19` instructions without mutating memory.
* `subroutineCode`: bundles the above into a single `SubroutineCode .exact 16 3` with only `1`
  persistent register (`rBase`).

## Main definitions

* `Cslib.DataStructure.CountMin.WordRAM.allocSpanCode`,
  `Cslib.DataStructure.CountMin.WordRAM.initSetupCode`,
  `Cslib.DataStructure.CountMin.WordRAM.loadHeaderCode`,
  `Cslib.DataStructure.CountMin.WordRAM.hashRowCode`,
  `Cslib.DataStructure.CountMin.WordRAM.updateLoopCode`,
  `Cslib.DataStructure.CountMin.WordRAM.queryLoopCode`,
  `Cslib.DataStructure.CountMin.WordRAM.opCode`,
  `Cslib.DataStructure.CountMin.WordRAM.subroutineCode`: fixed exact-basis machine code.
* `Cslib.DataStructure.CountMin.WordRAM.encodeOp`,
  `Cslib.DataStructure.CountMin.WordRAM.argMatch`,
  `Cslib.DataStructure.CountMin.WordRAM.decodeOp`,
  `Cslib.DataStructure.CountMin.WordRAM.opCharge`: operation calling convention and `O(d)` charge.

## Main results

* `Cslib.DataStructure.CountMin.WordRAM.allocSpanCode_exec`: `8`-instruction allocation span.
* `Cslib.DataStructure.CountMin.WordRAM.initSetupCode_exec`: `6`-instruction header setup.
* `Cslib.DataStructure.CountMin.WordRAM.opCode_spec`: worst-case `O(d)` execution of `update` and
  `query` for any fixed row-seed bank `s.seeds`, preserving `Rep` and footprint `Modifies`.

## References

* [G. Cormode, S. Muthukrishnan, *An Improved Data Stream Summary: The Count-Min Sketch and its
  Applications*, Sections 3 and 4.1][CormodeMuthukrishnan2005]
* [M. Dietzfelbinger, T. Hagerup, J. Katajainen, M. Penttonen, *A Reliable Randomized Algorithm
  for the Closest-Pair Problem*, Lemma 2.4][DietzfelbingerHagerupKatajainenPenttonen1997]
-/

@[expose] public section

namespace Cslib.DataStructure.CountMin.WordRAM

open Cslib.WordRAM Cslib.Probability

/-! ## Structured Word-RAM code over `Basis.exact` -/

/-- Compute `rBase ← rFrontier` and `rFrontier ← rFrontier + sketchSpace d M` in `8` instructions
from runtime parameters `(d, w₀, M)` in `(rKey, rVal, rAns)`. -/
def allocSpanCode : Code .exact rCM := ram_exact[
  rBase ← rFrontier;
  rOne ← #1;
  rTmp1 ← rOne <<< rAns;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rKey * rTmp1;
  rTmp2 ← #3;
  rTmp1 ← rTmp2 + rTmp1;
  rFrontier ← rBase + rTmp1 ]

/-- Store the 3-word header `[d, w₀, M]` at `base + 0..2` in `6` instructions. -/
def initSetupCode : Code .exact rCM := ram_exact[
  *rBase ← rKey;
  rOne ← #1;
  rTmp1 ← rBase + rOne;
  *rTmp1 ← rVal;
  rTmp1 ← rTmp1 + rOne;
  *rTmp1 ← rAns ]

/-- Read `[d, w₀, M]` from `mem[rBase + 0..2]` and precompute `rWidth = 2 ^ M`, `rShift = w₀ - M`,
`rMask = 2 ^ w₀ - 1`, `rRowPtr = counterBase base d`, and `rCur = 0` in `15` instructions. -/
def loadHeaderCode : Code .exact rCM := ram_exact[
  rZero ← #0;
  rOne ← #1;
  rD ← *rBase;
  rTmp1 ← rBase + rOne;
  rTmp2 ← *rTmp1;
  rTmp1 ← rTmp1 + rOne;
  rShift ← *rTmp1;
  rWidth ← rOne <<< rShift;
  rShift ← rTmp2 - rShift;
  rMask ← rOne <<< rTmp2;
  rMask ← rMask - rOne;
  rRowPtr ← #3;
  rRowPtr ← rBase + rRowPtr;
  rRowPtr ← rRowPtr + rD;
  rCur ← #0 ]

/-- Compute `rTmp1 ← counterAddr base d M rCur (multiplyShift w₀ M seed[rCur] rKey)` in `10`
instructions without touching any other register or mutating memory. -/
def hashRowCode : Code .exact rCM := ram_exact[
  rTmp1 ← #3;
  rTmp1 ← rBase + rTmp1;
  rTmp1 ← rTmp1 + rCur;
  rTmp1 ← *rTmp1;
  rTmp1 ← rTmp1 + rTmp1;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 * rKey;
  rTmp1 ← rTmp1 &&& rMask;
  rTmp1 ← rTmp1 >>> rShift;
  rTmp1 ← rRowPtr + rTmp1 ]

/-- Single update iteration: hash row `rCur`, add `rVal` to its bucket counter, and advance to the
next row (`15` instructions). -/
def updateBodyCode : Code .exact rCM := ram_exact[
  ⟪hashRowCode⟫;
  rTmp2 ← *rTmp1;
  rTmp2 ← rTmp2 + rVal;
  *rTmp1 ← rTmp2;
  rRowPtr ← rRowPtr + rWidth;
  rCur ← rCur + rOne ]

/-- Update loop across all `d` rows (`17 * d + 2` instructions). -/
def updateLoopCode : Code .exact rCM := ram_exact[
  while rCur < rD do [ ⟪updateBodyCode⟫ ] ]

/-- Single query iteration: hash row `rCur`, load its counter, fold into running minimum `rAns`,
and advance to the next row (`≤ 18` instructions). -/
def queryBodyCode : Code .exact rCM := ram_exact[
  ⟪hashRowCode⟫;
  rTmp2 ← *rTmp1;
  if rCur = rZero then [
    rAns ← rTmp2
  ] else [
    if rTmp2 < rAns then [
      rAns ← rTmp2
    ] else [
      rZero ← #0
    ]
  ];
  rRowPtr ← rRowPtr + rWidth;
  rCur ← rCur + rOne ]

/-- Query loop across all `d` rows (`≤ 20 * d + 2` instructions). -/
def queryLoopCode : Code .exact rCM := ram_exact[
  while rCur < rD do [ ⟪queryBodyCode⟫ ] ]

/-- Unified Count-Min operation dispatcher (`rTag = 0` for `update`, `rTag ≠ 0` for `query`). -/
def opCode : Code .exact rCM := ram_exact[
  ⟪loadHeaderCode⟫;
  if rTag = rZero then [
    ⟪updateLoopCode⟫;
    rAns ← #0
  ] else [
    ⟪queryLoopCode⟫
  ] ]

/-- Relocatable `SubroutineCode` for Count-Min sketches with `1` persistent register (`rBase`). -/
def subroutineCode : SubroutineCode .exact rCM 3 where
  allocSpan := allocSpanCode
  initSetup := initSetupCode
  code := opCode
  frontierReg := rFrontier
  baseReg := rBase
  initParams := ![rKey, rVal, rAns]
  curReg := rCur
  zeroReg := rZero
  oneReg := rOne
  incCur := .exactBin .add rCur rCur rOne
  input i := decide (i ≠ rBase)
  output := rAns

/-! ## Calling convention and `O(d)` charge -/

/-- Register encoding for `CountMinOp` arguments. -/
def encodeOp : CountMinOp → Fin rCM → ℕ
  | .update x c, i => if i = rTag then 0 else if i = rKey then x else if i = rVal then c else 0
  | .query x, i => if i = rTag then 1 else if i = rKey then x else 0

/-- Register precondition matching an operation's arguments. -/
def argMatch : CountMinOp → (Fin rCM → ℕ) → Prop
  | .update x c, regs => regs rTag = 0 ∧ regs rKey = x ∧ regs rVal = c
  | .query x, regs => regs rTag = 1 ∧ regs rKey = x

/-- Decode the operation result from the final register file. -/
def decodeOp : (o : CountMinOp) → (Fin rCM → ℕ) → Option o.Result
  | .update _ _, _ => some PUnit.unit
  | .query _, regs => some (regs rAns)

/-- Worst-case instruction budget per operation (`17 * d + 19` for `update`, `20 * d + 19` for
`query`). -/
def opCharge (d : ℕ) : CountMinOp → ℕ
  | .update _ _ => 17 * d + 19
  | .query _ => 20 * d + 19

/-! ## Running-minimum helper lemmas -/

/-- Left-associated running minimum over the first `k` values of `f` (meaningful for `k ≥ 1`). -/
private def minRows (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => f 0
  | k + 2 => min (minRows f (k + 1)) (f (k + 1))

private theorem minRows_succ_of_pos (f : ℕ → ℕ) {k : ℕ} (hk : 0 < k) :
    minRows f (k + 1) = min (minRows f k) (f k) := by
  cases k with
  | zero => omega
  | succ k => rfl

private theorem minRows_le {d : ℕ} (f : Fin d → ℕ) {k : ℕ} (hk : 0 < k) (hkd : k ≤ d)
    (r : Fin d) (hr : r.val < k) :
    minRows (fun i => if h : i < d then f ⟨i, h⟩ else 0) k ≤ f r := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hr0 : r = ⟨0, Nat.lt_of_lt_of_le hk hkd⟩ := Fin.ext (Nat.lt_one_iff.mp hr)
      rw [hr0]
      simp [minRows, Nat.lt_of_lt_of_le hk hkd]
    | succ k =>
      rw [minRows_succ_of_pos _ (Nat.succ_pos k)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
      · exact (min_le_left _ _).trans (ih (Nat.succ_pos k) (by omega) hlt)
      · have hrk : r = ⟨k + 1, by omega⟩ := Fin.ext heq
        rw [hrk]
        exact (min_le_right _ _).trans (by simp [show k + 1 < d by omega])

private theorem minRows_mem {d : ℕ} (f : Fin d → ℕ) {k : ℕ} (hk : 0 < k) (hkd : k ≤ d) :
    ∃ r : Fin d, r.val < k ∧ minRows (fun i => if h : i < d then f ⟨i, h⟩ else 0) k = f r := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      exact ⟨⟨0, by omega⟩, Nat.zero_lt_one, by simp [minRows, show 0 < d by omega]⟩
    | succ k =>
      rw [minRows_succ_of_pos _ (Nat.succ_pos k)]
      obtain ⟨r₀, hr₀, heq₀⟩ := ih (Nat.succ_pos k) (by omega)
      rcases min_cases (minRows (fun i => if h : i < d then f ⟨i, h⟩ else 0) (k + 1))
          (if h : k + 1 < d then f ⟨k + 1, h⟩ else 0) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · exact ⟨r₀, by omega, hmin.trans heq₀⟩
      · exact ⟨⟨k + 1, by omega⟩, Nat.lt_succ_self _,
          by simpa [show k + 1 < d by omega] using hmin⟩

private theorem minRows_eq_inf' {d : ℕ} [NeZero d] (f : Fin d → ℕ) :
    minRows (fun r => if h : r < d then f ⟨r, h⟩ else 0) d =
      Finset.univ.inf' Finset.univ_nonempty f := by
  obtain ⟨r, -, hr⟩ := minRows_mem f (NeZero.pos d) le_rfl
  exact le_antisymm
    (Finset.le_inf' _ _ fun i _ => minRows_le f (NeZero.pos d) le_rfl i i.isLt)
    (hr ▸ Finset.inf'_le f (Finset.mem_univ r))

/-! ## Execution proofs for allocation, setup, header loading, and row hashing -/

/-- `allocSpanCode` sets `rBase ← base` and `rFrontier ← base + sketchSpace d M` in `8`
instructions, preserving memory and `(rKey, rVal, rAns) = (d, w₀, M)`. -/
theorem allocSpanCode_exec {base d w₀ M w : ℕ} (hd_pos : 0 < d)
    (hfit : Fits w (base + sketchSpace d M))
    {x : Data rCM} (hfr : x.regs rFrontier = base)
    (hd : x.regs rKey = d) (hw0 : x.regs rVal = w₀) (hM_reg : x.regs rAns = M) :
    ∃ x₁, Exec w allocSpanCode x x₁ 8 ∧ x₁.mem = x.mem ∧
      x₁.regs rBase = base ∧ x₁.regs rFrontier = base + sketchSpace d M ∧
      x₁.regs rKey = d ∧ x₁.regs rVal = w₀ ∧ x₁.regs rAns = M := by
  have hsp : Fits w (base + (3 + d * (1 + 2 ^ M))) := hfit
  have hshift : 1 <<< M = 2 ^ M := by simp [Nat.shiftLeft_eq]
  wram_exec * [allocSpanCode, hshift]
  exact ⟨rfl, by wram_simp, by wram_simp [sketchSpace, Nat.add_comm (2 ^ M) 1],
    by wram_simp [hd], by wram_simp [hw0], by wram_simp [hM_reg]⟩

/-- `initSetupCode` stores `[d, w₀, M]` at `base + 0..2` in `6` instructions from any `w`-bounded
state `x`, preserving `y.Bounded w`, registers `rBase, rFrontier, rKey, rVal, rAns`, and all memory
outside `[base, base + 3)`. -/
theorem initSetupCode_exec {base d w₀ M w : ℕ}
    {x : Data rCM} (hbdd : x.Bounded w) (hb : x.regs rBase = base)
    (hfr : x.regs rFrontier = base + sketchSpace d M)
    (hd : x.regs rKey = d) (hw0 : x.regs rVal = w₀) (hM_reg : x.regs rAns = M) :
    ∃ y, Exec w initSetupCode x y 6 ∧ y.Bounded w ∧
      y.regs rBase = base ∧ y.regs rFrontier = base + sketchSpace d M ∧
      y.regs rKey = d ∧ y.regs rVal = w₀ ∧ y.regs rAns = M ∧
      y.mem base = d ∧ y.mem (base + 1) = w₀ ∧ y.mem (base + 2) = M ∧
      (∀ a, base + 3 ≤ a → y.mem a = x.mem a) ∧
      Modifies (Block.mk base (sketchSpace d M)).footprint x.mem y.mem := by
  have hsp : Fits w (base + (3 + d * (1 + 2 ^ M))) := hfr ▸ hbdd.1 rFrontier
  apply WP.Exact.exists_exec
  refine WP.Exact.bounded hbdd ?_
  wram_exec * [initSetupCode]
  intro hybdd
  refine ⟨rfl, hybdd, by wram_simp [hb], by wram_simp [hfr], by wram_simp [hd], by wram_simp [hw0],
    by wram_simp [hM_reg], by wram_simp, by wram_simp, by wram_simp,
    fun a ha => by wram_simp, fun a ha => ?_⟩
  simp only [Block.mem_footprint, Block.Owns, sketchSpace] at ha
  wram_simp

/-- `loadHeaderCode` loads `[d, w₀, M]` from `mem[base + 0..2]` and prepares loop constants in
`15` instructions without mutating memory. -/
private theorem loadHeaderCode_exec {base d w₀ M w : ℕ}
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    {x : Data rCM} (hb : x.regs rBase = base)
    (hd : x.mem base = d) (hw0 : x.mem (base + 1) = w₀) (hMm : x.mem (base + 2) = M) :
    ∃ y, Exec w loadHeaderCode x y 15 ∧ y.mem = x.mem ∧
      y.regs rBase = base ∧ y.regs rTag = x.regs rTag ∧
      y.regs rKey = x.regs rKey ∧ y.regs rVal = x.regs rVal ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rD = d ∧
      y.regs rWidth = 2 ^ M ∧ y.regs rShift = w₀ - M ∧ y.regs rMask = 2 ^ w₀ - 1 ∧
      y.regs rRowPtr = counterBase base d ∧ y.regs rCur = 0 := by
  have hsp : Fits w (base + (3 + d * (1 + 2 ^ M))) := hfit
  have hsM : 1 <<< M = 2 ^ M := by simp [Nat.shiftLeft_eq]
  have hsw0 : 1 <<< w₀ = 2 ^ w₀ := by simp [Nat.shiftLeft_eq]
  have hMm' : x.mem (base + 1 + 1) = M := by simpa only [Nat.add_assoc] using hMm
  wram_exec * [loadHeaderCode, hsM, hsw0]
  exact ⟨rfl, by wram_simp [hb], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp [counterBase], by wram_simp⟩

/-- `hashRowCode` computes `counterAddr base d M r (rowHash w₀ M hM (seeds ⟨r, hr⟩) key).val` into
`rTmp1` in `10` instructions, leaving every other register and all memory unchanged. -/
private theorem hashRowCode_exec {base d w₀ M w r : ℕ}
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    (hr : r < d) {seeds : Fin d → Fin (2 ^ (w₀ - 1))} {key : Fin (2 ^ w₀)} {x : Data rCM}
    (hb : x.regs rBase = base) (hcur : x.regs rCur = r) (hone : x.regs rOne = 1)
    (hkey : x.regs rKey = key.val) (hmask : x.regs rMask = 2 ^ w₀ - 1)
    (hshift : x.regs rShift = w₀ - M) (hrow : x.regs rRowPtr = counterBase base d + r * 2 ^ M)
    (hseed : x.mem (seedAddr base r) = (seeds ⟨r, hr⟩).val) :
    Exec w hashRowCode x
      (x.set rTmp1 (counterAddr base d M r (rowHash w₀ M hM (seeds ⟨r, hr⟩) key).val)) 10 := by
  set b := seeds ⟨r, hr⟩
  have hsp : Fits w (base + (3 + d * (1 + 2 ^ M))) := hfit
  have hsh : (((b.val + b.val + 1) * key.val) &&& (2 ^ w₀ - 1)) >>> (w₀ - M) =
      (rowHash w₀ M hM b key).val := by
    rw [Nat.and_two_pow_sub_one_eq_mod, ← two_mul, Nat.shiftRight_eq_div_pow]
    rfl
  have : counterBase base d + r * 2 ^ M + (rowHash w₀ M hM b key).val < base + sketchSpace d M :=
    counterAddr_lt_base_add_space hr (rowHash w₀ M hM b key).isLt
  have hseed' : x.mem (base + 3 + r) = b.val := hseed
  wram_exec * [hashRowCode, hsh]
  ext i : 2
  · fin_cases i <;> rfl
  · rfl

/-! ## Loop specifications for `update` and `query` -/

/-- Loop invariant for `updateLoopCode` after processing rows `0 .. k - 1`. -/
private structure UpdateInv (base d w₀ M w : ℕ) (hM : M ≤ w₀) (s : SketchState d w₀ M)
    (u : Fin (2 ^ w₀)) (c : ℕ) (mem₀ : ℕ → ℕ) (k : ℕ) (x : Data rCM) : Prop where
  k_le : k ≤ d
  base_eq : x.regs rBase = base
  key_eq : x.regs rKey = u.val
  val_eq : x.regs rVal = c
  one_eq : x.regs rOne = 1
  d_eq : x.regs rD = d
  mask_eq : x.regs rMask = 2 ^ w₀ - 1
  shift_eq : x.regs rShift = w₀ - M
  width_eq : x.regs rWidth = 2 ^ M
  rowPtr_eq : x.regs rRowPtr = counterBase base d + k * 2 ^ M
  cur_eq : x.regs rCur = k
  header_d : x.mem base = d
  header_w0 : x.mem (base + 1) = w₀
  header_M : x.mem (base + 2) = M
  seeds_mem : ∀ r : Fin d, x.mem (seedAddr base r.val) = (s.seeds r).val
  counters_mem : ∀ (r : Fin d) (j : Fin (2 ^ M)),
    x.mem (counterAddr base d M r.val j.val) =
      CountMin.get (CountMin.run (rowHashBank hM s.seeds) s.stream) r j +
        if r.val < k ∧ rowHash w₀ M hM (s.seeds r) u = j then c else 0
  modifies : Modifies (Block.mk base (sketchSpace d M)).footprint mem₀ x.mem

private theorem updateBodyCode_exec {base d w₀ M w k c : ℕ}
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    {s : SketchState d w₀ M} {u : Fin (2 ^ w₀)} {mem₀ : ℕ → ℕ} {x : Data rCM}
    (hmass : Fits w (CountMin.mass s.stream + c))
    (hinv : UpdateInv base d w₀ M w hM s u c mem₀ k x) (hk : k < d) :
    ∃ y, Exec w updateBodyCode x y 15 ∧
      UpdateInv base d w₀ M w hM s u c mem₀ (k + 1) y := by
  set j₀ : Fin (2 ^ M) := rowHash w₀ M hM (s.seeds ⟨k, hk⟩) u
  set old := CountMin.get (CountMin.run (rowHashBank hM s.seeds) s.stream) ⟨k, hk⟩ j₀
  have hhash := hashRowCode_exec hw₀ hM hw hfit hk hinv.base_eq hinv.cur_eq hinv.one_eq
    hinv.key_eq hinv.mask_eq hinv.shift_eq hinv.rowPtr_eq (hinv.seeds_mem ⟨k, hk⟩)
  have hmem_old : x.mem (counterAddr base d M k j₀.val) = old := by
    simpa [j₀, old] using hinv.counters_mem ⟨k, hk⟩ j₀
  have := CountMin.run_get_le_mass (rowHashBank hM s.seeds) s.stream ⟨k, hk⟩ j₀
  have := counterBase_add_mul_le (base := base) (M := M) (k := k + 1) hk
  have := sketchSpace_eq d M
  apply WP.Exact.exists_exec
  rw [updateBodyCode]
  refine WP.Exact.seq (WP.Exact.of_exec hhash ?_)
  wram_exec * []
  have hcb_le := counterBase_le_counterAddr base d M k j₀.val
  have hne_lt : ∀ a < counterBase base d, a ≠ counterAddr base d M k j₀.val := fun _ _ => by omega
  have hupd : ∀ a ≠ counterAddr base d M k j₀.val,
      Function.update x.mem (counterAddr base d M k j₀.val)
        (x.mem (counterAddr base d M k j₀.val) + c) a = x.mem a := fun _ _ => by update_simp
  struct_frame hinv
  · exact hk
  · wram_simp [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · exact (hupd _ (hne_lt base (by unfold counterBase; omega))).trans hinv.header_d
  · exact (hupd _ (hne_lt (base + 1) (by unfold counterBase; omega))).trans hinv.header_w0
  · exact (hupd _ (hne_lt (base + 2) (by unfold counterBase; omega))).trans hinv.header_M
  · exact (hupd _ (hne_lt _ (seedAddr_lt_counterBase r.isLt))).trans (hinv.seeds_mem r)
  · by_cases heq : counterAddr base d M r.val j.val = counterAddr base d M k j₀.val
    · obtain ⟨hrk, hjj⟩ := counterAddr_inj j.isLt j₀.isLt heq
      obtain rfl : r = ⟨k, hk⟩ := Fin.ext hrk
      obtain rfl : j = j₀ := Fin.ext hjj
      simpa [j₀, old] using congrArg (· + c) hmem_old
    · rw [Data.set_mem, Data.set_mem, Data.write_mem, Data.set_mem, Data.set_mem, Data.set_mem,
        hupd _ heq, hinv.counters_mem r j]
      have hnot : ¬(r.val = k ∧ rowHash w₀ M hM (s.seeds r) u = j) := by
        rintro ⟨hrk, rfl⟩
        obtain rfl : r = ⟨k, hk⟩ := Fin.ext hrk
        exact heq rfl
      have hiff : (r.val < k + 1 ∧ rowHash w₀ M hM (s.seeds r) u = j) ↔
          (r.val < k ∧ rowHash w₀ M hM (s.seeds r) u = j) :=
        ⟨fun ⟨h1, h2⟩ => ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) fun h => hnot ⟨h, h2⟩, h2⟩,
         fun ⟨h1, h2⟩ => ⟨Nat.lt_succ_of_lt h1, h2⟩⟩
      simp only [hiff]
  · rename_i ha _
    exact (hupd a fun h => ha (h ▸ counterAddr_mem_footprint hk j₀.isLt)).trans (hinv.modifies a ha)

private theorem updateLoopCode_exec {base d w₀ M w k c : ℕ}
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    {s : SketchState d w₀ M} {u : Fin (2 ^ w₀)} {mem₀ : ℕ → ℕ} {x : Data rCM}
    (hmass : Fits w (CountMin.mass s.stream + c))
    (hinv : UpdateInv base d w₀ M w hM s u c mem₀ k x) :
    ∃ y, Exec w updateLoopCode x y (17 * (d - k) + 2) ∧
      UpdateInv base d w₀ M w hM s u c mem₀ d y := by
  generalize hn : d - k = n
  induction n generalizing k x with
  | zero =>
    have hkd : k = d := by have := hinv.k_le; omega
    subst hkd
    refine ⟨x, .loop_exit (by simp [Cond.Holds, hinv.cur_eq, hinv.d_eq]), hinv⟩
  | succ n ih =>
    have hk : k < d := by omega
    obtain ⟨y₁, hbody, hinv₁⟩ := updateBodyCode_exec hw₀ hM hw hfit hmass hinv hk
    obtain ⟨y₂, hrest, hinv₂⟩ := ih hinv₁ (by omega)
    refine ⟨y₂, ?_, hinv₂⟩
    have hcond : (Cond.lt rCur rD).Holds x := by simp [Cond.Holds, hinv.cur_eq, hinv.d_eq, hk]
    have hiter : Exec w updateLoopCode x y₂ (15 + (17 * n + 2) + 2) :=
      Exec.loop_iter hcond hbody hrest
    simpa only [show 15 + (17 * n + 2) + 2 = 17 * (n + 1) + 2 by omega] using hiter

/-- Loop invariant for `queryLoopCode` after scanning rows `0 .. k - 1`. -/
private structure QueryInv (base d w₀ M w : ℕ) (hM : M ≤ w₀) (s : SketchState d w₀ M)
    (u : Fin (2 ^ w₀)) (mem₀ : ℕ → ℕ) (k : ℕ) (x : Data rCM) : Prop where
  k_le : k ≤ d
  mem_eq : x.mem = mem₀
  base_eq : x.regs rBase = base
  key_eq : x.regs rKey = u.val
  zero_eq : x.regs rZero = 0
  one_eq : x.regs rOne = 1
  d_eq : x.regs rD = d
  mask_eq : x.regs rMask = 2 ^ w₀ - 1
  shift_eq : x.regs rShift = w₀ - M
  width_eq : x.regs rWidth = 2 ^ M
  rowPtr_eq : x.regs rRowPtr = counterBase base d + k * 2 ^ M
  cur_eq : x.regs rCur = k
  ans_eq : 0 < k → x.regs rAns = minRows (fun r =>
    if h : r < d then CountMin.get (CountMin.run (rowHashBank hM s.seeds) s.stream) ⟨r, h⟩
      (rowHash w₀ M hM (s.seeds ⟨r, h⟩) u) else 0) k

private theorem queryBodyCode_exec {base d w₀ M w k : ℕ}
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    {s : SketchState d w₀ M} {u : Fin (2 ^ w₀)} {x₀ x : Data rCM}
    (hrep₀ : Rep base d w₀ M w hM s x₀)
    (hinv : QueryInv base d w₀ M w hM s u x₀.mem k x) (hk : k < d) :
    ∃ y, ExecWithin w queryBodyCode x y 18 ∧
      QueryInv base d w₀ M w hM s u x₀.mem (k + 1) y := by
  set f : ℕ → ℕ := fun r =>
    if h : r < d then CountMin.get (CountMin.run (rowHashBank hM s.seeds) s.stream) ⟨r, h⟩
      (rowHash w₀ M hM (s.seeds ⟨r, h⟩) u) else 0
  set j₀ : Fin (2 ^ M) := rowHash w₀ M hM (s.seeds ⟨k, hk⟩) u
  set v := CountMin.get (CountMin.run (rowHashBank hM s.seeds) s.stream) ⟨k, hk⟩ j₀
  have hhash := hashRowCode_exec hw₀ hM hw hfit hk hinv.base_eq hinv.cur_eq hinv.one_eq
    hinv.key_eq hinv.mask_eq hinv.shift_eq hinv.rowPtr_eq (hinv.mem_eq ▸ hrep₀.seeds_mem ⟨k, hk⟩)
  have hmem_v :
      x.mem (counterAddr base d M k (rowHash w₀ M hM (s.seeds ⟨k, hk⟩) u).val) = v := by
    rw [hinv.mem_eq]; exact hrep₀.counters_mem ⟨k, hk⟩ j₀
  have := CountMin.run_get_le_mass (rowHashBank hM s.seeds) s.stream ⟨k, hk⟩ j₀
  have := hrep₀.mass_fits
  have := counterBase_add_mul_le (base := base) (M := M) (k := k + 1) hk
  have := sketchSpace_eq d M
  have hv_f : v = f k := by simp [f, v, j₀, hk]
  apply WP.exists_execWithin
  rw [queryBodyCode]
  wram_call hhash.within
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · wram_exec * []
    struct_frame hinv
    · exact hk
    · wram_simp [Nat.zero_mul, Nat.one_mul]
    · intro _
      wram_simp
      simp [f, minRows, hv_f]
  · have hans : x.regs rAns = minRows f k := hinv.ans_eq hkpos
    wram_exec * []
    · struct_frame hinv
      · exact hk
      · wram_simp [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      · intro _
        wram_simp
        rw [show minRows _ (k + 1) = minRows f (k + 1) from rfl,
          minRows_succ_of_pos _ hkpos, ← hv_f, min_eq_right (by omega)]
    · struct_frame hinv
      · exact hk
      · wram_simp [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      · intro _
        wram_simp [hans]
        rw [show minRows _ (k + 1) = minRows f (k + 1) from rfl,
          minRows_succ_of_pos _ hkpos, ← hv_f, min_eq_left (by omega)]

private theorem queryLoopCode_exec {base d w₀ M w k : ℕ}
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    {s : SketchState d w₀ M} {u : Fin (2 ^ w₀)} {x₀ x : Data rCM}
    (hrep₀ : Rep base d w₀ M w hM s x₀)
    (hinv : QueryInv base d w₀ M w hM s u x₀.mem k x) :
    ∃ y, ExecWithin w queryLoopCode x y (20 * (d - k) + 2) ∧
      QueryInv base d w₀ M w hM s u x₀.mem d y := by
  have hle := hinv.k_le
  unfold queryLoopCode
  wram_loop_count (QueryInv base d w₀ M w hM s u x₀.mem) limit d cost 18 [hinv.cur_eq, hinv.d_eq]
  · intro k hk v m _ hI
    wram_call (queryBodyCode_exec hw₀ hM hw hfit hrep₀ hI hk) with z hIz
    exact ⟨le_rfl, hIz.cur_eq, hIz⟩
  · intro v m _ hI
    exact ⟨by omega, hI⟩

/-! ## Unified operation theorem (`opCode_spec`) -/

/-- **Worst-case `O(d)` execution of `opCode`**: on any valid Count-Min representation `Rep`
(for arbitrary fixed row seeds `s.seeds`), `opCode` executes `update(x, c)` in `17 * d + 19`
instructions and `query(x)` in at most `20 * d + 19` instructions, matching `stepFn hM s o`
identically and modifying only `[base, base + sketchSpace d M)`. -/
theorem opCode_spec {base d w₀ M w : ℕ} [NeZero d]
    (hw₀ : 0 < w₀) (hM : M ≤ w₀) (hw : 2 * w₀ ≤ w) (hfit : Fits w (base + sketchSpace d M))
    {s : SketchState d w₀ M} {x : Data rCM} (o : CountMinOp)
    (hr : Rep base d w₀ M w hM s x)
    (hv : (spec w d w₀ M hM).valid s o) (harg : argMatch o x.regs) :
    ∃ y n, Exec w opCode x y n ∧ n ≤ opCharge d o ∧
      decodeOp o y.regs = some (stepFn hM s o).2 ∧
      Rep base d w₀ M w hM (stepFn hM s o).1 y ∧
      Modifies (Block.mk base (sketchSpace d M)).footprint x.mem y.mem := by
  obtain ⟨x₁, hhdr, hmem₁, hb₁, htag₁, hkey₁, hval₁, hzero₁, hone₁, hd₁, hwidth₁, hshift₁,
    hmask₁, hrow₁, hcur₁⟩ :=
    loadHeaderCode_exec hw₀ hM hw hfit hr.base_eq hr.header_d hr.header_w0 hr.header_M
  cases o with
  | update keyVal c =>
    obtain ⟨hkey_lt, hmass_fit⟩ := hv
    obtain ⟨htag0, hkey0, hval0⟩ := harg
    let u : Fin (2 ^ w₀) := ⟨keyVal, hkey_lt⟩
    have hinv0 : UpdateInv base d w₀ M w hM s u c x.mem 0 x₁ :=
      ⟨Nat.zero_le d, hb₁, hkey₁.trans hkey0, hval₁.trans hval0, hone₁, hd₁, hmask₁, hshift₁,
        hwidth₁, by simpa using hrow₁, hcur₁, hmem₁.symm ▸ hr.header_d,
        hmem₁.symm ▸ hr.header_w0, hmem₁.symm ▸ hr.header_M,
        fun r => hmem₁.symm ▸ hr.seeds_mem r,
        fun r j => by simp [hmem₁, hr.counters_mem r j], hmem₁ ▸ Modifies.refl _ _⟩
    obtain ⟨y₁, hloop, hinvd⟩ := updateLoopCode_exec hw₀ hM hw hfit hmass_fit hinv0
    have hzeroAns : Exec w (Code.op (B := .exact) (.const rAns 0)) y₁ (y₁.set rAns 0) 1 :=
      .op (by simp [Op.eval, Data.put_of_fits (fits_zero w)])
    have hcond : (Cond.eq rTag rZero).Holds x₁ := by simp [Cond.Holds, htag₁, htag0, hzero₁]
    have hfull' : Exec w opCode x (y₁.set rAns 0) (15 + (17 * (d - 0) + 2 + 1 + 1)) :=
      hhdr.seq (.branch_pos hcond (hloop.seq hzeroAns))
    have hfull : Exec w opCode x (y₁.set rAns 0) (15 + (17 * d + 2 + 1 + 1)) := by
      simpa only [Nat.sub_zero] using hfull'
    refine ⟨y₁.set rAns 0, _, hfull, by simp [opCharge]; omega, by simp [decodeOp, stepFn, hkey_lt],
      ?_, hinvd.modifies⟩
    have hstep_eq : (stepFn hM s (.update keyVal c)).1 = ⟨s.seeds, s.stream ++ [(u, c)]⟩ := by
      simp [stepFn, hkey_lt, u]
    rw [hstep_eq]
    refine ⟨hfull.within.bounded hr.bounded, by wram_simp [hinvd.base_eq],
      hinvd.header_d, hinvd.header_w0, hinvd.header_M, hinvd.seeds_mem, fun r j => ?_,
      by simpa [CountMin.mass_append] using hmass_fit⟩
    rw [CountMin.run_append_singleton, CountMin.get_update]
    have hc := hinvd.counters_mem r j
    simp only [r.isLt, true_and] at hc
    exact hc
  | query keyVal =>
    have hkey_lt : keyVal < 2 ^ w₀ := hv
    obtain ⟨htag1, hkey0⟩ := harg
    let u : Fin (2 ^ w₀) := ⟨keyVal, hkey_lt⟩
    have hinv0 : QueryInv base d w₀ M w hM s u x.mem 0 x₁ :=
      ⟨Nat.zero_le d, hmem₁, hb₁, hkey₁.trans hkey0, hzero₁, hone₁, hd₁, hmask₁, hshift₁,
        hwidth₁, by simpa using hrow₁, hcur₁, fun h => (Nat.not_lt_zero 0 h).elim⟩
    obtain ⟨y, ⟨n, hn, hloop⟩, hinvd⟩ := queryLoopCode_exec hw₀ hM hw hfit hr hinv0
    have hcond : ¬(Cond.eq rTag rZero).Holds x₁ := by simp [Cond.Holds, htag₁, htag1, hzero₁]
    have hfull : Exec w opCode x y (15 + (n + 2)) := hhdr.seq (.branch_neg hcond hloop)
    refine ⟨y, 15 + (n + 2), hfull, by simp [opCharge]; omega, ?_, ?_,
      hinvd.mem_eq ▸ Modifies.refl _ _⟩
    · simp only [decodeOp, stepFn, hkey_lt, ↓reduceDIte, Option.some.injEq]
      rw [hinvd.ans_eq (NeZero.pos d)]
      exact minRows_eq_inf'
        (f := fun r : Fin d => CountMin.get (CountMin.run (rowHashBank hM s.seeds) s.stream) r
          (rowHash w₀ M hM (s.seeds r) u))
    · simp only [stepFn, hkey_lt, ↓reduceDIte]
      exact hr.congr (by rw [hinvd.base_eq, hr.base_eq]) (fun _ _ => by rw [hinvd.mem_eq])
        (hfull.within.bounded hr.bounded)

end Cslib.DataStructure.CountMin.WordRAM
