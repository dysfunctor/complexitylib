/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalDirectoryCheck
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalEncPrimitives
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalGatherBridges
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalDirectoryCheck
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalEncPrimitives
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalGatherBridges
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalCoefficient
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFreeDiagramWindow

/-!
# Fixed-before-`n` WordRAM per-vertex gather kernels (`D4a`)

This module implements and certifies the four fixed-before-`n` WordRAM subroutines that construct
the dynamic per-vertex buffers of each local job in `LocalDirectoryGather` (`D4b`):

1. `GatherHalo.code` (`Code .exact 12`): reads `haloLen` 3-word affine-XOR entries
   `(staticBase, xorRow, stride)` and writes `cB[cBBase + staticBase + (xorRow ^^^ sVal) * stride]`
   into `admBuf`, matching `orbitHaloWords`.
2. `GatherRecv.code` (`Code .exact 16`): reads `numSides` 2-word XOR entries `(arcBase, xorMask)`,
   computes `arcIdx = arcBase + (xorMask ^^^ sVal)`, and copies `qDir` directory bits plus
   `widthArr[arcIdx]` payload bits from `startArr[arcIdx]` into `recvBuf`, matching
   `DirectoryTape.recvList`.
3. `WriteShiftDelim.code` (`Code .exact 10`): writes `delimit (List.ofFn (f s))` for any
   `IsPrefixZeroEmbed f` directly from `(prefixZeros, r, sVal)`.
4. `ComputeWindowRanges.code` (`Code .exact 21`), `EmitFreeWindow.code` (`Code .exact 19`), and
   `WriteFreeWindow.code` (`Code .exact 23`): given a 20-word static `WindowCfg` record in memory
   and a cursor-zero bucket index `ℓ`, computes `(first, count, baseL, lenL, baseG, lenG, qOff,
   qLen)` using `FindLeafLoop` and writes `eFreeWindowParamsBin (freeWindowForLane ... ℓ)` into
   `dst`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing Turing.MultiTapeTM Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Jobs.Writer
open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Arithmetic.ParseTable

/-! ### Helper lemmas for `Fin.natAdd` / `Fin.castLE` register framing and exact arithmetic -/

/-- When a callee runs on registers `k .. k + m - 1` via `Fin.natAdd k`, every caller register
`< k` is preserved verbatim. -/
theorem extend_natAdd_lt {k m : ℕ} (y : Data m) (x : Data (k + m)) (j : Fin (k + m))
    (hj : j.val < k) : (y.extend (Fin.natAdd k) x).regs j = x.regs j := by
  apply Data.extend_regs_of_notMem
  rintro ⟨i, hi⟩
  have hval : k + i.val = j.val := congrArg Fin.val hi
  omega

/-- Reading a callee register `Fin.natAdd k i` after `Data.extend (Fin.natAdd k)` returns
`y.regs i`. -/
theorem extend_natAdd_apply {k m : ℕ} (y : Data m) (x : Data (k + m)) (i : Fin m) :
    (y.extend (Fin.natAdd k) x).regs (Fin.natAdd k i) = y.regs i :=
  Data.extend_regs_of_eq (Fin.natAdd_injective m k) y x i _ rfl

theorem extend_castLE_apply {m n : ℕ} (h : m ≤ n) (y : Data m) (x : Data n) (i : Fin m) :
    (y.extend (Fin.castLE h) x).regs (Fin.castLE h i) = y.regs i :=
  Data.extend_regs_of_eq (Fin.castLE_injective h) y x i _ rfl

theorem extend_castLE_ge {m n : ℕ} (h : m ≤ n) (y : Data m) (x : Data n) (j : Fin n)
    (hj : m ≤ j.val) : (y.extend (Fin.castLE h) x).regs j = x.regs j :=
  Data.extend_castLE_regs_of_le y x j hj

/-- Convenience wrapper for `CopyBits.exec_dst` producing `MemBits`. -/
theorem copyBits_exec_bits {w : ℕ} (src0 dst0 : ℕ) (bits : List Bool) (x : Data 6)
    (hSrc : x.regs CopyBits.src = src0) (hDst : x.regs CopyBits.dst = dst0)
    (hRem : x.regs CopyBits.rem = bits.length)
    (hMem : MemBits x.mem src0 bits)
    (hFitSrc : Fits w (src0 + bits.length)) (hFitDst : Fits w (dst0 + bits.length))
    (hDisj : src0 + bits.length ≤ dst0 ∨ dst0 + bits.length ≤ src0)
    (h1 : Fits w 1) :
    ∃ y, ExecWithin w CopyBits.code x y (CopyBits.ticks bits.length) ∧
      y.regs CopyBits.dst = dst0 + bits.length ∧
      MemBits y.mem dst0 bits ∧
      (∀ a, a < dst0 ∨ dst0 + bits.length ≤ a → y.mem a = x.mem a) := by
  obtain ⟨y, hRun, hDy, hCopy, hFr⟩ :=
    CopyBits.exec_dst src0 dst0 bits.length x hSrc hDst hRem hFitSrc hFitDst hDisj h1
  exact ⟨y, hRun, hDy, fun i => (hCopy i.val i.isLt).trans (hMem i), hFr⟩

/-- Saturating subtraction `d ← a - b` in exact-basis WordRAM (returns `0` when `a < b`). -/
private def satSub {r : ℕ} (d a b : Fin r) : Code .exact r :=
  .branch (.lt a b) (.op (.const d 0)) (.op (.exactBin .sub d a b))

private theorem satSub_exec {r w : ℕ} (d a b : Fin r) (x : Data r)
    (h0 : Fits w 0) (hFit : Fits w (x.regs a - x.regs b)) :
    ExecWithin w (satSub d a b) x (x.set d (x.regs a - x.regs b)) 3 := by
  wram_exec [satSub, h0, hFit]
  rw [Nat.sub_eq_zero_of_le hc.le]

/-- In-place minimum `d ← min b d` in exact-basis WordRAM. -/
private def minInPlace {r : ℕ} (d b : Fin r) : Code .exact r :=
  .branch (.lt b d) (.op (.copy d b)) (.op (.copy d d))

private theorem minInPlace_exec {r w : ℕ} (d b : Fin r) (x : Data r) :
    ExecWithin w (minInPlace d b) x (x.set d (min (x.regs b) (x.regs d))) 3 := by
  wram_exec [minInPlace]
  · rw [min_eq_left hc.le]
  · rw [min_eq_right (Nat.le_of_not_lt hc)]

/-- In-place maximum `d ← max d b` in exact-basis WordRAM. -/
private def maxInPlace {r : ℕ} (d b : Fin r) : Code .exact r :=
  .branch (.lt d b) (.op (.copy d b)) (.op (.copy d d))

private theorem maxInPlace_exec {r w : ℕ} (d b : Fin r) (x : Data r) :
    ExecWithin w (maxInPlace d b) x (x.set d (max (x.regs d) (x.regs b))) 3 := by
  wram_exec [maxInPlace]
  · rw [max_eq_right hc.le]
  · rw [max_eq_left (Nat.le_of_not_lt hc)]

/-! ### Part 1: `GatherHalo` (`Code .exact 12`) -/

namespace GatherHalo

abbrev tblPtr : Fin 12 := 0
abbrev cBBase : Fin 12 := 1
abbrev sVal : Fin 12 := 2
abbrev dst : Fin 12 := 3
abbrev rem : Fin 12 := 4
abbrev zero : Fin 12 := 5
abbrev one : Fin 12 := 6
abbrev baseR : Fin 12 := 7
abbrev xRow : Fin 12 := 8
abbrev strideR : Fin 12 := 9
abbrev tmp : Fin 12 := 10
abbrev unused : Fin 12 := 11

private def init : Code .exact 12 :=
  ram_exact[zero ← #0; one ← #1]

private def body : Code .exact 12 :=
  ram_exact[baseR ← *tblPtr; tblPtr ← tblPtr + one;
    xRow ← *tblPtr; tblPtr ← tblPtr + one;
    strideR ← *tblPtr; tblPtr ← tblPtr + one;
    tmp ← xRow ^^^ sVal; tmp ← tmp * strideR;
    tmp ← baseR + tmp; tmp ← cBBase + tmp;
    tmp ← *tmp; *dst ← tmp; dst ← dst + one; rem ← rem - one]

/-- Copy `rem` affine-XOR halo entries from `cBBase` into `dst`, advancing `dst` by `rem`. -/
def code : Code .exact 12 :=
  .seq init (.loop (.lt zero rem) body)

/-- Tick budget for gathering `len` halo words. -/
def ticks (len : ℕ) : ℕ := 16 * len + 4

theorem exec {w : ℕ} (tblBase cB0 s0 dst0 : ℕ) (entries : List (ℕ × ℕ × ℕ)) (x : Data 12)
    (hTbl : x.regs tblPtr = tblBase) (hCB : x.regs cBBase = cB0)
    (hS : x.regs sVal = s0) (hDst : x.regs dst = dst0) (hRem : x.regs rem = entries.length)
    (hEntries : ∀ i : Fin entries.length,
      x.mem (tblBase + 3 * i.val) = entries[i.val].1 ∧
      x.mem (tblBase + 3 * i.val + 1) = entries[i.val].2.1 ∧
      x.mem (tblBase + 3 * i.val + 2) = entries[i.val].2.2)
    (hFitTbl : Fits w (tblBase + 3 * entries.length))
    (hFitDst : Fits w (dst0 + entries.length))
    (hFitXor : ∀ e ∈ entries, Fits w (e.2.1 ^^^ s0))
    (hFitAddr : ∀ e ∈ entries, Fits w (cB0 + (e.1 + (e.2.1 ^^^ s0) * e.2.2)))
    (hDisjTbl : tblBase + 3 * entries.length ≤ dst0 ∨ dst0 + entries.length ≤ tblBase)
    (hDisjCB : ∀ e ∈ entries,
      cB0 + (e.1 + (e.2.1 ^^^ s0) * e.2.2) < dst0 ∨
      dst0 + entries.length ≤ cB0 + (e.1 + (e.2.1 ^^^ s0) * e.2.2))
    (hFit1 : Fits w 1) :
    ∃ y, ExecWithin w code x y (ticks entries.length) ∧
      y.regs dst = dst0 + entries.length ∧
      (∀ i : Fin entries.length,
        y.mem (dst0 + i.val) =
          x.mem (cB0 + (entries[i.val].1 + (entries[i.val].2.1 ^^^ s0) * entries[i.val].2.2))) ∧
      (∀ a, a < dst0 ∨ dst0 + entries.length ≤ a → y.mem a = x.mem a) := by
  have h0 : Fits w 0 := hFit1.of_le (by decide)
  have hInit : ∃ z0, ExecWithin w init x z0 2 ∧
      z0.mem = x.mem ∧ z0.regs tblPtr = tblBase ∧ z0.regs cBBase = cB0 ∧
      z0.regs sVal = s0 ∧ z0.regs dst = dst0 ∧ z0.regs rem = entries.length ∧
      z0.regs zero = 0 ∧ z0.regs one = 1 := by
    wram_exec [init, h0, hFit1]
    exact ⟨rfl, hTbl, hCB, hS, hDst, hRem, rfl, rfl⟩
  obtain ⟨z0, hRun0, hm0, hT0, hC0, hS0, hD0, hR0, hZ0, hO0⟩ := hInit
  suffices hLoop : ∀ k ≤ entries.length, ∀ z : Data 12,
      z.regs tblPtr = tblBase + 3 * k → z.regs cBBase = cB0 → z.regs sVal = s0 →
      z.regs dst = dst0 + k → z.regs rem = entries.length - k →
      z.regs zero = 0 → z.regs one = 1 →
      (∀ i : Fin entries.length, i.val < k →
        z.mem (dst0 + i.val) =
          x.mem (cB0 + (entries[i.val].1 + (entries[i.val].2.1 ^^^ s0) * entries[i.val].2.2))) →
      (∀ a, a < dst0 ∨ dst0 + k ≤ a → z.mem a = x.mem a) →
      ∃ y, ExecWithin w (.loop (.lt zero rem) body) z y (16 * (entries.length - k) + 2) ∧
        y.regs dst = dst0 + entries.length ∧
        (∀ i : Fin entries.length,
          y.mem (dst0 + i.val) =
            x.mem (cB0 + (entries[i.val].1 + (entries[i.val].2.1 ^^^ s0) * entries[i.val].2.2))) ∧
        (∀ a, a < dst0 ∨ dst0 + entries.length ≤ a → y.mem a = x.mem a) by
    obtain ⟨y, hRunL, hDy, hOutY, hFrY⟩ := hLoop 0 (Nat.zero_le _) z0
      (by simpa using hT0) hC0 hS0 (by simpa using hD0) (by simpa using hR0) hZ0 hO0
      (fun _ hi => by omega) (fun a _ => congrFun hm0 a)
    exact ⟨y, (hRun0.seq hRunL).mono (by unfold ticks; omega), hDy, hOutY, hFrY⟩
  intro k hk
  induction hdiff : entries.length - k generalizing k with
  | zero =>
    intro z _ _ _ hdz hrz hz _ hPrev hFr
    have hkeq : k = entries.length := by omega
    rw [hkeq] at hdz hPrev hFr
    refine ⟨z, (ExecWithin.loop_exit ?_).mono (by omega), hdz, fun i => hPrev i i.isLt, hFr⟩
    change ¬z.regs zero < z.regs rem; rw [hz, hrz]; simp
  | succ d ih =>
    intro z htz hcz hsz hdz hrz hz ho hPrev hFr
    have hklt : k < entries.length := by omega
    have hgo : (Cond.lt zero rem).Holds z := by
      change z.regs zero < z.regs rem; rw [hz, hrz]; exact Nat.succ_pos d
    set e := entries[k]
    have heMem : e ∈ entries := List.getElem_mem hklt
    have hE1 : z.mem (tblBase + 3 * k) = e.1 := by
      rw [hFr _ (by rcases hDisjTbl with h | h <;> omega)]; exact (hEntries ⟨k, hklt⟩).1
    have hE2 : z.mem (tblBase + 3 * k + 1) = e.2.1 := by
      rw [hFr _ (by rcases hDisjTbl with h | h <;> omega)]; exact (hEntries ⟨k, hklt⟩).2.1
    have hE3 : z.mem (tblBase + 3 * k + 2) = e.2.2 := by
      rw [hFr _ (by rcases hDisjTbl with h | h <;> omega)]; exact (hEntries ⟨k, hklt⟩).2.2
    have hCBAt : z.mem (cB0 + (e.1 + (e.2.1 ^^^ s0) * e.2.2)) =
        x.mem (cB0 + (e.1 + (e.2.1 ^^^ s0) * e.2.2)) :=
      hFr _ (by rcases hDisjCB e heMem with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
    have hFitA := hFitAddr e heMem
    have hFitP : Fits w ((e.2.1 ^^^ s0) * e.2.2) := hFitA.of_le (by omega)
    have hFitS : Fits w (e.1 + (e.2.1 ^^^ s0) * e.2.2) := hFitA.of_le (by omega)
    have hFitT3 : Fits w (tblBase + 3 * k + 1 + 1 + 1) := hFitTbl.of_le (by omega)
    have hFitD1 : Fits w (dst0 + k + 1) := hFitDst.of_le (by omega)
    have hStep : ∃ z', ExecWithin w body z z' 14 ∧
        z'.regs tblPtr = tblBase + 3 * (k + 1) ∧ z'.regs cBBase = cB0 ∧ z'.regs sVal = s0 ∧
        z'.regs dst = dst0 + (k + 1) ∧ z'.regs rem = d ∧
        z'.regs zero = 0 ∧ z'.regs one = 1 ∧
        z'.mem (dst0 + k) = x.mem (cB0 + (e.1 + (e.2.1 ^^^ s0) * e.2.2)) ∧
        ∀ a, a ≠ dst0 + k → z'.mem a = z.mem a := by
      wram_exec [body, htz, hcz, hsz, hdz, hrz, hz, ho, hE1, hE2, hE3, hCBAt,
        hFitXor e heMem, hFitP, hFitS, hFitA, hFitT3, hFitD1]
      refine ⟨?_, hcz, hsz, rfl, rfl, hz, ho, ?_, fun a hne => ?_⟩
      · change tblBase + 3 * k + 1 + 1 + 1 = _
        omega
      · simp [Data.set, Data.write]
      · simp only [Data.set, Data.write, Function.update_of_ne hne]
    obtain ⟨z', hRunB, ht', hc', hs', hd', hr', hz', ho', hmK, hFr'⟩ := hStep
    have hPrev' : ∀ i : Fin entries.length, i.val < k + 1 →
        z'.mem (dst0 + i.val) =
          x.mem (cB0 + (entries[i.val].1 + (entries[i.val].2.1 ^^^ s0) * entries[i.val].2.2)) := by
      intro i hi
      by_cases hik : i.val = k
      · have hEqE : entries[i.val] = e := by simp only [e, hik]
        rw [hEqE, hik]; exact hmK
      · rw [hFr' _ (by omega)]; exact hPrev i (by omega)
    have hFrAll : ∀ a, a < dst0 ∨ dst0 + (k + 1) ≤ a → z'.mem a = x.mem a := fun a ha =>
      (hFr' a (by rcases ha with h | h <;> omega)).trans
        (hFr a (by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]))
    obtain ⟨y, hRunRest, hDy, hOutY, hFrY⟩ :=
      ih (k + 1) (by omega) (by omega) z' ht' hc' hs' hd' hr' hz' ho' hPrev' hFrAll
    exact ⟨y, (ExecWithin.loop_iter hgo hRunB hRunRest).mono (by omega), hDy, hOutY, hFrY⟩

end GatherHalo

/-! ### Part 2: `GatherRecv` (`Code .exact 16`) -/

namespace GatherRecv

abbrev tblPtr : Fin 16 := 0
abbrev dirBase : Fin 16 := 1
abbrev payBase : Fin 16 := 2
abbrev widthArr : Fin 16 := 3
abbrev startArr : Fin 16 := 4
abbrev qDir : Fin 16 := 5
abbrev sVal : Fin 16 := 6
abbrev dst : Fin 16 := 7
abbrev rem : Fin 16 := 8
abbrev zero : Fin 16 := 9
-- Callee registers `10..15` (`Fin.natAdd 10` of `CopyBits`'s `Fin 6`)
abbrev cpSrc : Fin 16 := 10
abbrev cpDst : Fin 16 := 11
abbrev cpRem : Fin 16 := 12
abbrev cpOne : Fin 16 := 13
abbrev cpZero : Fin 16 := 14
abbrev cpTmp : Fin 16 := 15

private def embCopy : Fin 6 → Fin 16 := Fin.natAdd 10

private def copySub : Code .exact 16 :=
  CopyBits.code.rename embCopy

private def init : Code .exact 16 :=
  ram_exact[zero ← #0]

private def prepDir : Code .exact 16 :=
  ram_exact[cpOne ← #1;
    cpSrc ← *tblPtr;
    cpTmp ← tblPtr + cpOne; cpTmp ← *cpTmp;
    cpTmp ← cpTmp ^^^ sVal;
    cpTmp ← cpSrc + cpTmp;
    cpSrc ← cpTmp * qDir;
    cpSrc ← dirBase + cpSrc;
    cpDst ← dst;
    cpRem ← qDir]

private def prepPay : Code .exact 16 :=
  ram_exact[dst ← cpDst;
    cpOne ← #1;
    cpSrc ← *tblPtr; tblPtr ← tblPtr + cpOne;
    cpTmp ← *tblPtr; tblPtr ← tblPtr + cpOne;
    rem ← rem - cpOne;
    cpTmp ← cpTmp ^^^ sVal;
    cpTmp ← cpSrc + cpTmp;
    cpSrc ← widthArr + cpTmp; cpRem ← *cpSrc;
    cpSrc ← startArr + cpTmp; cpSrc ← *cpSrc;
    cpSrc ← payBase + cpSrc;
    cpDst ← dst]

private def finishIter : Code .exact 16 :=
  ram_exact[dst ← cpDst]

private def body : Code .exact 16 :=
  .seq prepDir (.seq copySub (.seq prepPay (.seq copySub finishIter)))

/-- Gather `rem` directory blocks `(dirWord ++ payloadSlice)` into `dst`, advancing `dst`. -/
def code : Code .exact 16 :=
  .seq init (.loop (.lt zero rem) body)

/-- Tick budget for gathering blocks with directory width `q` and payload widths `ws`. -/
def ticks (q : ℕ) (ws : List ℕ) : ℕ :=
  (ws.map fun len => 7 * q + 7 * len + 36).sum + 3

private theorem body_exec {w : ℕ} (tCur dir0 pay0 wArr0 stArr0 q s0 dCur remN : ℕ)
    (e1 e2 : ℕ) (dirB payB : List Bool) (wVal stVal : ℕ) (z : Data 16)
    (ht : z.regs tblPtr = tCur) (hd : z.regs dirBase = dir0)
    (hp : z.regs payBase = pay0) (hwA : z.regs widthArr = wArr0)
    (hstA : z.regs startArr = stArr0) (hq : z.regs qDir = q)
    (hs : z.regs sVal = s0) (hdz : z.regs dst = dCur)
    (hrz : z.regs rem = remN + 1) (hzz : z.regs zero = 0)
    (hE1 : z.mem tCur = e1) (hE2 : z.mem (tCur + 1) = e2)
    (hDL : dirB.length = q) (hPL : payB.length = wVal)
    (hDirMem : MemBits z.mem (dir0 + (e1 + (e2 ^^^ s0)) * q) dirB)
    (hPayMem : MemBits z.mem (pay0 + stVal) payB)
    (hWAt : z.mem (wArr0 + (e1 + (e2 ^^^ s0))) = wVal)
    (hStAt : z.mem (stArr0 + (e1 + (e2 ^^^ s0))) = stVal)
    (hTblBelow : tCur + 2 ≤ dCur)
    (hDirBelow : dir0 + (e1 + (e2 ^^^ s0)) * q + q ≤ dCur)
    (hPayBelow : pay0 + stVal + wVal ≤ dCur)
    (hArrBelow : wArr0 + (e1 + (e2 ^^^ s0)) < dCur ∧ stArr0 + (e1 + (e2 ^^^ s0)) < dCur)
    (hFitT2 : Fits w (tCur + 2)) (hFitRem : Fits w remN)
    (hFitArc : Fits w (e1 + (e2 ^^^ s0)))
    (hFitDir : Fits w (dir0 + (e1 + (e2 ^^^ s0)) * q + q))
    (hFitPay : Fits w (pay0 + stVal + wVal))
    (hFitArr : Fits w (wArr0 + (e1 + (e2 ^^^ s0))) ∧ Fits w (stArr0 + (e1 + (e2 ^^^ s0))))
    (hFitDst : Fits w (dCur + (q + wVal))) (hFit1 : Fits w 1) :
    ∃ z5, ExecWithin w body z z5 (7 * q + 7 * wVal + 34) ∧
      z5.regs tblPtr = tCur + 2 ∧ z5.regs dirBase = dir0 ∧ z5.regs payBase = pay0 ∧
      z5.regs widthArr = wArr0 ∧ z5.regs startArr = stArr0 ∧ z5.regs qDir = q ∧
      z5.regs sVal = s0 ∧ z5.regs dst = dCur + (q + wVal) ∧
      z5.regs rem = remN ∧ z5.regs zero = 0 ∧
      MemBits z5.mem dCur (dirB ++ payB) ∧
      (∀ a, a < dCur ∨ dCur + (q + wVal) ≤ a → z5.mem a = z.mem a) := by
  have hEmbInj : Function.Injective embCopy := Fin.natAdd_injective 6 10
  have hFitT1 : Fits w (tCur + 1) := hFitT2.of_le (by omega)
  have hFitT2' : Fits w (tCur + 1 + 1) := hFitT2.of_le (by omega)
  have hFitXor : Fits w (e2 ^^^ s0) := hFitArc.of_le (by omega)
  have hFitMulQ : Fits w ((e1 + (e2 ^^^ s0)) * q) := hFitDir.of_le (by omega)
  have hFitDirSrc : Fits w (dir0 + (e1 + (e2 ^^^ s0)) * q) := hFitDir.of_le (by omega)
  have hFitPaySrc : Fits w (pay0 + stVal) := hFitPay.of_le (by omega)
  have hP1 : ∃ z1, ExecWithin w prepDir z z1 10 ∧
      z1.mem = z.mem ∧ (∀ j : Fin 16, j.val < 10 → z1.regs j = z.regs j) ∧
      z1.regs cpSrc = dir0 + (e1 + (e2 ^^^ s0)) * q ∧ z1.regs cpDst = dCur ∧ z1.regs cpRem = q := by
    wram_exec [prepDir, ht, hd, hq, hs, hdz, hE1, hE2, hFit1, hFitT1, hFitXor, hFitArc,
      hFitMulQ, hFitDirSrc]
    refine ⟨rfl, fun j hj => ?_, rfl, rfl, rfl⟩
    have ne (i : Fin 16) (hi : 10 ≤ i.val := by decide) : j ≠ i := by omega
    simp only [Data.set, Function.update_of_ne (ne cpSrc), Function.update_of_ne (ne cpDst),
      Function.update_of_ne (ne cpRem), Function.update_of_ne (ne cpOne),
      Function.update_of_ne (ne cpTmp)]
  obtain ⟨z1, hRun1, hm1, hLow1, hcSrc1, hcDst1, hcRem1⟩ := hP1
  obtain ⟨yD, hRun2raw, hDyD, hBitsD, hFrD⟩ :=
    copyBits_exec_bits (w := w) (dir0 + (e1 + (e2 ^^^ s0)) * q) dCur dirB (z1.comap embCopy)
      hcSrc1 hcDst1 (hcRem1.trans hDL.symm)
      (fun i => by change z1.mem _ = _; rw [hm1]; exact hDirMem i)
      (by rw [hDL]; exact hFitDir) (by rw [hDL]; exact hFitDst.of_le (by omega))
      (Or.inl (by rw [hDL]; exact hDirBelow)) hFit1
  have hRun2 : ExecWithin w copySub z1 (yD.extend embCopy z1) (CopyBits.ticks q) := by
    rw [← hDL]; exact hRun2raw.rename hEmbInj
  set z2 : Data 16 := yD.extend embCopy z1
  have hm2D : ∀ a, a < dCur ∨ dCur + q ≤ a → z2.mem a = z.mem a := fun a ha => by
    change yD.mem a = z.mem a
    have h1 : yD.mem a = z1.mem a := hFrD a (by rw [hDL]; exact ha)
    rw [h1, hm1]
  have hLow2 : ∀ j : Fin 16, j.val < 10 → z2.regs j = z.regs j := fun j hj =>
    (extend_natAdd_lt yD z1 j hj).trans (hLow1 j hj)
  have hcDst2 : z2.regs cpDst = dCur + q := by
    rw [show z2.regs cpDst = yD.regs CopyBits.dst from
      Data.extend_regs_of_eq hEmbInj yD z1 CopyBits.dst cpDst rfl, hDyD, hDL]
  have hE1_2 : z2.mem tCur = e1 := (hm2D _ (Or.inl (by omega))).trans hE1
  have hE2_2 : z2.mem (tCur + 1) = e2 := (hm2D _ (Or.inl (by omega))).trans hE2
  have hWAt2 : z2.mem (wArr0 + (e1 + (e2 ^^^ s0))) = wVal :=
    (hm2D _ (Or.inl hArrBelow.1)).trans hWAt
  have hStAt2 : z2.mem (stArr0 + (e1 + (e2 ^^^ s0))) = stVal :=
    (hm2D _ (Or.inl hArrBelow.2)).trans hStAt
  have hP3 : ∃ z3, ExecWithin w prepPay z2 z3 15 ∧
      z3.mem = z2.mem ∧
      z3.regs tblPtr = tCur + 2 ∧ z3.regs dirBase = dir0 ∧ z3.regs payBase = pay0 ∧
      z3.regs widthArr = wArr0 ∧ z3.regs startArr = stArr0 ∧ z3.regs qDir = q ∧
      z3.regs sVal = s0 ∧ z3.regs dst = dCur + q ∧ z3.regs rem = remN ∧ z3.regs zero = 0 ∧
      z3.regs cpSrc = pay0 + stVal ∧ z3.regs cpDst = dCur + q ∧ z3.regs cpRem = wVal := by
    have ht2 : z2.regs tblPtr = tCur := (hLow2 tblPtr (by decide)).trans ht
    have hd2 : z2.regs dirBase = dir0 := (hLow2 dirBase (by decide)).trans hd
    have hp2 : z2.regs payBase = pay0 := (hLow2 payBase (by decide)).trans hp
    have hw2 : z2.regs widthArr = wArr0 := (hLow2 widthArr (by decide)).trans hwA
    have hst2 : z2.regs startArr = stArr0 := (hLow2 startArr (by decide)).trans hstA
    have hq2 : z2.regs qDir = q := (hLow2 qDir (by decide)).trans hq
    have hs2 : z2.regs sVal = s0 := (hLow2 sVal (by decide)).trans hs
    have hr2 : z2.regs rem = remN + 1 := (hLow2 rem (by decide)).trans hrz
    have hz2 : z2.regs zero = 0 := (hLow2 zero (by decide)).trans hzz
    wram_exec [prepPay, ht2, hd2, hp2, hw2, hst2, hq2, hs2, hr2, hz2, hcDst2,
      hE1_2, hE2_2, hWAt2, hStAt2, hFit1, hFitT2', hFitRem, hFitXor, hFitArc,
      hFitArr.1, hFitArr.2, hFitPaySrc]
    exact ⟨rfl, rfl, hd2, hp2, hw2, hst2, hq2, hs2, rfl, rfl, hz2, rfl, rfl, rfl⟩
  obtain ⟨z3, hRun3, hm3, ht3, hd3, hp3, hw3, hst3, hq3, hs3, _, hr3, hz3,
    hcSrc3, hcDst3, hcRem3⟩ := hP3
  obtain ⟨yP, hRun4raw, hDyP, hBitsP, hFrP⟩ :=
    copyBits_exec_bits (w := w) (pay0 + stVal) (dCur + q) payB (z3.comap embCopy)
      hcSrc3 hcDst3 (hcRem3.trans hPL.symm)
      (fun i => by
        change z3.mem _ = _; rw [hm3, hm2D _ (Or.inl (by have := i.isLt; omega))]; exact hPayMem i)
      (by rw [hPL]; exact hFitPay) (by rw [hPL]; exact hFitDst.of_le (by omega))
      (Or.inl (by rw [hPL]; omega)) hFit1
  have hRun4 : ExecWithin w copySub z3 (yP.extend embCopy z3) (CopyBits.ticks wVal) := by
    rw [← hPL]; exact hRun4raw.rename hEmbInj
  set z4 : Data 16 := yP.extend embCopy z3
  have hcDst4 : z4.regs cpDst = dCur + q + wVal := by
    rw [show z4.regs cpDst = yP.regs CopyBits.dst from
      Data.extend_regs_of_eq hEmbInj yP z3 CopyBits.dst cpDst rfl, hDyP, hPL]
  have keep (i : Fin 16) (hi : i.val < 10 := by decide) : z4.regs i = z3.regs i :=
    extend_natAdd_lt yP z3 i hi
  let z5 := z4.set dst (z4.regs cpDst)
  have hRun5 : ExecWithin w finishIter z4 z5 1 := ExecWithin.copy
  have hMem5 : z5.mem = yP.mem := rfl
  refine ⟨z5,
    (hRun1.seq (hRun2.seq (hRun3.seq (hRun4.seq hRun5)))).mono (by unfold CopyBits.ticks; omega),
    (keep tblPtr).trans ht3, (keep dirBase).trans hd3, (keep payBase).trans hp3,
    (keep widthArr).trans hw3, (keep startArr).trans hst3, (keep qDir).trans hq3,
    (keep sVal).trans hs3, hcDst4.trans (Nat.add_assoc ..), (keep rem).trans hr3,
    (keep zero).trans hz3, ?_, ?_⟩
  · refine memBits_append ?_ (by rw [hMem5, hDL]; exact hBitsP)
    exact memBits_congr hBitsD fun a _ ha2 => by
      rw [hMem5]
      have h1 : yP.mem a = z3.mem a := hFrP a (Or.inl (by rw [hDL] at ha2; omega))
      rw [h1, hm3]; rfl
  · intro a ha
    rw [hMem5]
    have h1 : yP.mem a = z3.mem a := hFrP a (by
      rw [hPL]; rcases ha with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    rw [h1, hm3]
    exact hm2D a (by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])

theorem exec {w : ℕ} (tblBase dir0 pay0 wArr0 stArr0 q s0 dst0 : ℕ)
    (entries : List (ℕ × ℕ)) (dirBits : ℕ → List Bool) (payBits : ℕ → List Bool)
    (wFn stFn : ℕ → ℕ) (x : Data 16)
    (hTbl : x.regs tblPtr = tblBase) (hDir : x.regs dirBase = dir0)
    (hPay : x.regs payBase = pay0) (hWArr : x.regs widthArr = wArr0)
    (hStArr : x.regs startArr = stArr0) (hQ : x.regs qDir = q)
    (hS : x.regs sVal = s0) (hDst : x.regs dst = dst0) (hRem : x.regs rem = entries.length)
    (hEntries : ∀ i : Fin entries.length,
      x.mem (tblBase + 2 * i.val) = entries[i.val].1 ∧
      x.mem (tblBase + 2 * i.val + 1) = entries[i.val].2)
    (hDirLen : ∀ e ∈ entries, (dirBits (e.1 + (e.2 ^^^ s0))).length = q)
    (hPayLen : ∀ e ∈ entries, (payBits (e.1 + (e.2 ^^^ s0))).length = wFn (e.1 + (e.2 ^^^ s0)))
    (hDirMem : ∀ e ∈ entries,
      MemBits x.mem (dir0 + (e.1 + (e.2 ^^^ s0)) * q) (dirBits (e.1 + (e.2 ^^^ s0))))
    (hPayMem : ∀ e ∈ entries,
      MemBits x.mem (pay0 + stFn (e.1 + (e.2 ^^^ s0))) (payBits (e.1 + (e.2 ^^^ s0))))
    (hWMem : ∀ e ∈ entries, x.mem (wArr0 + (e.1 + (e.2 ^^^ s0))) = wFn (e.1 + (e.2 ^^^ s0)))
    (hStMem : ∀ e ∈ entries, x.mem (stArr0 + (e.1 + (e.2 ^^^ s0))) = stFn (e.1 + (e.2 ^^^ s0)))
    (hFitTbl : Fits w (tblBase + 2 * entries.length))
    (hFitDir : ∀ e ∈ entries, Fits w (dir0 + (e.1 + (e.2 ^^^ s0)) * q + q))
    (hFitPay : ∀ e ∈ entries,
      Fits w (pay0 + stFn (e.1 + (e.2 ^^^ s0)) + wFn (e.1 + (e.2 ^^^ s0))))
    (hFitArr : ∀ e ∈ entries,
      Fits w (wArr0 + (e.1 + (e.2 ^^^ s0))) ∧ Fits w (stArr0 + (e.1 + (e.2 ^^^ s0))))
    (hFitArc : ∀ e ∈ entries, Fits w (e.1 + (e.2 ^^^ s0)))
    (hFitDst : Fits w (dst0 + (entries.flatMap fun e =>
      dirBits (e.1 + (e.2 ^^^ s0)) ++ payBits (e.1 + (e.2 ^^^ s0))).length))
    (hTblBelow : tblBase + 2 * entries.length ≤ dst0)
    (hDirBelow : ∀ e ∈ entries, dir0 + (e.1 + (e.2 ^^^ s0)) * q + q ≤ dst0)
    (hPayBelow : ∀ e ∈ entries,
      pay0 + stFn (e.1 + (e.2 ^^^ s0)) + wFn (e.1 + (e.2 ^^^ s0)) ≤ dst0)
    (hArrBelow : ∀ e ∈ entries,
      wArr0 + (e.1 + (e.2 ^^^ s0)) < dst0 ∧ stArr0 + (e.1 + (e.2 ^^^ s0)) < dst0)
    (hFit1 : Fits w 1) :
    let outBits :=
      entries.flatMap fun e => dirBits (e.1 + (e.2 ^^^ s0)) ++ payBits (e.1 + (e.2 ^^^ s0))
    let ws := entries.map fun e => wFn (e.1 + (e.2 ^^^ s0))
    ∃ y, ExecWithin w code x y (ticks q ws) ∧
      y.regs dst = dst0 + outBits.length ∧
      MemBits y.mem dst0 outBits ∧
      (∀ a, a < dst0 ∨ dst0 + outBits.length ≤ a → y.mem a = x.mem a) := by
  dsimp only
  have h0 : Fits w 0 := hFit1.of_le (by decide)
  have hInit : ∃ z0, ExecWithin w init x z0 1 ∧
      z0.mem = x.mem ∧ z0.regs tblPtr = tblBase ∧ z0.regs dirBase = dir0 ∧
      z0.regs payBase = pay0 ∧ z0.regs widthArr = wArr0 ∧ z0.regs startArr = stArr0 ∧
      z0.regs qDir = q ∧ z0.regs sVal = s0 ∧ z0.regs dst = dst0 ∧
      z0.regs rem = entries.length ∧ z0.regs zero = 0 := by
    wram_exec [init, h0]
    exact ⟨rfl, hTbl, hDir, hPay, hWArr, hStArr, hQ, hS, hDst, hRem, rfl⟩
  obtain ⟨z0, hRun0, hm0, hT0, hD0, hP0, hW0, hSt0, hQ0, hS0, hDst0, hR0, hZ0⟩ := hInit
  suffices hLoop : ∀ (es : List (ℕ × ℕ)) (tCur dCur : ℕ) (z : Data 16),
      z.regs tblPtr = tCur → z.regs dirBase = dir0 → z.regs payBase = pay0 →
      z.regs widthArr = wArr0 → z.regs startArr = stArr0 → z.regs qDir = q →
      z.regs sVal = s0 → z.regs dst = dCur → z.regs rem = es.length → z.regs zero = 0 →
      (∀ a < dst0, z.mem a = x.mem a) →
      dst0 ≤ dCur →
      (∀ i : Fin es.length, x.mem (tCur + 2 * i.val) = es[i.val].1 ∧
        x.mem (tCur + 2 * i.val + 1) = es[i.val].2) →
      (∀ e ∈ es, e ∈ entries) →
      tCur + 2 * es.length ≤ dst0 →
      Fits w (tCur + 2 * es.length) →
      Fits w (dCur + (es.flatMap fun e =>
        dirBits (e.1 + (e.2 ^^^ s0)) ++ payBits (e.1 + (e.2 ^^^ s0))).length) →
      ∃ y, ExecWithin w (.loop (.lt zero rem) body) z y
          (((es.map fun e => wFn (e.1 + (e.2 ^^^ s0))).map fun len => 7 * q + 7 * len + 36).sum +
            2) ∧
        y.regs dst = dCur + (es.flatMap fun e =>
          dirBits (e.1 + (e.2 ^^^ s0)) ++ payBits (e.1 + (e.2 ^^^ s0))).length ∧
        MemBits y.mem dCur (es.flatMap fun e =>
          dirBits (e.1 + (e.2 ^^^ s0)) ++ payBits (e.1 + (e.2 ^^^ s0))) ∧
        (∀ a, a < dCur ∨ dCur + (es.flatMap fun e =>
          dirBits (e.1 + (e.2 ^^^ s0)) ++ payBits (e.1 + (e.2 ^^^ s0))).length ≤ a →
          y.mem a = z.mem a) by
    obtain ⟨y, hRunL, hDy, hBitsY, hFrY⟩ := hLoop entries tblBase dst0 z0 hT0 hD0 hP0 hW0 hSt0 hQ0
      hS0 hDst0 hR0 hZ0 (fun a _ => congrFun hm0 a) le_rfl hEntries (fun _ h => h)
      hTblBelow hFitTbl hFitDst
    exact ⟨y, (hRun0.seq hRunL).mono (by unfold ticks; omega), hDy, hBitsY,
      fun a ha => (hFrY a ha).trans (congrFun hm0 a)⟩
  intro es
  induction es with
  | nil =>
    intro tCur dCur z _ _ _ _ _ _ _ hdz hrz hzz _ _ _ _ _ _ _
    refine ⟨z, (ExecWithin.loop_exit ?_).mono (by simp), by simpa using hdz,
      memBits_nil z.mem dCur, fun _ _ => rfl⟩
    change ¬z.regs zero < z.regs rem; rw [hzz, hrz]; simp
  | cons e rest ih =>
    intro tCur dCur z ht hd hp hwA hstA hq hs hdz hrz hzz hBelow hdGe hEnt hSub hTB hFT hFD
    have hgo : (Cond.lt zero rem).Holds z := by
      change z.regs zero < z.regs rem; rw [hzz, hrz]; simp
    have heIn : e ∈ entries := hSub e (List.mem_cons_self ..)
    set arcIdx := e.1 + (e.2 ^^^ s0)
    have hDL : (dirBits arcIdx).length = q := hDirLen e heIn
    have hPL : (payBits arcIdx).length = wFn arcIdx := hPayLen e heIn
    have hRestLen :
        ((e :: rest).flatMap fun e' =>
          dirBits (e'.1 + (e'.2 ^^^ s0)) ++ payBits (e'.1 + (e'.2 ^^^ s0))).length =
        q + wFn arcIdx +
          (rest.flatMap fun e' =>
            dirBits (e'.1 + (e'.2 ^^^ s0)) ++ payBits (e'.1 + (e'.2 ^^^ s0))).length := by
      simp only [List.flatMap_cons, List.length_append]
      dsimp only [arcIdx] at hDL hPL ⊢
      rw [hDL, hPL]
    have hE1 : z.mem tCur = e.1 :=
      (hBelow _ (by simp only [List.length_cons] at hTB; omega)).trans
        (by simpa using (hEnt ⟨0, Nat.zero_lt_succ _⟩).1)
    have hE2 : z.mem (tCur + 1) = e.2 :=
      (hBelow _ (by simp only [List.length_cons] at hTB; omega)).trans
        (by simpa using (hEnt ⟨0, Nat.zero_lt_succ _⟩).2)
    obtain ⟨z5, hBodyRun, ht5, hd5, hp5, hw5, hst5, hq5, hs5, hdz5, hr5, hz5, hBits5, hFrZ5⟩ :=
      body_exec tCur dir0 pay0 wArr0 stArr0 q s0 dCur rest.length e.1 e.2
        (dirBits arcIdx) (payBits arcIdx) (wFn arcIdx) (stFn arcIdx) z
        ht hd hp hwA hstA hq hs hdz hrz hzz hE1 hE2 hDL hPL
        (fun i => (hBelow _ (by
            have := i.isLt; have := hDirBelow e heIn; dsimp [arcIdx] at *; omega)).trans
          (hDirMem e heIn i))
        (fun i => (hBelow _ (by
            have := i.isLt; have := hPayBelow e heIn; dsimp [arcIdx] at *; omega)).trans
          (hPayMem e heIn i))
        ((hBelow _ (hArrBelow e heIn).1).trans (hWMem e heIn))
        ((hBelow _ (hArrBelow e heIn).2).trans (hStMem e heIn))
        (by simp only [List.length_cons] at hTB; omega)
        (by have := hDirBelow e heIn; dsimp [arcIdx] at *; omega)
        (by have := hPayBelow e heIn; dsimp [arcIdx] at *; omega)
        ⟨by have := (hArrBelow e heIn).1; omega, by have := (hArrBelow e heIn).2; omega⟩
        (hFT.of_le (by simp only [List.length_cons]; omega))
        (hFT.of_le (by simp only [List.length_cons]; omega))
        (hFitArc e heIn) (hFitDir e heIn) (hFitPay e heIn) (hFitArr e heIn)
        (hFD.of_le (by rw [hRestLen]; omega)) hFit1
    have hBelow5 : ∀ a < dst0, z5.mem a = x.mem a := fun a ha =>
      (hFrZ5 a (Or.inl (by omega))).trans (hBelow a ha)
    have hEntRest : ∀ i : Fin rest.length,
        x.mem (tCur + 2 + 2 * i.val) = rest[i.val].1 ∧
        x.mem (tCur + 2 + 2 * i.val + 1) = rest[i.val].2 := fun i => by
      have h := hEnt ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      have h1 : tCur + 2 + 2 * i.val = tCur + 2 * (i.val + 1) := by omega
      rw [h1]
      simpa only [Fin.val_mk, List.getElem_cons_succ] using h
    obtain ⟨y, hRunRest, hDy, hBitsRest, hFrRest⟩ :=
      ih (tCur + 2) (dCur + (q + wFn arcIdx)) z5 ht5 hd5 hp5 hw5 hst5 hq5 hs5 hdz5 hr5 hz5
        hBelow5 (by omega) hEntRest (fun e' he' => hSub e' (List.mem_cons_of_mem _ he'))
        (by simp only [List.length_cons] at hTB; omega)
        (hFT.of_le (by simp only [List.length_cons]; omega))
        (hFD.of_le (by rw [hRestLen]; omega))
    refine ⟨y, (ExecWithin.loop_iter hgo hBodyRun hRunRest).mono (by
      simp only [List.map_cons, List.sum_cons]; dsimp only [arcIdx]; omega),
      by rw [hRestLen]; omega, ?_, ?_⟩
    · rw [List.flatMap_cons]
      refine memBits_append ?_ (by rw [List.length_append, hDL, hPL]; exact hBitsRest)
      exact memBits_congr hBits5 fun a _ ha2 =>
        hFrRest a (Or.inl (by rw [List.length_append, hDL, hPL] at ha2; omega))
    · intro a ha
      rw [hRestLen] at ha
      have ha1 : a < dCur + (q + wFn arcIdx) ∨
          dCur + (q + wFn arcIdx) +
            (rest.flatMap fun e' =>
              dirBits (e'.1 + (e'.2 ^^^ s0)) ++ payBits (e'.1 + (e'.2 ^^^ s0))).length ≤ a := by
        rcases ha with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      exact (hFrRest a ha1).trans
        (hFrZ5 a (by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]))

end GatherRecv

/-! ### Part 3: `WriteShiftDelim` (`Code .exact 10`) -/

namespace WriteShiftDelim

abbrev prefRem : Fin 10 := 0
abbrev rRem : Fin 10 := 1
abbrev sCur : Fin 10 := 2
abbrev dst : Fin 10 := 3
abbrev zero : Fin 10 := 4
abbrev one : Fin 10 := 5
abbrev two : Fin 10 := 6
abbrev bit : Fin 10 := 7
abbrev unused1 : Fin 10 := 8
abbrev unused2 : Fin 10 := 9

private def init : Code .exact 10 :=
  ram_exact[zero ← #0; one ← #1; two ← #2]

private def prefBody : Code .exact 10 :=
  ram_exact[*dst ← one; dst ← dst + one; *dst ← zero; dst ← dst + one; prefRem ← prefRem - one]

private def sBody : Code .exact 10 :=
  ram_exact[bit ← sCur % two; sCur ← sCur / two;
    *dst ← one; dst ← dst + one; *dst ← bit; dst ← dst + one; rRem ← rRem - one]

private def finish : Code .exact 10 :=
  ram_exact[*dst ← zero; dst ← dst + one]

/-- Write `delimit (List.replicate prefRem false ++ List.ofFn s)` at `dst`. -/
def code : Code .exact 10 :=
  .seq init (.seq (.loop (.lt zero prefRem) prefBody)
    (.seq (.loop (.lt zero rRem) sBody) finish))

/-- Tick budget for writing a delimited prefix-zero embedded lane shift. -/
def ticks (pref r : ℕ) : ℕ := 7 * pref + 9 * r + 9

private theorem lsb_bits_tail (r : ℕ) (s : BitString (r + 1)) :
    (BitString.equivFin (r + 1) s).val % 2 = (s 0).toNat ∧
    (BitString.equivFin (r + 1) s).val / 2 =
      (BitString.equivFin r (fun i : Fin r => s i.succ)).val := by
  have h1 := BitString.lsbValue_ofFn s
  rw [List.ofFn_succ, BitString.lsbValue] at h1
  have htail := BitString.lsbValue_ofFn (fun i : Fin r => s i.succ)
  rw [htail] at h1
  have hval : (BitString.equivFin (r + 1) s).val =
      (s 0).toNat + 2 * (BitString.equivFin r (fun i : Fin r => s i.succ)).val := h1.symm
  cases hs0 : s 0 <;> simp [hs0] at hval ⊢ <;> omega

theorem exec {w : ℕ} (pref r : ℕ) (s : BitString r) (dst0 : ℕ) (x : Data 10)
    (hPref : x.regs prefRem = pref) (hR : x.regs rRem = r)
    (hS : x.regs sCur = (BitString.equivFin r s).val) (hDst : x.regs dst = dst0)
    (hFitS : Fits w (BitString.equivFin r s).val)
    (hFitDst : Fits w (dst0 + (2 * (pref + r) + 1))) (hFit2 : Fits w 2) :
    let sh := List.replicate pref false ++ List.ofFn s
    ∃ y, ExecWithin w code x y (ticks pref r) ∧
      y.regs dst = dst0 + (Cslib.Encoding.delimit sh).length ∧
      MemBits y.mem dst0 (Cslib.Encoding.delimit sh) ∧
      (∀ a, a < dst0 ∨ dst0 + (Cslib.Encoding.delimit sh).length ≤ a → y.mem a = x.mem a) := by
  dsimp only
  have h1 : Fits w 1 := hFit2.of_le (by decide)
  have h0 : Fits w 0 := h1.of_le (by decide)
  have hInit : ∃ z0, ExecWithin w init x z0 3 ∧
      z0.mem = x.mem ∧ z0.regs prefRem = pref ∧ z0.regs rRem = r ∧
      z0.regs sCur = (BitString.equivFin r s).val ∧ z0.regs dst = dst0 ∧
      z0.regs zero = 0 ∧ z0.regs one = 1 ∧ z0.regs two = 2 := by
    wram_exec [init, h0, h1, hFit2]
    exact ⟨rfl, hPref, hR, hS, hDst, rfl, rfl, rfl⟩
  obtain ⟨z0, hRun0, hm0, hP0, hR0, hS0, hD0, hZ0, hO0, hT0⟩ := hInit
  -- Loop 1: write `pref` pairs `[1, 0]`
  have hPrefLoop : ∀ p cur : ℕ, ∀ z : Data 10,
      z.regs prefRem = p → z.regs rRem = r → z.regs sCur = (BitString.equivFin r s).val →
      z.regs dst = cur → z.regs zero = 0 → z.regs one = 1 → z.regs two = 2 →
      Fits w (cur + 2 * p) →
      ∃ z1, ExecWithin w (.loop (.lt zero prefRem) prefBody) z z1 (7 * p + 2) ∧
        z1.regs rRem = r ∧ z1.regs sCur = (BitString.equivFin r s).val ∧
        z1.regs dst = cur + 2 * p ∧ z1.regs zero = 0 ∧ z1.regs one = 1 ∧ z1.regs two = 2 ∧
        MemBits z1.mem cur ((List.replicate p false).flatMap fun b => [true, b]) ∧
        (∀ a, a < cur ∨ cur + 2 * p ≤ a → z1.mem a = z.mem a) := by
    intro p
    induction p with
    | zero =>
      intro cur z hp hr hs hd hz ho ht _
      refine ⟨z, (ExecWithin.loop_exit ?_).mono (by simp), hr, hs, by simpa using hd, hz, ho, ht,
        memBits_nil z.mem cur, fun _ _ => rfl⟩
      change ¬z.regs zero < z.regs prefRem; rw [hz, hp]; simp
    | succ p ih =>
      intro cur z hp hr hs hd hz ho ht hFitC
      have hgo : (Cond.lt zero prefRem).Holds z := by
        change z.regs zero < z.regs prefRem; rw [hz, hp]; simp
      have hFitC2 : Fits w (cur + 1 + 1) := hFitC.of_le (by omega)
      have hStep : ∃ z', ExecWithin w prefBody z z' 5 ∧
          z'.regs prefRem = p ∧ z'.regs rRem = r ∧ z'.regs sCur = (BitString.equivFin r s).val ∧
          z'.regs dst = cur + 2 ∧ z'.regs zero = 0 ∧ z'.regs one = 1 ∧ z'.regs two = 2 ∧
          z'.mem cur = 1 ∧ z'.mem (cur + 1) = 0 ∧
          ∀ a, a ≠ cur → a ≠ cur + 1 → z'.mem a = z.mem a := by
        wram_exec [prefBody, hp, hd, hz, ho, hFitC2]
        refine ⟨rfl, hr, hs, rfl, hz, ho, ht,
          by simp only [Data.set, Data.write]; rw [Function.update_of_ne (by omega),
            Function.update_self],
          by simp [Data.set, Data.write],
          fun a h1 h2 => by
            simp only [Data.set, Data.write, Function.update_of_ne h2, Function.update_of_ne h1]⟩
      obtain ⟨z', hRunB, hp', hr', hs', hd', hz', ho', ht', hm1, hm2, hFr'⟩ := hStep
      obtain ⟨z1, hRunRest, hr1, hs1, hd1, hz1, ho1, ht1, hBits1, hFr1⟩ :=
        ih (cur + 2) z' hp' hr' hs' hd' hz' ho' ht' (hFitC.of_le (by omega))
      refine ⟨z1, (ExecWithin.loop_iter hgo hRunB hRunRest).mono (by omega), hr1, hs1,
        by omega, hz1, ho1, ht1, ?_, ?_⟩
      · rw [List.replicate_succ, List.flatMap_cons]
        exact memBits_append (memBits_pair ((hFr1 cur (Or.inl (by omega))).trans hm1)
          ((hFr1 (cur + 1) (Or.inl (by omega))).trans hm2)) hBits1
      · intro a ha
        have ha1 : a < cur + 2 ∨ cur + 2 + 2 * p ≤ a := by
          rcases ha with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
        exact (hFr1 a ha1).trans
          (hFr' a (by rcases ha with h | h <;> omega) (by rcases ha with h | h <;> omega))
  -- Loop 2: write `r` bits of `s`
  have hSLoop : ∀ (k : ℕ) (sk : BitString k) (cur : ℕ) (z : Data 10),
      z.regs rRem = k → z.regs sCur = (BitString.equivFin k sk).val →
      z.regs dst = cur → z.regs zero = 0 → z.regs one = 1 → z.regs two = 2 →
      Fits w (BitString.equivFin k sk).val → Fits w (cur + 2 * k) →
      ∃ z2, ExecWithin w (.loop (.lt zero rRem) sBody) z z2 (9 * k + 2) ∧
        z2.regs dst = cur + 2 * k ∧ z2.regs zero = 0 ∧ z2.regs one = 1 ∧
        MemBits z2.mem cur ((List.ofFn sk).flatMap fun b => [true, b]) ∧
        (∀ a, a < cur ∨ cur + 2 * k ≤ a → z2.mem a = z.mem a) := by
    intro k
    induction k with
    | zero =>
      intro sk cur z hr _ hd hz ho _ _ _
      refine ⟨z, (ExecWithin.loop_exit ?_).mono (by simp), by simpa using hd, hz, ho,
        by simp [memBits_nil], fun _ _ => rfl⟩
      change ¬z.regs zero < z.regs rRem; rw [hz, hr]; simp
    | succ k ih =>
      intro sk cur z hr hs hd hz ho ht hFitSk hFitC
      have hgo : (Cond.lt zero rRem).Holds z := by
        change z.regs zero < z.regs rRem; rw [hz, hr]; simp
      have ⟨hMod, hDiv⟩ := lsb_bits_tail k sk
      have hFitC2 : Fits w (cur + 1 + 1) := hFitC.of_le (by omega)
      have hStep : ∃ z', ExecWithin w sBody z z' 7 ∧
          z'.regs rRem = k ∧
          z'.regs sCur = (BitString.equivFin k (fun i => sk i.succ)).val ∧
          z'.regs dst = cur + 2 ∧ z'.regs zero = 0 ∧ z'.regs one = 1 ∧ z'.regs two = 2 ∧
          z'.mem cur = 1 ∧ z'.mem (cur + 1) = (sk 0).toNat ∧
          ∀ a, a ≠ cur → a ≠ cur + 1 → z'.mem a = z.mem a := by
        wram_exec [sBody, hr, hs, hd, hz, ho, ht, hFit2.of_le (by omega : _ % 2 ≤ 2),
          hFitSk.of_le (Nat.div_le_self _ 2), hFitC2]
        refine ⟨rfl, hDiv, rfl, hz, ho, ht,
          by simp only [Data.set, Data.write]; rw [Function.update_of_ne (by omega),
            Function.update_self],
          by simp only [Data.set, Data.write, Function.update_self]; exact hMod,
          fun a h1 h2 => by
            simp only [Data.set, Data.write, Function.update_of_ne h2, Function.update_of_ne h1]⟩
      obtain ⟨z', hRunB, hr', hs', hd', hz', ho', ht', hm1, hm2, hFr'⟩ := hStep
      obtain ⟨z2, hRunRest, hd2, hz2, ho2, hBits2, hFr2⟩ :=
        ih (fun i => sk i.succ) (cur + 2) z' hr' hs' hd' hz' ho' ht'
          (by rw [← hDiv]; exact hFitSk.of_le (Nat.div_le_self _ 2)) (hFitC.of_le (by omega))
      refine ⟨z2, (ExecWithin.loop_iter hgo hRunB hRunRest).mono (by omega), by omega, hz2, ho2,
        ?_, ?_⟩
      · rw [List.ofFn_succ, List.flatMap_cons]
        exact memBits_append (memBits_pair ((hFr2 cur (Or.inl (by omega))).trans hm1)
          ((hFr2 (cur + 1) (Or.inl (by omega))).trans hm2)) hBits2
      · intro a ha
        have ha1 : a < cur + 2 ∨ cur + 2 + 2 * k ≤ a := by
          rcases ha with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
        exact (hFr2 a ha1).trans
          (hFr' a (by rcases ha with h | h <;> omega) (by rcases ha with h | h <;> omega))
  obtain ⟨z1, hRunP, hR1, hS1, hD1, hZ1, hO1, hT1, hBitsP, hFr1⟩ :=
    hPrefLoop pref dst0 z0 hP0 hR0 hS0 hD0 hZ0 hO0 hT0 (hFitDst.of_le (by omega))
  obtain ⟨z2, hRunS, hD2, hZ2, hO2, hBitsS, hFr2⟩ :=
    hSLoop r s (dst0 + 2 * pref) z1 hR1 hS1 hD1 hZ1 hO1 hT1 hFitS (hFitDst.of_le (by omega))
  have hFin : ∃ y, ExecWithin w finish z2 y 2 ∧
      y.regs dst = dst0 + (2 * (pref + r) + 1) ∧
      y.mem (dst0 + 2 * (pref + r)) = 0 ∧
      ∀ a, a ≠ dst0 + 2 * (pref + r) → y.mem a = z2.mem a := by
    have hD2' : z2.regs dst = dst0 + 2 * (pref + r) := by omega
    wram_exec [finish, hD2', hZ2, hO2, hFitDst]
    refine ⟨by simp [Data.set, Data.write, dst]; omega,
      by simp [Data.set, Data.write],
      fun a hne => by simp only [Data.set, Data.write, Function.update_of_ne hne]⟩
  obtain ⟨y, hRunF, hDy, hmEnd, hFrY⟩ := hFin
  have hLenSh : (Cslib.Encoding.delimit (List.replicate pref false ++ List.ofFn s)).length =
      2 * (pref + r) + 1 := by
    rw [length_delimit, List.length_append, List.length_replicate, List.length_ofFn]
  have hLenPair : ∀ l : List Bool, (l.flatMap fun b => [true, b]).length = 2 * l.length := by
    intro l; induction l with | nil => simp | cons _ _ ihl => simp [ihl]; omega
  refine ⟨y, (hRun0.seq (hRunP.seq (hRunS.seq hRunF))).mono (by unfold ticks; omega),
    by rw [hDy, hLenSh], ?_, ?_⟩
  · rw [delimit_eq_flatMap_append, List.flatMap_append]
    refine memBits_append ?_ (by
      rw [List.length_append, hLenPair, hLenPair, List.length_replicate, List.length_ofFn]
      have : 2 * pref + 2 * r = 2 * (pref + r) := by omega
      rw [this]; exact memBits_singleton hmEnd)
    refine memBits_append ?_ ?_
    · exact memBits_congr hBitsP fun a ha1 ha2 => by
        rw [hLenPair, List.length_replicate] at ha2
        exact (hFrY a (by omega)).trans (hFr2 a (Or.inl (by omega)))
    · rw [hLenPair, List.length_replicate]
      exact memBits_congr hBitsS fun a ha1 ha2 => by
        rw [hLenPair, List.length_ofFn] at ha2
        exact hFrY a (by omega)
  · intro a ha
    rw [hLenSh] at ha
    exact (hFrY a (by rcases ha with h | h <;> omega)).trans
      ((hFr2 a (by rcases ha with h | h <;>
        [exact Or.inl (by omega); exact Or.inr (by omega)])).trans
        ((hFr1 a (by rcases ha with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])).trans
          (congrFun hm0 a)))

end WriteShiftDelim

/-! ### Part 4: `WindowCfg`, `ComputeWindowRanges`, `EmitFreeWindow`, `WriteFreeWindow` -/

/-- The 20-word static configuration read by `WriteFreeWindow` from `cfgBase`. -/
structure WindowCfg where
  winConstPtr : ℕ
  winConstLen : ℕ
  mLit : ℕ
  pad : ℕ
  twoLow : ℕ
  adviceLen : ℕ
  litBase : ℕ
  nVal : ℕ
  headLen : ℕ
  inputs : ℕ
  gOff : ℕ
  kOff : ℕ
  zPad : ℕ
  dSub1 : ℕ
  twoPowDSub1 : ℕ
  gateTblPtr : ℕ
  argTblPtr : ℕ
  qBase : ℕ
  qSpan : ℕ
  mBase : ℕ

/-- The 20 words of `WindowCfg` laid out linearly in memory. -/
def WindowCfg.toList (c : WindowCfg) : List ℕ :=
  [c.winConstPtr, c.winConstLen, c.mLit, c.pad, c.twoLow,
   c.adviceLen, c.litBase, c.nVal, c.headLen, c.inputs,
   c.gOff, c.kOff, c.zPad, c.dSub1, c.twoPowDSub1,
   c.gateTblPtr, c.argTblPtr, c.qBase, c.qSpan, c.mBase]

/-- Pure specification of the 8 dynamic window range values computed from `(c, ℓ)` and tables
`(argTbl, gateTbl)`. -/
def computeRangesSpec (c : WindowCfg) (argTbl gateTbl : List (ℕ × ℕ)) (ℓ : ℕ) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let base := ℓ * c.twoLow
  let first := min c.mLit (base - c.pad)
  let count := min c.mLit (base + c.twoLow - c.pad) - first
  let kLo := first / 8
  let kHi := (first + count + 7) / 8
  let qStartL := findLeafRec argTbl (kLo - c.kOff + 1) - 2
  let qEndL := findLeafRec argTbl (kLo + (kHi - kLo) - c.kOff)
  let baseL := min c.adviceLen (2 * qStartL - c.zPad)
  let lenL := min c.adviceLen (2 * qEndL - c.zPad) - baseL
  let gLo := vertBound c.litBase c.nVal c.headLen first - c.inputs
  let qLoG := findLeafRec gateTbl (gLo - c.gOff + 1) - 1
  let qHiG := findLeafRec gateTbl (gLo + (count + 1) - c.gOff)
  let baseG := min c.adviceLen (2 * qLoG - c.zPad)
  let lenG := min c.adviceLen (2 * qHiG - c.zPad) - baseG
  let qStart := max first c.qBase
  let qEnd := min (first + count) (c.qBase + c.qSpan)
  (first, count, baseL, lenL, baseG, lenG, qStart - c.qBase, qEnd - qStart)

namespace ComputeWindowRanges

-- Caller registers `0..9`, callee `FindLeafLoop` at `10..20` (`Fin.natAdd 10`).
abbrev cfgBase : Fin 21 := 0
abbrev outFrame : Fin 21 := 1
abbrev ell : Fin 21 := 2
abbrev rFirst : Fin 21 := 3
abbrev rCount : Fin 21 := 4
abbrev a : Fin 21 := 5
abbrev b : Fin 21 := 6
abbrev c : Fin 21 := 7
abbrev d : Fin 21 := 8
abbrev e : Fin 21 := 9
abbrev flTab : Fin 21 := 10
abbrev flRem : Fin 21 := 11
abbrev flPow : Fin 21 := 12
abbrev flG : Fin 21 := 13
abbrev flAcc : Fin 21 := 14

private def findLeafSub : Code .exact 21 :=
  FindLeafLoop.code.rename (Fin.natAdd 10)

/-- Compute `first` and `count` into `rFirst, rCount`, and store them at `outFrame[0..1]`. -/
private def stepFirstCount : Code .exact 21 :=
  .seq (ram_exact[a ← #2; a ← cfgBase + a; b ← *a;      -- b = mLit
      a ← #3; a ← cfgBase + a; c ← *a;                   -- c = pad
      a ← #4; a ← cfgBase + a; d ← *a;                   -- d = twoLow
      e ← ell * d]) <|                                    -- e = base = ℓ * twoLow
    .seq (satSub rFirst e c) <|                           -- rFirst = base - pad
    .seq (minInPlace rFirst b) <|                         -- rFirst = first
    .seq (ram_exact[rCount ← e + d]) <|
    .seq (satSub rCount rCount c) <|                      -- rCount = base + twoLow - pad
    .seq (minInPlace rCount b) <|                         -- rCount = min mLit (base + twoLow - pad)
    .seq (satSub rCount rCount rFirst) <|                 -- rCount = count
    ram_exact[*outFrame ← rFirst; a ← #1; a ← outFrame + a; *a ← rCount]

/-- Prepare `FindLeafLoop` for `qStartL` on `argTbl`, run it, store `baseL` at `outFrame[2]`. -/
private def stepBaseL : Code .exact 21 :=
  .seq (ram_exact[a ← #8; b ← rFirst / a;                -- b = kLo = first / 8
      a ← #11; a ← cfgBase + a; c ← *a]) <|              -- c = kOff
    .seq (satSub flG b c) <|                              -- flG = kLo - kOff
    .seq (ram_exact[a ← #1; flG ← flG + a;               -- flG = kLo - kOff + 1
      a ← #16; a ← cfgBase + a; flTab ← *a;              -- flTab = argTblPtr
      a ← #13; a ← cfgBase + a; flRem ← *a;              -- flRem = dSub1
      a ← #14; a ← cfgBase + a; flPow ← *a]) <|          -- flPow = 2^dSub1
    .seq findLeafSub <|
    .seq (ram_exact[a ← #2]) <|
    .seq (satSub b flAcc a) <|                            -- b = qStartL
    .seq (ram_exact[b ← a * b;                            -- b = 2 * qStartL
      a ← #12; a ← cfgBase + a; c ← *a]) <|              -- c = zPad
    .seq (satSub b b c) <|                                -- b = 2 * qStartL - zPad
    .seq (ram_exact[a ← #5; a ← cfgBase + a; d ← *a]) <| -- d = adviceLen
    .seq (minInPlace b d) <|                              -- b = baseL
    ram_exact[a ← #2; a ← outFrame + a; *a ← b]          -- outFrame[2] = baseL

/-- Prepare `FindLeafLoop` for `qEndL` on `argTbl`, run it, store `lenL` at `outFrame[3]`. -/
private def stepLenL : Code .exact 21 :=
  .seq (ram_exact[a ← #8; b ← rFirst / a;                -- b = kLo
      c ← #7; d ← rFirst + rCount; d ← d + c; d ← d / a]) <| -- d = kHi
    .seq (satSub d d b) <|                                -- d = kHi - kLo
    .seq (ram_exact[d ← b + d;                            -- d = kLo + (kHi - kLo)
      a ← #11; a ← cfgBase + a; c ← *a]) <|              -- c = kOff
    .seq (satSub flG d c) <|                              -- flG = kLo + (kHi - kLo) - kOff
    .seq (ram_exact[a ← #16; a ← cfgBase + a; flTab ← *a;
      a ← #13; a ← cfgBase + a; flRem ← *a;
      a ← #14; a ← cfgBase + a; flPow ← *a]) <|
    .seq findLeafSub <|
    .seq (ram_exact[a ← #2; b ← a * flAcc;               -- b = 2 * qEndL
      a ← #12; a ← cfgBase + a; c ← *a]) <|              -- c = zPad
    .seq (satSub b b c) <|
    .seq (ram_exact[a ← #5; a ← cfgBase + a; d ← *a]) <| -- d = adviceLen
    .seq (minInPlace b d) <|
    .seq (ram_exact[a ← #2; a ← outFrame + a; c ← *a]) <| -- c = baseL
    .seq (satSub b b c) <|
    ram_exact[a ← #3; a ← outFrame + a; *a ← b]          -- outFrame[3] = lenL

/-- Compute `gLo = vertBound litBase n headLen first - inputs` into register `e`. -/
private def stepGLo : Code .exact 21 :=
  .seq (ram_exact[a ← #6; a ← cfgBase + a; b ← *a]) <|   -- b = litBase
    .seq (satSub c rFirst b) <|                           -- c = rel = first - litBase
    .seq (ram_exact[a ← #7; a ← cfgBase + a; d ← *a;     -- d = nVal
      e ← c / d;                                          -- e = rel / n
      a ← #24; b ← d / a;                                -- b = n / 24
      e ← e * b;                                          -- e = (rel / n) * (n / 24)
      c ← c % d;                                          -- c = rel % n
      a ← #8; a ← cfgBase + a; d ← *a]) <|               -- d = headLen
    .seq (satSub c c d) <|                                -- c = rel % n - headLen
    .seq (ram_exact[a ← #12; c ← c / a]) <|              -- c = (rel % n - headLen) / 12
    .seq (minInPlace c b) <|
    .seq (ram_exact[e ← e + c;                            -- e = vertBound
      a ← #9; a ← cfgBase + a; d ← *a]) <|               -- d = inputs
    satSub e e d                                          -- e = gLo

/-- Run `FindLeafLoop` on `gateTbl` for `baseG` (`outFrame[4]`), preserving `e = gLo`. -/
private def stepBaseG : Code .exact 21 :=
  .seq (ram_exact[a ← #10; a ← cfgBase + a; c ← *a]) <|  -- c = gOff
    .seq (satSub flG e c) <|                              -- flG = gLo - gOff
    .seq (ram_exact[a ← #1; flG ← flG + a;               -- flG = gLo - gOff + 1
      a ← #15; a ← cfgBase + a; flTab ← *a;
      a ← #13; a ← cfgBase + a; flRem ← *a;
      a ← #14; a ← cfgBase + a; flPow ← *a]) <|
    .seq findLeafSub <|
    .seq (ram_exact[a ← #1]) <|
    .seq (satSub b flAcc a) <|                            -- b = qLoG
    .seq (ram_exact[a ← #2; b ← a * b;                   -- b = 2 * qLoG
      a ← #12; a ← cfgBase + a; c ← *a]) <|              -- c = zPad
    .seq (satSub b b c) <|
    .seq (ram_exact[a ← #5; a ← cfgBase + a; d ← *a]) <| -- d = adviceLen
    .seq (minInPlace b d) <|
    ram_exact[a ← #4; a ← outFrame + a; *a ← b]          -- outFrame[4] = baseG

/-- Run `FindLeafLoop` on `gateTbl` for `lenG` (`outFrame[5]`) using `e = gLo` and `outFrame[4]`. -/
private def stepLenG : Code .exact 21 :=
  .seq (ram_exact[a ← #1; b ← rCount + a; b ← e + b;     -- b = gLo + (count + 1)
      a ← #10; a ← cfgBase + a; c ← *a]) <|              -- c = gOff
    .seq (satSub flG b c) <|                              -- flG = gLo + (count + 1) - gOff
    .seq (ram_exact[a ← #15; a ← cfgBase + a; flTab ← *a;
      a ← #13; a ← cfgBase + a; flRem ← *a;
      a ← #14; a ← cfgBase + a; flPow ← *a]) <|
    .seq findLeafSub <|
    .seq (ram_exact[a ← #2; b ← a * flAcc;               -- b = 2 * qHiG
      a ← #12; a ← cfgBase + a; c ← *a]) <|              -- c = zPad
    .seq (satSub b b c) <|
    .seq (ram_exact[a ← #5; a ← cfgBase + a; d ← *a]) <| -- d = adviceLen
    .seq (minInPlace b d) <|
    .seq (ram_exact[a ← #4; a ← outFrame + a; c ← *a]) <| -- c = baseG
    .seq (satSub b b c) <|
    ram_exact[a ← #5; a ← outFrame + a; *a ← b]          -- outFrame[5] = lenG

/-- Compute `qOff = max first qBase - qBase` (`outFrame[6]`) and `qLen = qEnd - qStart`
(`outFrame[7]`). -/
private def stepQueryRange : Code .exact 21 :=
  .seq (ram_exact[a ← #17; a ← cfgBase + a; b ← *a;      -- b = qBase
      a ← #18; a ← cfgBase + a; c ← *a;                  -- c = qSpan
      d ← b + c;                                          -- d = qBase + qSpan
      e ← rFirst]) <|                                     -- e = first
    .seq (maxInPlace e b) <|                              -- e = qStart = max first qBase
    .seq (ram_exact[c ← rFirst + rCount]) <|              -- c = first + count
    .seq (minInPlace c d) <|                              -- c = qEnd
    .seq (satSub b e b) <|                                -- b = qStart - qBase
    .seq (satSub c c e) <|                                -- c = qEnd - qStart
    ram_exact[a ← #6; a ← outFrame + a; *a ← b;
      a ← #7; a ← outFrame + a; *a ← c]

private def part1 : Code .exact 21 :=
  .seq stepFirstCount (.seq stepBaseL stepLenL)

private def part2 : Code .exact 21 :=
  .seq stepGLo (.seq stepBaseG (.seq stepLenG stepQueryRange))

/-- Fixed-before-`n` WordRAM program writing the 8 `computeRangesSpec` values into `outFrame`. -/
def code : Code .exact 21 :=
  .seq part1 part2

/-- Tick budget for `ComputeWindowRanges.code` given sort-table length `dSub1`. -/
def ticks (dSub1 : ℕ) : ℕ := 68 * dSub1 + 330

/-- Arithmetic fit obligations for `ComputeWindowRanges.code`. -/
structure FitsSpec (w cfg0 out0 ℓ : ℕ) (cfg : WindowCfg)
    (argTbl gateTbl : List (ℕ × ℕ)) : Prop where
  fit24 : Fits w 24
  fitCfg : Fits w (cfg0 + 20)
  fitOut : Fits w (out0 + 8)
  fitBase : Fits w (ℓ * cfg.twoLow + cfg.twoLow)
  fitFirstCount : Fits w (cfg.mLit + cfg.twoLow + 7)
  fitArgTab : Fits w (cfg.argTblPtr + 2 * argTbl.length)
  fitGateTab : Fits w (cfg.gateTblPtr + 2 * gateTbl.length)
  fitPow : Fits w (2 * 2 ^ cfg.dSub1)
  fitArgSums : ∀ p ∈ argTbl, Fits w (p.1 + p.2)
  fitGateSums : ∀ p ∈ gateTbl, Fits w (p.1 + p.2)
  fitVert : Fits w (vertBound cfg.litBase cfg.nVal cfg.headLen
      (min cfg.mLit (ℓ * cfg.twoLow - cfg.pad)) + cfg.twoLow + 1)
  fitQEnd : Fits w (cfg.qBase + cfg.qSpan)
  fitFirst : Fits w (min cfg.mLit (ℓ * cfg.twoLow - cfg.pad) + 1)
  fitGOff : Fits w (vertBound cfg.litBase cfg.nVal cfg.headLen
      (min cfg.mLit (ℓ * cfg.twoLow - cfg.pad)) - cfg.inputs + 1)
  fitKOff : Fits w (min cfg.mLit (ℓ * cfg.twoLow - cfg.pad) / 8 + 1)

private theorem stepFirstCount_exec {w cfg0 out0 ℓ : ℕ} {cfg : WindowCfg} (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0) (hEll : x.regs ell = ℓ)
    (hCfgMem : ∀ i : Fin 20, x.mem (cfg0 + i.val) = cfg.toList[i.val]!)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitBase : Fits w (ℓ * cfg.twoLow + cfg.twoLow)) :
    let first := min cfg.mLit (ℓ * cfg.twoLow - cfg.pad)
    let count := min cfg.mLit (ℓ * cfg.twoLow + cfg.twoLow - cfg.pad) - first
    ∃ y, ExecWithin w stepFirstCount x y 32 ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.regs rFirst = first ∧ y.regs rCount = count ∧
      y.mem out0 = first ∧ y.mem (out0 + 1) = count ∧
      ∀ addr, addr ≠ out0 → addr ≠ out0 + 1 → y.mem addr = x.mem addr := by
  dsimp only
  have hLit : x.mem (cfg0 + 2) = cfg.mLit := hCfgMem 2
  have hPad : x.mem (cfg0 + 3) = cfg.pad := hCfgMem 3
  have hLow : x.mem (cfg0 + 4) = cfg.twoLow := hCfgMem 4
  wram_exec [stepFirstCount, hCfg, hEll, hLit, hPad, hLow]
  wram_call satSub_exec
  wram_call minInPlace_exec
  wram_exec
  wram_call satSub_exec
  wram_call minInPlace_exec
  wram_call satSub_exec
  wram_exec [hOut]
  wram_simp [hCfg, hOut]
  intro addr h h1
  wram_simp

/-- Header words shared by all four leaf lookups. -/
private theorem leafConfig {cfg0 : ℕ} {cfg : WindowCfg} {mem : ℕ → ℕ}
    (h : ∀ i : Fin 20, mem (cfg0 + i.val) = cfg.toList[i.val]!) :
    mem (cfg0 + 5) = cfg.adviceLen ∧ mem (cfg0 + 12) = cfg.zPad ∧
    mem (cfg0 + 13) = cfg.dSub1 ∧ mem (cfg0 + 14) = cfg.twoPowDSub1 :=
  ⟨h 5, h 12, h 13, h 14⟩

/-- A leaf lookup preserves the ten caller registers and every memory cell. -/
private theorem findLeafSub_exec {w : ℕ} (base g : ℕ) (tbl : List (ℕ × ℕ)) (x : Data 21)
    (hTab : x.regs flTab = base) (hRem : x.regs flRem = tbl.length)
    (hPow : x.regs flPow = 2 ^ tbl.length) (hG : x.regs flG = g)
    (hMem : ∀ i : Fin tbl.length,
      x.mem (base + 2 * i.val) = tbl[i.val].1 ∧ x.mem (base + 2 * i.val + 1) = tbl[i.val].2)
    (hFit : Fits w (base + 2 * tbl.length)) (hFitPow : Fits w (2 ^ tbl.length))
    (hSums : ∀ p ∈ tbl, Fits w (p.1 + p.2)) (hFit2 : Fits w 2) :
    ∃ y, ExecWithin w findLeafSub x y (FindLeafLoop.ticks tbl.length) ∧
      y.mem = x.mem ∧ (∀ j : Fin 21, j.val < 10 → y.regs j = x.regs j) ∧
      y.regs flAcc = findLeafRec tbl g := by
  obtain ⟨y, run, mem, acc⟩ := FindLeafLoop.exec base g tbl (x.comap (Fin.natAdd 10))
    hTab hRem hPow hG hMem hFit hFitPow hSums hFit2
  refine ⟨y.extend (Fin.natAdd 10 : Fin 11 → Fin 21) x, ?_, mem,
    extend_natAdd_lt (k := 10) y x, (extend_natAdd_apply (k := 10) y x FindLeafLoop.acc).trans acc⟩
  exact run.rename (Fin.natAdd_injective 11 10)

private theorem stepBaseL_exec {w cfg0 out0 first count : ℕ} {cfg : WindowCfg}
    {argTbl : List (ℕ × ℕ)} (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hFirst : x.regs rFirst = first) (hCount : x.regs rCount = count)
    (hCfgMem : ∀ i : Fin 20, x.mem (cfg0 + i.val) = cfg.toList[i.val]!)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1)
    (hArgLen : argTbl.length = cfg.dSub1)
    (hArgMem : ∀ i : Fin argTbl.length,
      x.mem (cfg.argTblPtr + 2 * i.val) = argTbl[i.val].1 ∧
      x.mem (cfg.argTblPtr + 2 * i.val + 1) = argTbl[i.val].2)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitArgTab : Fits w (cfg.argTblPtr + 2 * argTbl.length))
    (hFitPow : Fits w (2 * 2 ^ cfg.dSub1))
    (hFitSums : ∀ p ∈ argTbl, Fits w (p.1 + p.2))
    (hFitKOff : Fits w (first / 8 + 1)) :
    let qStartL := findLeafRec argTbl (first / 8 - cfg.kOff + 1) - 2
    let baseL := min cfg.adviceLen (2 * qStartL - cfg.zPad)
    ∃ y, ExecWithin w stepBaseL x y (17 * cfg.dSub1 + 52) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.regs rFirst = first ∧ y.regs rCount = count ∧
      y.mem (out0 + 2) = baseL ∧
      ∀ addr, addr ≠ out0 + 2 → y.mem addr = x.mem addr := by
  dsimp only
  obtain ⟨hAdvice, hPad, hDepth, hPower⟩ := leafConfig hCfgMem
  have hOffset : x.mem (cfg0 + 11) = cfg.kOff := hCfgMem 11
  have hTable : x.mem (cfg0 + 16) = cfg.argTblPtr := hCfgMem 16
  have hLeaf := findLeafRec_le argTbl (first / 8 - cfg.kOff + 1)
  rw [hArgLen] at hLeaf
  wram_exec [stepBaseL, hCfg, hFirst, hOffset]
  wram_call satSub_exec
  wram_exec [hCfg, hTable, hDepth, hPower]
  wram_call (findLeafSub_exec cfg.argTblPtr (first / 8 - cfg.kOff + 1) argTbl)
    [hArgLen, hTwoPow, hArgMem] with y ⟨hm, regs, acc⟩
  wram_exec
  wram_call satSub_exec [acc]
  wram_exec [regs, hCfg, hm, hPad, acc]
  wram_call satSub_exec
  wram_exec [regs, hCfg, hm, hAdvice]
  wram_call minInPlace_exec
  wram_exec [regs, hOut]
  refine ⟨by unfold FindLeafLoop.ticks; omega, ?_⟩
  wram_simp [regs, hm, hCfg, hOut, hFirst, hCount]
  intro addr h
  wram_simp [hm]

private theorem stepLenL_exec {w cfg0 out0 first count baseL : ℕ} {cfg : WindowCfg}
    {argTbl : List (ℕ × ℕ)} (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hFirst : x.regs rFirst = first) (hCount : x.regs rCount = count)
    (hBaseL : x.mem (out0 + 2) = baseL)
    (hCfgMem : ∀ i : Fin 20, x.mem (cfg0 + i.val) = cfg.toList[i.val]!)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1)
    (hArgLen : argTbl.length = cfg.dSub1)
    (hArgMem : ∀ i : Fin argTbl.length,
      x.mem (cfg.argTblPtr + 2 * i.val) = argTbl[i.val].1 ∧
      x.mem (cfg.argTblPtr + 2 * i.val + 1) = argTbl[i.val].2)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitFC : Fits w (first + count + 7))
    (hFitArgTab : Fits w (cfg.argTblPtr + 2 * argTbl.length))
    (hFitPow : Fits w (2 * 2 ^ cfg.dSub1))
    (hFitSums : ∀ p ∈ argTbl, Fits w (p.1 + p.2)) :
    let kLo := first / 8
    let kHi := (first + count + 7) / 8
    let qEndL := findLeafRec argTbl (kLo + (kHi - kLo) - cfg.kOff)
    let lenL := min cfg.adviceLen (2 * qEndL - cfg.zPad) - baseL
    ∃ y, ExecWithin w stepLenL x y (17 * cfg.dSub1 + 58) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.regs rFirst = first ∧ y.regs rCount = count ∧
      y.mem (out0 + 3) = lenL ∧
      ∀ addr, addr ≠ out0 + 3 → y.mem addr = x.mem addr := by
  dsimp only
  obtain ⟨hAdvice, hPad, hDepth, hPower⟩ := leafConfig hCfgMem
  have hOffset : x.mem (cfg0 + 11) = cfg.kOff := hCfgMem 11
  have hTable : x.mem (cfg0 + 16) = cfg.argTblPtr := hCfgMem 16
  let kLo := first / 8
  let kHi := (first + count + 7) / 8
  have hLeaf := findLeafRec_le argTbl (kLo + (kHi - kLo) - cfg.kOff)
  rw [hArgLen] at hLeaf
  wram_exec [stepLenL, hFirst, hCount]
  wram_call satSub_exec
  wram_exec [hCfg, hOffset]
  wram_call satSub_exec
  wram_exec [hCfg, hTable, hDepth, hPower]
  wram_call (findLeafSub_exec cfg.argTblPtr (kLo + (kHi - kLo) - cfg.kOff) argTbl)
    [hArgLen, hTwoPow, hArgMem] with y ⟨hm, regs, acc⟩
  wram_exec [regs, hCfg, hm, hPad, acc]
  wram_call satSub_exec
  wram_exec [regs, hCfg, hm, hAdvice]
  wram_call minInPlace_exec
  wram_exec [regs, hm, hOut, hBaseL]
  wram_call satSub_exec
  wram_exec [regs, hOut]
  refine ⟨by unfold FindLeafLoop.ticks; omega, ?_⟩
  wram_simp [regs, hm, hCfg, hOut, hFirst, hCount, kLo, kHi]
  intro addr h
  wram_simp [hm]

private theorem stepGLo_exec {w cfg0 out0 first count : ℕ} {cfg : WindowCfg} (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hFirst : x.regs rFirst = first) (hCount : x.regs rCount = count)
    (hCfgMem : ∀ i : Fin 20, x.mem (cfg0 + i.val) = cfg.toList[i.val]!)
    (hNPos : 0 < cfg.nVal)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20))
    (hFitFirst : Fits w first) (hFitN : Fits w cfg.nVal)
    (hFitVert : Fits w (vertBound cfg.litBase cfg.nVal cfg.headLen first)) :
    ∃ y, ExecWithin w stepGLo x y 34 ∧
      y.mem = x.mem ∧ y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.regs rFirst = first ∧ y.regs rCount = count ∧
      y.regs e = vertBound cfg.litBase cfg.nVal cfg.headLen first - cfg.inputs := by
  have hLit : x.mem (cfg0 + 6) = cfg.litBase := hCfgMem 6
  have hN : x.mem (cfg0 + 7) = cfg.nVal := hCfgMem 7
  have hHead : x.mem (cfg0 + 8) = cfg.headLen := hCfgMem 8
  have hInputs : x.mem (cfg0 + 9) = cfg.inputs := hCfgMem 9
  unfold vertBound at hFitVert ⊢
  dsimp only at hFitVert ⊢
  wram_exec [stepGLo, hCfg, hLit]
  wram_call satSub_exec [hFirst]
  wram_exec [hCfg, hFirst, hN, hHead]
  wram_call satSub_exec
  wram_exec
  wram_call minInPlace_exec
  wram_exec [hCfg, hInputs]
  wram_call satSub_exec
  wram_simp [hCfg, hOut, hFirst, hCount]

private theorem stepBaseG_exec {w cfg0 out0 first count gLo : ℕ} {cfg : WindowCfg}
    {gateTbl : List (ℕ × ℕ)} (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hFirst : x.regs rFirst = first) (hCount : x.regs rCount = count) (hE : x.regs e = gLo)
    (hCfgMem : ∀ i : Fin 20, x.mem (cfg0 + i.val) = cfg.toList[i.val]!)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1)
    (hGateLen : gateTbl.length = cfg.dSub1)
    (hGateMem : ∀ i : Fin gateTbl.length,
      x.mem (cfg.gateTblPtr + 2 * i.val) = gateTbl[i.val].1 ∧
      x.mem (cfg.gateTblPtr + 2 * i.val + 1) = gateTbl[i.val].2)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitGateTab : Fits w (cfg.gateTblPtr + 2 * gateTbl.length))
    (hFitPow : Fits w (2 * 2 ^ cfg.dSub1))
    (hFitSums : ∀ p ∈ gateTbl, Fits w (p.1 + p.2))
    (hFitGHi : Fits w (gLo + (count + 1))) :
    let qLoG := findLeafRec gateTbl (gLo - cfg.gOff + 1) - 1
    let baseG := min cfg.adviceLen (2 * qLoG - cfg.zPad)
    ∃ y, ExecWithin w stepBaseG x y (17 * cfg.dSub1 + 52) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.regs rFirst = first ∧ y.regs rCount = count ∧ y.regs e = gLo ∧
      y.mem (out0 + 4) = baseG ∧
      ∀ addr, addr ≠ out0 + 4 → y.mem addr = x.mem addr := by
  dsimp only
  obtain ⟨hAdvice, hPad, hDepth, hPower⟩ := leafConfig hCfgMem
  have hOffset : x.mem (cfg0 + 10) = cfg.gOff := hCfgMem 10
  have hTable : x.mem (cfg0 + 15) = cfg.gateTblPtr := hCfgMem 15
  have hLeaf := findLeafRec_le gateTbl (gLo - cfg.gOff + 1)
  rw [hGateLen] at hLeaf
  wram_exec [stepBaseG, hCfg, hOffset]
  wram_call satSub_exec [hE]
  wram_exec [hCfg, hE, hTable, hDepth, hPower]
  wram_call (findLeafSub_exec cfg.gateTblPtr (gLo - cfg.gOff + 1) gateTbl)
    [hGateLen, hTwoPow, hGateMem] with y ⟨hm, regs, acc⟩
  wram_exec
  wram_call satSub_exec [acc]
  wram_exec [regs, hCfg, hm, hPad, acc]
  wram_call satSub_exec
  wram_exec [regs, hCfg, hm, hAdvice]
  wram_call minInPlace_exec
  wram_exec [regs, hOut]
  refine ⟨by unfold FindLeafLoop.ticks; omega, ?_⟩
  wram_simp [regs, hm, hCfg, hOut, hFirst, hCount, hE]
  intro addr h
  wram_simp [hm]

private theorem stepLenG_exec {w cfg0 out0 first count gLo baseG : ℕ} {cfg : WindowCfg}
    {gateTbl : List (ℕ × ℕ)} (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hFirst : x.regs rFirst = first) (hCount : x.regs rCount = count) (hE : x.regs e = gLo)
    (hBaseG : x.mem (out0 + 4) = baseG)
    (hCfgMem : ∀ i : Fin 20, x.mem (cfg0 + i.val) = cfg.toList[i.val]!)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1)
    (hGateLen : gateTbl.length = cfg.dSub1)
    (hGateMem : ∀ i : Fin gateTbl.length,
      x.mem (cfg.gateTblPtr + 2 * i.val) = gateTbl[i.val].1 ∧
      x.mem (cfg.gateTblPtr + 2 * i.val + 1) = gateTbl[i.val].2)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitGateTab : Fits w (cfg.gateTblPtr + 2 * gateTbl.length))
    (hFitPow : Fits w (2 * 2 ^ cfg.dSub1))
    (hFitSums : ∀ p ∈ gateTbl, Fits w (p.1 + p.2))
    (hFitGHi : Fits w (gLo + (count + 1))) :
    let qHiG := findLeafRec gateTbl (gLo + (count + 1) - cfg.gOff)
    let lenG := min cfg.adviceLen (2 * qHiG - cfg.zPad) - baseG
    ∃ y, ExecWithin w stepLenG x y (17 * cfg.dSub1 + 58) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.regs rFirst = first ∧ y.regs rCount = count ∧
      y.mem (out0 + 5) = lenG ∧
      ∀ addr, addr ≠ out0 + 5 → y.mem addr = x.mem addr := by
  dsimp only
  obtain ⟨hAdvice, hPad, hDepth, hPower⟩ := leafConfig hCfgMem
  have hOffset : x.mem (cfg0 + 10) = cfg.gOff := hCfgMem 10
  have hTable : x.mem (cfg0 + 15) = cfg.gateTblPtr := hCfgMem 15
  have hLeaf := findLeafRec_le gateTbl (gLo + (count + 1) - cfg.gOff)
  rw [hGateLen] at hLeaf
  wram_exec [stepLenG, hCfg, hCount, hE, hOffset]
  wram_call satSub_exec
  wram_exec [hCfg, hTable, hDepth, hPower]
  wram_call (findLeafSub_exec cfg.gateTblPtr (gLo + (count + 1) - cfg.gOff) gateTbl)
    [hGateLen, hTwoPow, hGateMem] with y ⟨hm, regs, acc⟩
  wram_exec [regs, hCfg, hm, hPad, acc]
  wram_call satSub_exec
  wram_exec [regs, hCfg, hm, hAdvice]
  wram_call minInPlace_exec
  wram_exec [regs, hm, hOut, hBaseG]
  wram_call satSub_exec
  wram_exec [regs, hOut]
  refine ⟨by unfold FindLeafLoop.ticks; omega, ?_⟩
  wram_simp [regs, hm, hCfg, hOut, hFirst, hCount]
  intro addr h
  wram_simp [hm]

private theorem stepQueryRange_exec {w cfg0 out0 first count : ℕ} {cfg : WindowCfg} (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hFirst : x.regs rFirst = first) (hCount : x.regs rCount = count)
    (hCfgMem : ∀ i : Fin 20, x.mem (cfg0 + i.val) = cfg.toList[i.val]!)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitFC : Fits w (first + count)) (hFitQEnd : Fits w (cfg.qBase + cfg.qSpan)) :
    let qStart := max first cfg.qBase
    let qEnd := min (first + count) (cfg.qBase + cfg.qSpan)
    ∃ y, ExecWithin w stepQueryRange x y 30 ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.mem (out0 + 6) = qStart - cfg.qBase ∧
      y.mem (out0 + 7) = qEnd - qStart ∧
      ∀ addr, addr ≠ out0 + 6 → addr ≠ out0 + 7 → y.mem addr = x.mem addr := by
  dsimp only
  have hQuery : x.mem (cfg0 + 17) = cfg.qBase := hCfgMem 17
  have hSpan : x.mem (cfg0 + 18) = cfg.qSpan := hCfgMem 18
  wram_exec [stepQueryRange, hCfg, hFirst, hQuery, hSpan]
  wram_call maxInPlace_exec
  wram_exec [hFirst, hCount]
  wram_call minInPlace_exec
  wram_call satSub_exec
  wram_call satSub_exec
  wram_exec [hOut]
  rw [min_comm (first + count)]
  wram_simp [hCfg, hOut]
  intro addr h h1
  wram_simp

private theorem tables_of_frame {mem mem' : ℕ → ℕ} {lo hi out0 cfg0 ptr : ℕ}
    {cfg : WindowCfg} {tbl : List (ℕ × ℕ)}
    (frame : ∀ a, a < lo ∨ hi ≤ a → mem' a = mem a)
    (hCfg : cfg0 + 20 ≤ out0 ∨ out0 + 8 ≤ cfg0)
    (hTbl : ptr + 2 * tbl.length ≤ out0 ∨ out0 + 8 ≤ ptr)
    (readCfg : ∀ i : Fin 20, mem (cfg0 + i.val) = cfg.toList[i.val]!)
    (readTbl : ∀ i : Fin tbl.length, mem (ptr + 2 * i.val) = tbl[i.val].1 ∧
      mem (ptr + 2 * i.val + 1) = tbl[i.val].2)
    (start : out0 ≤ lo) (stop : hi ≤ out0 + 8) :
    (∀ i : Fin 20, mem' (cfg0 + i.val) = cfg.toList[i.val]!) ∧
    (∀ i : Fin tbl.length, mem' (ptr + 2 * i.val) = tbl[i.val].1 ∧
      mem' (ptr + 2 * i.val + 1) = tbl[i.val].2) := by
  refine ⟨fun i => (frame _ (by omega)).trans (readCfg i), fun i => ?_⟩
  exact ⟨(frame _ (by omega)).trans (readTbl i).1, (frame _ (by omega)).trans (readTbl i).2⟩

private theorem part1_exec {w cfg0 out0 ℓ : ℕ} {cfg : WindowCfg} {argTbl : List (ℕ × ℕ)}
    (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0) (hEll : x.regs ell = ℓ)
    (hCfgMem : ∀ i : Fin 20, x.mem (cfg0 + i.val) = cfg.toList[i.val]!)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1)
    (hArgLen : argTbl.length = cfg.dSub1)
    (hArgMem : ∀ i : Fin argTbl.length,
      x.mem (cfg.argTblPtr + 2 * i.val) = argTbl[i.val].1 ∧
      x.mem (cfg.argTblPtr + 2 * i.val + 1) = argTbl[i.val].2)
    (hDisjCfg : cfg0 + 20 ≤ out0 ∨ out0 + 8 ≤ cfg0)
    (hDisjArg : cfg.argTblPtr + 2 * argTbl.length ≤ out0 ∨ out0 + 8 ≤ cfg.argTblPtr)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitBase : Fits w (ℓ * cfg.twoLow + cfg.twoLow))
    (hFitFC : Fits w (cfg.mLit + cfg.twoLow + 7))
    (hFitArgTab : Fits w (cfg.argTblPtr + 2 * argTbl.length))
    (hFitPow : Fits w (2 * 2 ^ cfg.dSub1))
    (hFitSums : ∀ p ∈ argTbl, Fits w (p.1 + p.2))
    (hFitKOff : Fits w (min cfg.mLit (ℓ * cfg.twoLow - cfg.pad) / 8 + 1)) :
    let first := min cfg.mLit (ℓ * cfg.twoLow - cfg.pad)
    let count := min cfg.mLit (ℓ * cfg.twoLow + cfg.twoLow - cfg.pad) - first
    let kLo := first / 8
    let kHi := (first + count + 7) / 8
    let baseL := min cfg.adviceLen (2 * (findLeafRec argTbl (kLo - cfg.kOff + 1) - 2) - cfg.zPad)
    let lenL :=
      min cfg.adviceLen (2 * findLeafRec argTbl (kLo + (kHi - kLo) - cfg.kOff) - cfg.zPad) - baseL
    ∃ z3, ExecWithin w part1 x z3 (34 * cfg.dSub1 + 142) ∧
      z3.regs cfgBase = cfg0 ∧ z3.regs outFrame = out0 ∧
      z3.regs rFirst = first ∧ z3.regs rCount = count ∧
      z3.mem out0 = first ∧ z3.mem (out0 + 1) = count ∧
      z3.mem (out0 + 2) = baseL ∧ z3.mem (out0 + 3) = lenL ∧
      ∀ addr, addr < out0 ∨ out0 + 4 ≤ addr → z3.mem addr = x.mem addr := by
  dsimp only
  set first := min cfg.mLit (ℓ * cfg.twoLow - cfg.pad)
  set count := min cfg.mLit (ℓ * cfg.twoLow + cfg.twoLow - cfg.pad) - first
  have hCountLe : count ≤ cfg.twoLow := by dsimp [first, count]; omega
  have hFirstLe : first ≤ cfg.mLit := Nat.min_le_left ..
  have hFCLe : first + count + 7 ≤ cfg.mLit + cfg.twoLow + 7 := by omega
  obtain ⟨z1, hR1, hCfg1, hOut1, hF1, hC1, hmOut0, hmOut1, hFr1⟩ :=
    stepFirstCount_exec x hCfg hOut hEll hCfgMem hFit24 hFitCfg hFitOut hFitBase
  have hFr1' : ∀ a, a < out0 ∨ out0 + 4 ≤ a → z1.mem a = x.mem a := fun a ha =>
    hFr1 a (by rcases ha with h | h <;> omega) (by rcases ha with h | h <;> omega)
  obtain ⟨hCfgMem1, hArgMem1⟩ :=
    tables_of_frame hFr1' hDisjCfg hDisjArg hCfgMem hArgMem (by omega) (by omega)
  obtain ⟨z2, hR2, hCfg2, hOut2, hF2, hC2, hmOut2, hFr2⟩ :=
    stepBaseL_exec z1 hCfg1 hOut1 hF1 hC1 hCfgMem1 hTwoPow hArgLen hArgMem1 hFit24 hFitCfg
      hFitOut hFitArgTab hFitPow hFitSums hFitKOff
  have hFr2' : ∀ a, a < out0 ∨ out0 + 4 ≤ a → z2.mem a = x.mem a := fun a ha =>
    (hFr2 a (by rcases ha with h | h <;> omega)).trans (hFr1' a ha)
  obtain ⟨hCfgMem2, hArgMem2⟩ :=
    tables_of_frame hFr2' hDisjCfg hDisjArg hCfgMem hArgMem (by omega) (by omega)
  obtain ⟨z3, hR3, hCfg3, hOut3, hF3, hC3, hmOut3, hFr3⟩ :=
    stepLenL_exec z2 hCfg2 hOut2 hF2 hC2 hmOut2 hCfgMem2 hTwoPow hArgLen hArgMem2 hFit24
      hFitCfg hFitOut (hFitFC.of_le hFCLe) hFitArgTab hFitPow hFitSums
  refine ⟨z3, (hR1.seq (hR2.seq hR3)).mono (by omega), hCfg3, hOut3, hF3, hC3,
    (hFr3 _ (by omega)).trans ((hFr2 _ (by omega)).trans hmOut0),
    (hFr3 _ (by omega)).trans ((hFr2 _ (by omega)).trans hmOut1),
    (hFr3 _ (by omega)).trans hmOut2, hmOut3, fun addr ha =>
      (hFr3 addr (by rcases ha with h | h <;> omega)).trans (hFr2' addr ha)⟩

private theorem part2_exec {w cfg0 out0 first count : ℕ} {cfg : WindowCfg}
    {gateTbl : List (ℕ × ℕ)} (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hFirst : x.regs rFirst = first) (hCount : x.regs rCount = count)
    (hCfgMem : ∀ i : Fin 20, x.mem (cfg0 + i.val) = cfg.toList[i.val]!)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1) (hNPos : 0 < cfg.nVal)
    (hGateLen : gateTbl.length = cfg.dSub1)
    (hGateMem : ∀ i : Fin gateTbl.length,
      x.mem (cfg.gateTblPtr + 2 * i.val) = gateTbl[i.val].1 ∧
      x.mem (cfg.gateTblPtr + 2 * i.val + 1) = gateTbl[i.val].2)
    (hDisjCfg : cfg0 + 20 ≤ out0 ∨ out0 + 8 ≤ cfg0)
    (hDisjGate : cfg.gateTblPtr + 2 * gateTbl.length ≤ out0 ∨ out0 + 8 ≤ cfg.gateTblPtr)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitFirst : Fits w first) (hFitFC : Fits w (first + count))
    (hFitN : Fits w cfg.nVal) (hFitQEnd : Fits w (cfg.qBase + cfg.qSpan))
    (hFitGateTab : Fits w (cfg.gateTblPtr + 2 * gateTbl.length))
    (hFitPow : Fits w (2 * 2 ^ cfg.dSub1))
    (hFitSums : ∀ p ∈ gateTbl, Fits w (p.1 + p.2))
    (hFitVert : Fits w (vertBound cfg.litBase cfg.nVal cfg.headLen first))
    (hFitGHi :
      Fits w (vertBound cfg.litBase cfg.nVal cfg.headLen first - cfg.inputs + (count + 1))) :
    let gLo := vertBound cfg.litBase cfg.nVal cfg.headLen first - cfg.inputs
    let baseG := min cfg.adviceLen (2 * (findLeafRec gateTbl (gLo - cfg.gOff + 1) - 1) - cfg.zPad)
    let lenG :=
      min cfg.adviceLen (2 * findLeafRec gateTbl (gLo + (count + 1) - cfg.gOff) - cfg.zPad) - baseG
    let qStart := max first cfg.qBase
    let qEnd := min (first + count) (cfg.qBase + cfg.qSpan)
    ∃ y, ExecWithin w part2 x y (34 * cfg.dSub1 + 174) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.mem (out0 + 4) = baseG ∧ y.mem (out0 + 5) = lenG ∧
      y.mem (out0 + 6) = qStart - cfg.qBase ∧ y.mem (out0 + 7) = qEnd - qStart ∧
      ∀ addr, addr < out0 + 4 ∨ out0 + 8 ≤ addr → y.mem addr = x.mem addr := by
  dsimp only
  obtain ⟨z4, hR4, hm4, hCfg4, hOut4, hF4, hC4, hE4⟩ :=
    stepGLo_exec x hCfg hOut hFirst hCount hCfgMem hNPos hFit24 hFitCfg hFitFirst hFitN hFitVert
  obtain ⟨z5, hR5, hCfg5, hOut5, hF5, hC5, hE5, hmOut4, hFr5⟩ :=
    stepBaseG_exec z4 hCfg4 hOut4 hF4 hC4 hE4 (hm4.symm ▸ hCfgMem) hTwoPow hGateLen
      (hm4.symm ▸ hGateMem)
      hFit24 hFitCfg hFitOut hFitGateTab hFitPow hFitSums hFitGHi
  have hFr5' : ∀ a, a < out0 + 4 ∨ out0 + 8 ≤ a → z5.mem a = x.mem a := fun a ha =>
    (hFr5 a (by rcases ha with h | h <;> omega)).trans (congrFun hm4 a)
  obtain ⟨hCfgMem5, hGateMem5⟩ :=
    tables_of_frame hFr5' hDisjCfg hDisjGate hCfgMem hGateMem (by omega) (by omega)
  obtain ⟨z6, hR6, hCfg6, hOut6, hF6, hC6, hmOut5, hFr6⟩ :=
    stepLenG_exec z5 hCfg5 hOut5 hF5 hC5 hE5 hmOut4 hCfgMem5 hTwoPow hGateLen hGateMem5
      hFit24 hFitCfg hFitOut hFitGateTab hFitPow hFitSums hFitGHi
  have hFr6' : ∀ a, a < out0 + 4 ∨ out0 + 8 ≤ a → z6.mem a = x.mem a := fun a ha =>
    (hFr6 a (by rcases ha with h | h <;> omega)).trans (hFr5' a ha)
  obtain ⟨hCfgMem6, _⟩ :=
    tables_of_frame hFr6' hDisjCfg hDisjGate hCfgMem hGateMem (by omega) (by omega)
  obtain ⟨y, hR7, hCfgY, hOutY, hmOut6, hmOut7, hFr7⟩ :=
    stepQueryRange_exec z6 hCfg6 hOut6 hF6 hC6 hCfgMem6 hFit24 hFitCfg hFitOut hFitFC hFitQEnd
  refine ⟨y, (hR4.seq (hR5.seq (hR6.seq hR7))).mono (by omega), hCfgY, hOutY,
    (hFr7 _ (by omega) (by omega)).trans ((hFr6 _ (by omega)).trans hmOut4),
    (hFr7 _ (by omega) (by omega)).trans hmOut5, hmOut6, hmOut7, fun addr ha =>
      (hFr7 addr (by rcases ha with h | h <;> omega) (by rcases ha with h | h <;> omega)).trans
        (hFr6' addr ha)⟩

/-- Full specification of `ComputeWindowRanges.code`. -/
theorem exec {w cfg0 out0 ℓ : ℕ} {cfg : WindowCfg} {argTbl gateTbl : List (ℕ × ℕ)} (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0) (hEll : x.regs ell = ℓ)
    (hCfgMem : ∀ i : Fin 20, x.mem (cfg0 + i.val) = cfg.toList[i.val]!)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1)
    (hNPos : 0 < cfg.nVal)
    (hArgLen : argTbl.length = cfg.dSub1) (hGateLen : gateTbl.length = cfg.dSub1)
    (hArgMem : ∀ i : Fin argTbl.length,
      x.mem (cfg.argTblPtr + 2 * i.val) = argTbl[i.val].1 ∧
      x.mem (cfg.argTblPtr + 2 * i.val + 1) = argTbl[i.val].2)
    (hGateMem : ∀ i : Fin gateTbl.length,
      x.mem (cfg.gateTblPtr + 2 * i.val) = gateTbl[i.val].1 ∧
      x.mem (cfg.gateTblPtr + 2 * i.val + 1) = gateTbl[i.val].2)
    (hDisjCfg : cfg0 + 20 ≤ out0 ∨ out0 + 8 ≤ cfg0)
    (hDisjArg : cfg.argTblPtr + 2 * argTbl.length ≤ out0 ∨ out0 + 8 ≤ cfg.argTblPtr)
    (hDisjGate : cfg.gateTblPtr + 2 * gateTbl.length ≤ out0 ∨ out0 + 8 ≤ cfg.gateTblPtr)
    (hFit : FitsSpec w cfg0 out0 ℓ cfg argTbl gateTbl)
    (hFitN : Fits w cfg.nVal) :
    let res := computeRangesSpec cfg argTbl gateTbl ℓ
    ∃ y, ExecWithin w code x y (ticks cfg.dSub1) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.mem out0 = res.1 ∧ y.mem (out0 + 1) = res.2.1 ∧
      y.mem (out0 + 2) = res.2.2.1 ∧ y.mem (out0 + 3) = res.2.2.2.1 ∧
      y.mem (out0 + 4) = res.2.2.2.2.1 ∧ y.mem (out0 + 5) = res.2.2.2.2.2.1 ∧
      y.mem (out0 + 6) = res.2.2.2.2.2.2.1 ∧ y.mem (out0 + 7) = res.2.2.2.2.2.2.2 ∧
      ∀ addr, addr < out0 ∨ out0 + 8 ≤ addr → y.mem addr = x.mem addr := by
  dsimp only [computeRangesSpec]
  set first := min cfg.mLit (ℓ * cfg.twoLow - cfg.pad)
  set count := min cfg.mLit (ℓ * cfg.twoLow + cfg.twoLow - cfg.pad) - first
  have hCountLe : count ≤ cfg.twoLow := by dsimp [first, count]; omega
  have hFirstLe : first ≤ cfg.mLit := Nat.min_le_left ..
  obtain ⟨z3, hR1, hCfg3, hOut3, hF3, hC3, hm0, hm1, hm2, hm3, hFr1⟩ :=
    part1_exec x hCfg hOut hEll hCfgMem hTwoPow hArgLen hArgMem hDisjCfg hDisjArg
      hFit.fit24 hFit.fitCfg hFit.fitOut hFit.fitBase hFit.fitFirstCount
      hFit.fitArgTab hFit.fitPow hFit.fitArgSums hFit.fitKOff
  obtain ⟨hCfgMem3, hGateMem3⟩ :=
    tables_of_frame hFr1 hDisjCfg hDisjGate hCfgMem hGateMem (by omega) (by omega)
  obtain ⟨y, hR2, hCfgY, hOutY, hm4, hm5, hm6, hm7, hFr2⟩ :=
    part2_exec z3 hCfg3 hOut3 hF3 hC3 hCfgMem3 hTwoPow hNPos hGateLen hGateMem3
      hDisjCfg hDisjGate hFit.fit24 hFit.fitCfg hFit.fitOut
      (hFit.fitFirst.of_le (by omega)) (hFit.fitFirstCount.of_le (by omega))
      hFitN hFit.fitQEnd hFit.fitGateTab hFit.fitPow hFit.fitGateSums
      (hFit.fitVert.of_le (by omega)) (hFit.fitVert.of_le (by omega))
  refine ⟨y, (hR1.seq hR2).mono (by unfold ticks; omega), hCfgY, hOutY,
    (hFr2 _ (Or.inl (by omega))).trans hm0, (hFr2 _ (Or.inl (by omega))).trans hm1,
    (hFr2 _ (Or.inl (by omega))).trans hm2, (hFr2 _ (Or.inl (by omega))).trans hm3,
    hm4, hm5, hm6, hm7, fun addr ha =>
      (hFr2 addr (by rcases ha with h | h <;> omega)).trans
        (hFr1 addr (by rcases ha with h | h <;> omega))⟩

end ComputeWindowRanges

/-! ### Part 5: `EmitFreeWindow` (`Code .exact 19`) and `WriteFreeWindow` (`Code .exact 21`) -/

namespace EmitFreeWindow

-- Caller registers `0..7`, callee registers `8..18` (`Fin.natAdd 8`).
abbrev cfgBase : Fin 19 := 0
abbrev outFrame : Fin 19 := 1
abbrev dst : Fin 19 := 2
abbrev inputBase : Fin 19 := 3
abbrev tmp : Fin 19 := 4
abbrev tmp2 : Fin 19 := 5
abbrev unused1 : Fin 19 := 6
abbrev unused2 : Fin 19 := 7
abbrev sub0 : Fin 19 := 8
abbrev subDst : Fin 19 := 9
abbrev sub2 : Fin 19 := 10

private def embCopy : Fin 6 → Fin 19 := Fin.natAdd 8 ∘ Fin.castLE (by decide : 6 ≤ 11)
private def embNat : Fin 8 → Fin 19 := Fin.natAdd 8 ∘ Fin.castLE (by decide : 8 ≤ 11)
private def embList : Fin 10 → Fin 19 := Fin.natAdd 8 ∘ Fin.castLE (by decide : 10 ≤ 11)
private def embDel : Fin 11 → Fin 19 := Fin.natAdd 8
private def copySub : Code .exact 19 := CopyBits.code.rename embCopy
private def natSub : Code .exact 19 := WriteDelimitNat.code.rename embNat
private def listSub : Code .exact 19 := WriteEncListNatMem.code.rename embList
private def delMemSub : Code .exact 19 := WriteDelimitListNatMem.code.rename embDel
private def delProgSub : Code .exact 19 := WriteDelimitListNatProg.code.rename embDel

private def step0Prefix : Code .exact 19 :=
  .seq (ram_exact[sub0 ← *cfgBase; tmp ← #1; tmp ← cfgBase + tmp; sub2 ← *tmp; subDst ← dst])
    copySub

private def step1First : Code .exact 19 :=
  .seq (ram_exact[sub0 ← *outFrame]) natSub

private def step2Count : Code .exact 19 :=
  .seq (ram_exact[tmp ← #1; tmp ← outFrame + tmp; sub0 ← *tmp]) natSub

private def step3BaseL : Code .exact 19 :=
  .seq (ram_exact[tmp ← #2; tmp ← outFrame + tmp; sub0 ← *tmp]) natSub

private def step4AddrsL : Code .exact 19 :=
  .seq (ram_exact[tmp ← #2; tmp ← outFrame + tmp; sub0 ← *tmp;
    tmp ← #3; tmp ← outFrame + tmp; sub2 ← *tmp]) delProgSub

private def step5ValsL : Code .exact 19 :=
  .seq (ram_exact[tmp ← #2; tmp ← outFrame + tmp; sub0 ← *tmp; sub0 ← inputBase + sub0;
    tmp ← #3; tmp ← outFrame + tmp; sub2 ← *tmp]) delMemSub

private def step6BaseG : Code .exact 19 :=
  .seq (ram_exact[tmp ← #4; tmp ← outFrame + tmp; sub0 ← *tmp]) natSub

private def step7AddrsG : Code .exact 19 :=
  .seq (ram_exact[tmp ← #4; tmp ← outFrame + tmp; sub0 ← *tmp;
    tmp ← #5; tmp ← outFrame + tmp; sub2 ← *tmp]) delProgSub

private def step8ValsG : Code .exact 19 :=
  .seq (ram_exact[tmp ← #4; tmp ← outFrame + tmp; sub0 ← *tmp; sub0 ← inputBase + sub0;
    tmp ← #5; tmp ← outFrame + tmp; sub2 ← *tmp]) delMemSub

private def step9Query : Code .exact 19 :=
  .seq (ram_exact[tmp ← #19; tmp ← cfgBase + tmp; tmp ← *tmp;
    tmp2 ← #6; tmp2 ← outFrame + tmp2; tmp2 ← *tmp2; sub0 ← tmp + tmp2;
    tmp ← #7; tmp ← outFrame + tmp; sub2 ← *tmp]) listSub

private def stepFinish : Code .exact 19 :=
  ram_exact[dst ← subDst]

private def part1 : Code .exact 19 :=
  .seq step0Prefix <| .seq step1First <| .seq step2Count <| .seq step3BaseL step4AddrsL

private def part2 : Code .exact 19 :=
  .seq step5ValsL <| .seq step6BaseG <| .seq step7AddrsG <|
  .seq step8ValsG <| .seq step9Query stepFinish

/-- Emit `eFreeWindowParamsBin` at `dst` from `cfgBase`, `outFrame`, `inputBase`. -/
def code : Code .exact 19 :=
  .seq part1 part2

/-- Tick budget for `EmitFreeWindow.code` on window `win`. -/
def ticks (prefLen : ℕ) (win : FreeWindowParams) : ℕ :=
  CopyBits.ticks prefLen +
    WriteDelimitNat.ticks win.first + WriteDelimitNat.ticks win.count +
    WriteDelimitNat.ticks win.baseL + WriteDelimitListNatProg.ticks win.baseL win.addrsL.length +
    WriteDelimitListNatMem.ticks win.valsL + WriteDelimitNat.ticks win.baseG +
    WriteDelimitListNatProg.ticks win.baseG win.addrsG.length +
    WriteDelimitListNatMem.ticks win.valsG + WriteEncListNatMem.ticks win.querySlice + 55

private theorem embCopy_inj : Function.Injective embCopy :=
  (Fin.natAdd_injective 11 8).comp (Fin.castLE_injective _)

private theorem embNat_inj : Function.Injective embNat :=
  (Fin.natAdd_injective 11 8).comp (Fin.castLE_injective _)

private theorem embList_inj : Function.Injective embList :=
  (Fin.natAdd_injective 11 8).comp (Fin.castLE_injective _)

private theorem embDel_inj : Function.Injective embDel :=
  Fin.natAdd_injective 11 8

private theorem extend_embDel_lt (y : Data 11) (x : Data 19) (j : Fin 19) (hj : j.val < 8) :
    (y.extend embDel x).regs j = x.regs j :=
  extend_natAdd_lt y x j hj

private theorem extend_low_lt {m : ℕ} (hm : m ≤ 11) (y : Data m) (x : Data 19)
    (j : Fin 19) (hj : j.val < 8) :
    (y.extend (Fin.natAdd 8 ∘ Fin.castLE hm) x).regs j = x.regs j := by
  apply Data.extend_regs_of_notMem
  rintro ⟨i, hi⟩
  have hval : 8 + i.val = j.val := congrArg Fin.val hi
  omega

/-- Generic helper for emitting a `WriteDelimitNat` step reading `outFrame[slot]`. -/
private theorem emitNatStep {w cfg0 out0 inp0 cur val : ℕ} (slot : ℕ) (hSlot : slot < 8)
    (x : Data 19) (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hInp : x.regs inputBase = inp0) (hCur : x.regs subDst = cur)
    (hVal : x.mem (out0 + slot) = val)
    (hFit20 : Fits w 20) (hFitOut : Fits w (out0 + 8)) (hFitVal : Fits w val)
    (hFitDst : Fits w (cur + (Cslib.Encoding.delimit (encNat val)).length)) :
    let prep : Code .exact 19 := ram_exact[tmp ← #slot; tmp ← outFrame + tmp; sub0 ← *tmp]
    ∃ y, ExecWithin w (.seq prep natSub) x y (WriteDelimitNat.ticks val + 3) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧ y.regs inputBase = inp0 ∧
      y.regs subDst = cur + (Cslib.Encoding.delimit (encNat val)).length ∧
      MemBits y.mem cur (Cslib.Encoding.delimit (encNat val)) ∧
      (∀ a, a < cur ∨ cur + (Cslib.Encoding.delimit (encNat val)).length ≤ a →
        y.mem a = x.mem a) := by
  dsimp only
  have hS : Fits w slot := hFit20.of_le (by omega)
  have h2 : Fits w 2 := hFit20.of_le (by decide)
  have hP : ∃ z, ExecWithin w (ram_exact[tmp ← #slot; tmp ← outFrame + tmp; sub0 ← *tmp]) x z 3 ∧
      z.mem = x.mem ∧ z.regs cfgBase = cfg0 ∧ z.regs outFrame = out0 ∧
      z.regs inputBase = inp0 ∧ z.regs sub0 = val ∧ z.regs subDst = cur := by
    wram_exec [hOut, hVal, hS, hFitOut.of_le (by omega : out0 + slot ≤ out0 + 8)]
    exact ⟨rfl, hCfg, hOut, hInp, rfl, hCur⟩
  obtain ⟨z, hR1, hm1, hC1, hO1, hI1, hS0, hD1⟩ := hP
  have hRun := WriteDelimitNat.exec (w := w) val cur (z.comap embNat)
    hS0 hD1
    hFitVal (by simpa [length_delimit, encNat_apply] using hFitDst) h2
  obtain ⟨yN, hRN, hDyN, hBitsN, hFrN⟩ := hRun
  refine ⟨yN.extend embNat z, (hR1.seq (hRN.rename embNat_inj)).mono (by omega),
    (extend_low_lt _ yN z cfgBase (by decide)).trans hC1,
    (extend_low_lt _ yN z outFrame (by decide)).trans hO1,
    (extend_low_lt _ yN z inputBase (by decide)).trans hI1,
    (Data.extend_regs_of_eq embNat_inj yN z WriteDelimitNat.dst subDst rfl).trans hDyN,
    hBitsN, fun a ha => (hFrN a ha).trans (congrFun hm1 a)⟩

/-- Generic helper for emitting `WriteDelimitListNatProg` reading `(base, len)` at
`outFrame[sBase], outFrame[sLen]`. -/
private theorem emitProgStep {w cfg0 out0 inp0 cur base len : ℕ} (sBase sLen : ℕ)
    (hSB : sBase < 8) (hSL : sLen < 8)
    (x : Data 19) (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hInp : x.regs inputBase = inp0) (hCur : x.regs subDst = cur)
    (hBase : x.mem (out0 + sBase) = base) (hLen : x.mem (out0 + sLen) = len)
    (hFit20 : Fits w 20) (hFitOut : Fits w (out0 + 8)) (hFitVal : Fits w (base + len))
    (hFitDst : Fits w (cur +
      (Cslib.Encoding.delimit (encList encNat (List.range' base len))).length)) :
    let prep : Code .exact 19 :=
      ram_exact[tmp ← #sBase; tmp ← outFrame + tmp; sub0 ← *tmp;
        tmp ← #sLen; tmp ← outFrame + tmp; sub2 ← *tmp]
    ∃ y, ExecWithin w (.seq prep delProgSub) x y (WriteDelimitListNatProg.ticks base len + 6) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧ y.regs inputBase = inp0 ∧
      y.regs subDst = cur +
        (Cslib.Encoding.delimit (encList encNat (List.range' base len))).length ∧
      MemBits y.mem cur (Cslib.Encoding.delimit (encList encNat (List.range' base len))) ∧
      (∀ a, a < cur ∨
        cur + (Cslib.Encoding.delimit (encList encNat (List.range' base len))).length ≤ a →
        y.mem a = x.mem a) := by
  dsimp only
  have h2 : Fits w 2 := hFit20.of_le (by decide)
  have hP : ∃ z, ExecWithin w
      (ram_exact[tmp ← #sBase; tmp ← outFrame + tmp; sub0 ← *tmp;
        tmp ← #sLen; tmp ← outFrame + tmp; sub2 ← *tmp]) x z 6 ∧
      z.mem = x.mem ∧ z.regs cfgBase = cfg0 ∧ z.regs outFrame = out0 ∧
      z.regs inputBase = inp0 ∧ z.regs sub0 = base ∧ z.regs subDst = cur ∧ z.regs sub2 = len := by
    wram_exec [hOut, hBase, hLen, hFit20.of_le (by omega : sBase ≤ 20),
      hFit20.of_le (by omega : sLen ≤ 20),
      hFitOut.of_le (by omega : out0 + sBase ≤ out0 + 8),
      hFitOut.of_le (by omega : out0 + sLen ≤ out0 + 8)]
    exact ⟨rfl, hCfg, hOut, hInp, rfl, hCur, rfl⟩
  obtain ⟨z, hR1, hm1, hC1, hO1, hI1, hS0, hD1, hS2⟩ := hP
  have hRun := WriteDelimitListNatProg.exec (w := w) base len cur (z.comap embDel)
    hS0 hD1 hS2 hFitVal hFitDst h2
  obtain ⟨yP, hRP, hDyP, hBitsP, hFrP⟩ := hRun
  refine ⟨yP.extend embDel z, (hR1.seq (hRP.rename embDel_inj)).mono (by omega),
    (extend_embDel_lt yP z cfgBase (by decide)).trans hC1,
    (extend_embDel_lt yP z outFrame (by decide)).trans hO1,
    (extend_embDel_lt yP z inputBase (by decide)).trans hI1,
    (Data.extend_regs_of_eq embDel_inj yP z WriteDelimitListNatProg.dst subDst rfl).trans hDyP,
    hBitsP, fun a ha => (hFrP a ha).trans (congrFun hm1 a)⟩

/-- Generic helper for emitting `WriteDelimitListNatMem` reading `(base, len)` at
`outFrame[sBase], outFrame[sLen]` and values at `inputBase + base`. -/
private theorem emitMemStep {w cfg0 out0 inp0 cur base : ℕ} {xs : List ℕ} (sBase sLen : ℕ)
    (hSB : sBase < 8) (hSL : sLen < 8)
    (x : Data 19) (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hInp : x.regs inputBase = inp0) (hCur : x.regs subDst = cur)
    (hBase : x.mem (out0 + sBase) = base) (hLen : x.mem (out0 + sLen) = xs.length)
    (hVals : ∀ i : Fin xs.length, x.mem (inp0 + base + i.val) = xs[i.val])
    (hFit20 : Fits w 20) (hFitOut : Fits w (out0 + 8)) (hFitVals : ∀ v ∈ xs, Fits w v)
    (hFitArr : Fits w (inp0 + base + xs.length))
    (hFitDst : Fits w (cur + (Cslib.Encoding.delimit (encList encNat xs)).length))
    (hBelow : inp0 + base + xs.length ≤ cur) :
    let prep : Code .exact 19 :=
      ram_exact[tmp ← #sBase; tmp ← outFrame + tmp; sub0 ← *tmp; sub0 ← inputBase + sub0;
        tmp ← #sLen; tmp ← outFrame + tmp; sub2 ← *tmp]
    ∃ y, ExecWithin w (.seq prep delMemSub) x y (WriteDelimitListNatMem.ticks xs + 7) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧ y.regs inputBase = inp0 ∧
      y.regs subDst = cur + (Cslib.Encoding.delimit (encList encNat xs)).length ∧
      MemBits y.mem cur (Cslib.Encoding.delimit (encList encNat xs)) ∧
      (∀ a, a < cur ∨ cur + (Cslib.Encoding.delimit (encList encNat xs)).length ≤ a →
        y.mem a = x.mem a) := by
  dsimp only
  have h2 : Fits w 2 := hFit20.of_le (by decide)
  have hP : ∃ z, ExecWithin w
      (ram_exact[tmp ← #sBase; tmp ← outFrame + tmp; sub0 ← *tmp; sub0 ← inputBase + sub0;
        tmp ← #sLen; tmp ← outFrame + tmp; sub2 ← *tmp]) x z 7 ∧
      z.mem = x.mem ∧ z.regs cfgBase = cfg0 ∧ z.regs outFrame = out0 ∧
      z.regs inputBase = inp0 ∧ z.regs sub0 = inp0 + base ∧ z.regs subDst = cur ∧
      z.regs sub2 = xs.length := by
    wram_exec [hOut, hInp, hBase, hLen, hFit20.of_le (by omega : sBase ≤ 20),
      hFit20.of_le (by omega : sLen ≤ 20),
      hFitOut.of_le (by omega : out0 + sBase ≤ out0 + 8),
      hFitOut.of_le (by omega : out0 + sLen ≤ out0 + 8),
      hFitArr.of_le (by omega : inp0 + base ≤ inp0 + base + xs.length)]
    exact ⟨rfl, hCfg, hOut, hInp, rfl, hCur, rfl⟩
  obtain ⟨z, hR1, hm1, hC1, hO1, hI1, hS0, hD1, hS2⟩ := hP
  have hRun := WriteDelimitListNatMem.exec (w := w) (inp0 + base) cur xs (z.comap embDel)
    hS0 hD1 hS2
    (fun i => by change z.mem _ = _; rw [hm1]; exact hVals i)
    hFitVals hFitArr hFitDst (Or.inl hBelow) h2
  obtain ⟨yM, hRM, hDyM, hBitsM, hFrM⟩ := hRun
  refine ⟨yM.extend embDel z, (hR1.seq (hRM.rename embDel_inj)).mono (by omega),
    (extend_embDel_lt yM z cfgBase (by decide)).trans hC1,
    (extend_embDel_lt yM z outFrame (by decide)).trans hO1,
    (extend_embDel_lt yM z inputBase (by decide)).trans hI1,
    (Data.extend_regs_of_eq embDel_inj yM z WriteDelimitListNatMem.dst subDst rfl).trans hDyM,
    hBitsM, fun a ha => (hFrM a ha).trans (congrFun hm1 a)⟩

-- Adjacent writes preserve the earlier bits and the memory outside their union.
private theorem append_write {before mid after : ℕ → ℕ} {dst : ℕ} {xs ys : List Bool}
    (head : MemBits mid dst xs)
    (frame : ∀ a, a < dst ∨ dst + xs.length ≤ a → mid a = before a)
    (tail : MemBits after (dst + xs.length) ys ∧
      ∀ a, a < dst + xs.length ∨ dst + xs.length + ys.length ≤ a → after a = mid a) :
    MemBits after dst (xs ++ ys) ∧
      ∀ a, a < dst ∨ dst + (xs ++ ys).length ≤ a → after a = before a := by
  refine ⟨memBits_append (memBits_congr head fun a _ ha => tail.2 a (.inl ha)) tail.1, ?_⟩
  intro a outside
  rw [List.length_append] at outside
  exact (tail.2 a (by omega)).trans (frame a (by omega))

private theorem part1_exec {w cfg0 out0 inp0 dst0 : ℕ} {cfg : WindowCfg} {prefBits : List Bool}
    {win : FreeWindowParams} (x : Data 19)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hDst : x.regs dst = dst0) (hInp : x.regs inputBase = inp0)
    (hCfg0 : x.mem cfg0 = cfg.winConstPtr)
    (hCfg1 : x.mem (cfg0 + 1) = prefBits.length)
    (hPrefMem : MemBits x.mem cfg.winConstPtr prefBits)
    (hOut0 : x.mem out0 = win.first) (hOut1 : x.mem (out0 + 1) = win.count)
    (hOut2 : x.mem (out0 + 2) = win.baseL) (hOut3 : x.mem (out0 + 3) = win.addrsL.length)
    (hAddrsL : win.addrsL = List.range' win.baseL win.addrsL.length)
    (hBelowOut : out0 + 8 ≤ dst0) (hBelowPref : cfg.winConstPtr + prefBits.length ≤ dst0)
    (hFit20 : Fits w 20) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitPref : Fits w (cfg.winConstPtr + prefBits.length))
    (hFitFirst : Fits w win.first) (hFitCount : Fits w win.count)
    (hFitBaseL : Fits w (win.baseL + win.addrsL.length))
    (hFitDst : Fits w (dst0 + (prefBits ++ Cslib.Encoding.delimit (encNat win.first) ++
      Cslib.Encoding.delimit (encNat win.count) ++ Cslib.Encoding.delimit (encNat win.baseL) ++
      Cslib.Encoding.delimit (encList encNat win.addrsL)).length)) :
    let bits1 := prefBits ++ Cslib.Encoding.delimit (encNat win.first) ++
      Cslib.Encoding.delimit (encNat win.count) ++ Cslib.Encoding.delimit (encNat win.baseL) ++
      Cslib.Encoding.delimit (encList encNat win.addrsL)
    ∃ y, ExecWithin w part1 x y
        (CopyBits.ticks prefBits.length + WriteDelimitNat.ticks win.first +
          WriteDelimitNat.ticks win.count + WriteDelimitNat.ticks win.baseL +
          WriteDelimitListNatProg.ticks win.baseL win.addrsL.length + 18) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧ y.regs inputBase = inp0 ∧
      y.regs subDst = dst0 + bits1.length ∧
      MemBits y.mem dst0 bits1 ∧
      (∀ a, a < dst0 ∨ dst0 + bits1.length ≤ a → y.mem a = x.mem a) := by
  dsimp only
  have h1 : Fits w 1 := hFit20.of_le (by decide)
  have h2 : Fits w 2 := hFit20.of_le (by decide)
  set d1 := dst0 + prefBits.length
  set d2 := d1 + (Cslib.Encoding.delimit (encNat win.first)).length
  set d3 := d2 + (Cslib.Encoding.delimit (encNat win.count)).length
  set d4 := d3 + (Cslib.Encoding.delimit (encNat win.baseL)).length
  set d5 := d4 + (Cslib.Encoding.delimit (encList encNat win.addrsL)).length
  have hD5 : d5 = dst0 + (prefBits ++ Cslib.Encoding.delimit (encNat win.first) ++
      Cslib.Encoding.delimit (encNat win.count) ++ Cslib.Encoding.delimit (encNat win.baseL) ++
      Cslib.Encoding.delimit (encList encNat win.addrsL)).length := by
    simp only [d5, d4, d3, d2, d1, List.length_append, Nat.add_assoc]
  -- Step 0: `winConstPrefix`
  have hS0 : ∃ z0, ExecWithin w step0Prefix x z0 (CopyBits.ticks prefBits.length + 5) ∧
      z0.regs cfgBase = cfg0 ∧ z0.regs outFrame = out0 ∧ z0.regs inputBase = inp0 ∧
      z0.regs subDst = d1 ∧ MemBits z0.mem dst0 prefBits ∧
      ∀ a, a < dst0 ∨ d1 ≤ a → z0.mem a = x.mem a := by
    have hP : ∃ zp, ExecWithin w
        (ram_exact[sub0 ← *cfgBase; tmp ← #1; tmp ← cfgBase + tmp; sub2 ← *tmp; subDst ← dst])
        x zp 5 ∧
        zp.mem = x.mem ∧ zp.regs cfgBase = cfg0 ∧ zp.regs outFrame = out0 ∧
        zp.regs inputBase = inp0 ∧ zp.regs sub0 = cfg.winConstPtr ∧ zp.regs subDst = dst0 ∧
        zp.regs sub2 = prefBits.length := by
      wram_exec [hCfg, hDst, hCfg0, hCfg1, h1, hFitCfg.of_le (by omega : cfg0 + 1 ≤ cfg0 + 20)]
      exact ⟨rfl, hCfg, hOut, hInp, rfl, rfl, rfl⟩
    obtain ⟨zp, hRp, hmp, hCp, hOp, hIp, h0p, hDp, h2p⟩ := hP
    obtain ⟨yc, hRc, hDyc, hBitsC, hFrC⟩ :=
      copyBits_exec_bits (w := w) cfg.winConstPtr dst0 prefBits (zp.comap embCopy)
        h0p hDp h2p
        (fun i => by change zp.mem _ = _; rw [hmp]; exact hPrefMem i)
        hFitPref (hFitDst.of_le (by rw [← hD5]; dsimp [d5, d4, d3, d2, d1]; omega))
        (Or.inl hBelowPref) h1
    exact ⟨yc.extend embCopy zp, (hRp.seq (hRc.rename embCopy_inj)).mono (by omega),
      (extend_low_lt _ yc zp cfgBase (by decide)).trans hCp,
      (extend_low_lt _ yc zp outFrame (by decide)).trans hOp,
      (extend_low_lt _ yc zp inputBase (by decide)).trans hIp,
      (Data.extend_regs_of_eq embCopy_inj yc zp CopyBits.dst subDst rfl).trans hDyc,
      hBitsC, fun a ha => (hFrC a ha).trans (congrFun hmp a)⟩
  obtain ⟨z0, hR0, hC0, hO0, hI0, hD0, hB0, hFr0⟩ := hS0
  -- Step 1: `first`
  have hS1 : ∃ z1, ExecWithin w step1First z0 z1 (WriteDelimitNat.ticks win.first + 1) ∧
      z1.regs cfgBase = cfg0 ∧ z1.regs outFrame = out0 ∧ z1.regs inputBase = inp0 ∧
      z1.regs subDst = d2 ∧ MemBits z1.mem d1 (Cslib.Encoding.delimit (encNat win.first)) ∧
      ∀ a, a < d1 ∨ d2 ≤ a → z1.mem a = z0.mem a := by
    have hP : ∃ zp, ExecWithin w (ram_exact[sub0 ← *outFrame] : Code .exact 19) z0 zp 1 ∧
        zp.mem = z0.mem ∧ zp.regs cfgBase = cfg0 ∧ zp.regs outFrame = out0 ∧
        zp.regs inputBase = inp0 ∧ zp.regs sub0 = win.first ∧ zp.regs subDst = d1 := by
      have hmO0 : z0.mem out0 = win.first := (hFr0 out0 (Or.inl (by omega))).trans hOut0
      wram_exec [hO0, hmO0]
      exact ⟨rfl, hC0, hO0, hI0, rfl, hD0⟩
    obtain ⟨zp, hRp, hmp, hCp, hOp, hIp, h0p, hDp⟩ := hP
    have hFitD1 : Fits w (d1 + (Cslib.Encoding.delimit (encNat win.first)).length) :=
      hFitDst.of_le (by rw [← hD5]; dsimp [d5, d4, d3, d2]; omega)
    obtain ⟨yn, hRn, hDyn, hBitsN, hFrN⟩ :=
      WriteDelimitNat.exec (w := w) win.first d1 (zp.comap embNat)
        h0p hDp
        hFitFirst (by simpa [length_delimit, encNat_apply] using hFitD1) h2
    exact ⟨yn.extend embNat zp, (hRp.seq (hRn.rename embNat_inj)).mono (by omega),
      (extend_low_lt _ yn zp cfgBase (by decide)).trans hCp,
      (extend_low_lt _ yn zp outFrame (by decide)).trans hOp,
      (extend_low_lt _ yn zp inputBase (by decide)).trans hIp,
      (Data.extend_regs_of_eq embNat_inj yn zp WriteDelimitNat.dst subDst rfl).trans hDyn,
      hBitsN, fun a ha => (hFrN a ha).trans (congrFun hmp a)⟩
  obtain ⟨z1, hR1, hC1, hO1, hI1, hD1, hB1, hFr1⟩ := hS1
  have hBelow1 : ∀ a < dst0, z1.mem a = x.mem a := fun a ha =>
    (hFr1 a (Or.inl (by omega))).trans (hFr0 a (Or.inl ha))
  -- Step 2: `count`
  obtain ⟨z2, hR2, hC2, hO2, hI2, hD2, hB2, hFr2⟩ :=
    emitNatStep (w := w) 1 (by decide) z1 hC1 hO1 hI1 hD1
      ((hBelow1 _ (by omega)).trans hOut1) hFit20 hFitOut hFitCount
      (hFitDst.of_le (by rw [← hD5]; dsimp [d5, d4, d3]; omega))
  change z2.regs subDst = d3 at hD2
  change ∀ a, a < d2 ∨ d3 ≤ a → z2.mem a = z1.mem a at hFr2
  have hBelow2 : ∀ a < dst0, z2.mem a = x.mem a := fun a ha =>
    (hFr2 a (Or.inl (by dsimp [d2, d1]; omega))).trans (hBelow1 a ha)
  -- Step 3: `baseL`
  obtain ⟨z3, hR3, hC3, hO3, hI3, hD3, hB3, hFr3⟩ :=
    emitNatStep (w := w) 2 (by decide) z2 hC2 hO2 hI2 hD2
      ((hBelow2 _ (by omega)).trans hOut2) hFit20 hFitOut (hFitBaseL.of_le (by omega))
      (hFitDst.of_le (by rw [← hD5]; dsimp [d5, d4]; omega))
  change z3.regs subDst = d4 at hD3
  change ∀ a, a < d3 ∨ d4 ≤ a → z3.mem a = z2.mem a at hFr3
  have hBelow3 : ∀ a < dst0, z3.mem a = x.mem a := fun a ha =>
    (hFr3 a (Or.inl (by dsimp [d3, d2, d1]; omega))).trans (hBelow2 a ha)
  -- Step 4: `addrsL`
  obtain ⟨z4, hR4, hC4, hO4, hI4, hD4, hB4, hFr4⟩ :=
    emitProgStep (w := w) 2 3 (by decide) (by decide) z3 hC3 hO3 hI3 hD3
      ((hBelow3 _ (by omega)).trans hOut2) ((hBelow3 _ (by omega)).trans hOut3)
      hFit20 hFitOut hFitBaseL (by rw [← hAddrsL]; change Fits w d5; rw [hD5]; exact hFitDst)
  rw [← hAddrsL] at hD4 hB4 hFr4
  change z4.regs subDst = d5 at hD4
  change ∀ a, a < d4 ∨ d5 ≤ a → z4.mem a = z3.mem a at hFr4
  refine ⟨z4, (hR0.seq (hR1.seq (hR2.seq (hR3.seq hR4)))).mono (by omega),
    hC4, hO4, hI4, by rw [hD4, hD5], ?_⟩
  simp only [List.append_assoc]
  exact append_write hB0 hFr0 (append_write hB1 hFr1 (append_write hB2 hFr2
    (append_write hB3 hFr3 ⟨hB4, hFr4⟩)))

private theorem part2_exec {w cfg0 out0 inp0 cur qOff : ℕ} {cfg : WindowCfg}
    {win : FreeWindowParams} (x : Data 19)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hInp : x.regs inputBase = inp0) (hCur : x.regs subDst = cur)
    (hCfg19 : x.mem (cfg0 + 19) = cfg.mBase)
    (hOut2 : x.mem (out0 + 2) = win.baseL) (hOut3 : x.mem (out0 + 3) = win.addrsL.length)
    (hOut4 : x.mem (out0 + 4) = win.baseG) (hOut5 : x.mem (out0 + 5) = win.addrsG.length)
    (hOut6 : x.mem (out0 + 6) = qOff) (hOut7 : x.mem (out0 + 7) = win.querySlice.length)
    (hAddrsG : win.addrsG = List.range' win.baseG win.addrsG.length)
    (hLenVL : win.valsL.length = win.addrsL.length)
    (hLenVG : win.valsG.length = win.addrsG.length)
    (hValsL : ∀ i : Fin win.valsL.length, x.mem (inp0 + win.baseL + i.val) = win.valsL[i.val])
    (hValsG : ∀ i : Fin win.valsG.length, x.mem (inp0 + win.baseG + i.val) = win.valsG[i.val])
    (hQuery : ∀ i : Fin win.querySlice.length,
      x.mem (cfg.mBase + qOff + i.val) = win.querySlice[i.val])
    (hBelowCfg : cfg0 + 20 ≤ cur) (hBelowOut : out0 + 8 ≤ cur)
    (hBelowVL : inp0 + win.baseL + win.valsL.length ≤ cur)
    (hBelowVG : inp0 + win.baseG + win.valsG.length ≤ cur)
    (hBelowQ : cfg.mBase + qOff + win.querySlice.length ≤ cur)
    (hFit20 : Fits w 20) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitBaseG : Fits w (win.baseG + win.addrsG.length))
    (hFitValsL : ∀ v ∈ win.valsL, Fits w v) (hFitValsG : ∀ v ∈ win.valsG, Fits w v)
    (hFitQuery : ∀ v ∈ win.querySlice, Fits w v)
    (hFitArrL : Fits w (inp0 + win.baseL + win.valsL.length))
    (hFitArrG : Fits w (inp0 + win.baseG + win.valsG.length))
    (hFitArrQ : Fits w (cfg.mBase + qOff + win.querySlice.length))
    (hFitDst : Fits w (cur + (Cslib.Encoding.delimit (encList encNat win.valsL) ++
      Cslib.Encoding.delimit (encNat win.baseG) ++
      Cslib.Encoding.delimit (encList encNat win.addrsG) ++
      Cslib.Encoding.delimit (encList encNat win.valsG) ++
      encList encNat win.querySlice).length)) :
    let bits2 := Cslib.Encoding.delimit (encList encNat win.valsL) ++
      Cslib.Encoding.delimit (encNat win.baseG) ++
      Cslib.Encoding.delimit (encList encNat win.addrsG) ++
      Cslib.Encoding.delimit (encList encNat win.valsG) ++
      encList encNat win.querySlice
    ∃ y, ExecWithin w part2 x y
        (WriteDelimitListNatMem.ticks win.valsL + WriteDelimitNat.ticks win.baseG +
          WriteDelimitListNatProg.ticks win.baseG win.addrsG.length +
          WriteDelimitListNatMem.ticks win.valsG +
          WriteEncListNatMem.ticks win.querySlice + 34) ∧
      y.regs dst = cur + bits2.length ∧
      MemBits y.mem cur bits2 ∧
      (∀ a, a < cur ∨ cur + bits2.length ≤ a → y.mem a = x.mem a) := by
  dsimp only
  have h2 : Fits w 2 := hFit20.of_le (by decide)
  set d6 := cur + (Cslib.Encoding.delimit (encList encNat win.valsL)).length
  set d7 := d6 + (Cslib.Encoding.delimit (encNat win.baseG)).length
  set d8 := d7 + (Cslib.Encoding.delimit (encList encNat win.addrsG)).length
  set d9 := d8 + (Cslib.Encoding.delimit (encList encNat win.valsG)).length
  set d10 := d9 + (encList encNat win.querySlice).length
  have hD10 : d10 = cur + (Cslib.Encoding.delimit (encList encNat win.valsL) ++
      Cslib.Encoding.delimit (encNat win.baseG) ++
      Cslib.Encoding.delimit (encList encNat win.addrsG) ++
      Cslib.Encoding.delimit (encList encNat win.valsG) ++
      encList encNat win.querySlice).length := by
    simp only [d10, d9, d8, d7, d6, List.length_append, Nat.add_assoc]
  -- Step 5: `valsL`
  obtain ⟨z5, hR5, hC5, hO5, hI5, hD5, hB5, hFr5⟩ :=
    emitMemStep (w := w) (xs := win.valsL) 2 3 (by decide) (by decide) x hCfg hOut hInp hCur
      hOut2 (hOut3.trans hLenVL.symm) hValsL hFit20 hFitOut hFitValsL hFitArrL
      (hFitDst.of_le (by rw [← hD10]; dsimp [d10, d9, d8, d7, d6]; omega)) hBelowVL
  change z5.regs subDst = d6 at hD5
  change ∀ a, a < cur ∨ d6 ≤ a → z5.mem a = x.mem a at hFr5
  have hBelow5 : ∀ a < cur, z5.mem a = x.mem a := fun a ha => hFr5 a (Or.inl ha)
  -- Step 6: `baseG`
  obtain ⟨z6, hR6, hC6, hO6, hI6, hD6, hB6, hFr6⟩ :=
    emitNatStep (w := w) 4 (by decide) z5 hC5 hO5 hI5 hD5
      ((hBelow5 _ (by omega)).trans hOut4) hFit20 hFitOut (hFitBaseG.of_le (by omega))
      (hFitDst.of_le (by rw [← hD10]; dsimp [d10, d9, d8, d7]; omega))
  change z6.regs subDst = d7 at hD6
  change ∀ a, a < d6 ∨ d7 ≤ a → z6.mem a = z5.mem a at hFr6
  have hBelow6 : ∀ a < cur, z6.mem a = x.mem a := fun a ha =>
    (hFr6 a (Or.inl (by dsimp [d6]; omega))).trans (hBelow5 a ha)
  -- Step 7: `addrsG`
  obtain ⟨z7, hR7, hC7, hO7, hI7, hD7, hB7, hFr7⟩ :=
    emitProgStep (w := w) 4 5 (by decide) (by decide) z6 hC6 hO6 hI6 hD6
      ((hBelow6 _ (by omega)).trans hOut4) ((hBelow6 _ (by omega)).trans hOut5)
      hFit20 hFitOut hFitBaseG
      (by rw [← hAddrsG]; exact hFitDst.of_le (by rw [← hD10]; dsimp [d10, d9, d8]; omega))
  rw [← hAddrsG] at hD7 hB7 hFr7
  change z7.regs subDst = d8 at hD7
  change ∀ a, a < d7 ∨ d8 ≤ a → z7.mem a = z6.mem a at hFr7
  have hBelow7 : ∀ a < cur, z7.mem a = x.mem a := fun a ha =>
    (hFr7 a (Or.inl (by dsimp [d7, d6]; omega))).trans (hBelow6 a ha)
  -- Step 8: `valsG`
  obtain ⟨z8, hR8, hC8, hO8, hI8, hD8, hB8, hFr8⟩ :=
    emitMemStep (w := w) (xs := win.valsG) 4 5 (by decide) (by decide) z7 hC7 hO7 hI7 hD7
      ((hBelow7 _ (by omega)).trans hOut4)
      ((hBelow7 _ (by omega)).trans (hOut5.trans hLenVG.symm))
      (fun i => (hBelow7 _ (by have := i.isLt; omega)).trans (hValsG i))
      hFit20 hFitOut hFitValsG hFitArrG
      (hFitDst.of_le (by rw [← hD10]; dsimp [d10, d9]; omega))
      (by dsimp [d8, d7, d6]; omega)
  change z8.regs subDst = d9 at hD8
  change ∀ a, a < d8 ∨ d9 ≤ a → z8.mem a = z7.mem a at hFr8
  have hBelow8 : ∀ a < cur, z8.mem a = x.mem a := fun a ha =>
    (hFr8 a (Or.inl (by dsimp [d8, d7, d6]; omega))).trans (hBelow7 a ha)
  -- Step 9: `querySlice`
  have hS9 : ∃ z9, ExecWithin w step9Query z8 z9 (WriteEncListNatMem.ticks win.querySlice + 10) ∧
      z9.regs subDst = d10 ∧ MemBits z9.mem d9 (encList encNat win.querySlice) ∧
      ∀ a, a < d9 ∨ d10 ≤ a → z9.mem a = z8.mem a := by
    have hP : ∃ zp, ExecWithin w
        (ram_exact[tmp ← #19; tmp ← cfgBase + tmp; tmp ← *tmp;
          tmp2 ← #6; tmp2 ← outFrame + tmp2; tmp2 ← *tmp2; sub0 ← tmp + tmp2;
          tmp ← #7; tmp ← outFrame + tmp; sub2 ← *tmp]) z8 zp 10 ∧
        zp.mem = z8.mem ∧ zp.regs sub0 = cfg.mBase + qOff ∧ zp.regs subDst = d9 ∧
        zp.regs sub2 = win.querySlice.length := by
      have hm19 : z8.mem (cfg0 + 19) = cfg.mBase := (hBelow8 _ (by omega)).trans hCfg19
      have hm6 : z8.mem (out0 + 6) = qOff := (hBelow8 _ (by omega)).trans hOut6
      have hm7 : z8.mem (out0 + 7) = win.querySlice.length := (hBelow8 _ (by omega)).trans hOut7
      wram_exec [hC8, hO8, hm19, hm6, hm7,
        hFit20.of_le (by decide : 19 ≤ 20), hFit20.of_le (by decide : 6 ≤ 20),
        hFit20.of_le (by decide : 7 ≤ 20),
        hFitCfg.of_le (by omega : cfg0 + 19 ≤ cfg0 + 20),
        hFitOut.of_le (by omega : out0 + 6 ≤ out0 + 8),
        hFitOut.of_le (by omega : out0 + 7 ≤ out0 + 8),
        hFitArrQ.of_le (by omega : cfg.mBase + qOff ≤ cfg.mBase + qOff + win.querySlice.length)]
      exact ⟨rfl, rfl, hD8, rfl⟩
    obtain ⟨zp, hRp, hmp, h0p, hDp, h2p⟩ := hP
    obtain ⟨yl, hRl, hDyl, hBitsL, hFrL⟩ :=
      WriteEncListNatMem.exec (w := w) (cfg.mBase + qOff) d9 win.querySlice (zp.comap embList)
        h0p hDp h2p
        (fun i => by
          change zp.mem _ = _; rw [hmp, hBelow8 _ (by have := i.isLt; omega)]; exact hQuery i)
        hFitQuery hFitArrQ (by rw [← hD10] at hFitDst; exact hFitDst)
        (Or.inl (by dsimp [d9, d8, d7, d6]; omega)) h2
    exact ⟨yl.extend embList zp, (hRp.seq (hRl.rename embList_inj)).mono (by omega),
      (Data.extend_regs_of_eq embList_inj yl zp WriteEncListNatMem.dst subDst rfl).trans hDyl,
      hBitsL, fun a ha => (hFrL a ha).trans (congrFun hmp a)⟩
  obtain ⟨z9, hR9, hD9, hB9, hFr9⟩ := hS9
  -- Step 10: `dst ← subDst`
  let y := z9.set dst (z9.regs subDst)
  have hR10 : ExecWithin w stepFinish z9 y 1 := ExecWithin.copy
  refine ⟨y, (hR5.seq (hR6.seq (hR7.seq (hR8.seq (hR9.seq hR10))))).mono (by omega),
    hD9.trans hD10, ?_⟩
  simp only [List.append_assoc]
  exact append_write hB5 hFr5 (append_write hB6 hFr6 (append_write hB7 hFr7
    (append_write hB8 hFr8 ⟨hB9, hFr9⟩)))

/-- Full specification of `EmitFreeWindow.code`: writes `eFreeWindowParamsBin win` at `dst0`
assuming `outFrame[0..7]` holds `(first, count, baseL, lenL, baseG, lenG, qOff, qLen)` and all
read-only arrays lie strictly below `dst0`. -/
theorem exec {w cfg0 out0 inp0 dst0 qOff : ℕ} {cfg : WindowCfg} {prefBits : List Bool}
    {win : FreeWindowParams} (x : Data 19)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hDst : x.regs dst = dst0) (hInp : x.regs inputBase = inp0)
    (hPrefEq : prefBits = freeWindowConstPrefix win.w win.n win.t win.pc win.origStartRow
      win.adviceLen win.R win.sz win.wc)
    (hCfg0 : x.mem cfg0 = cfg.winConstPtr)
    (hCfg1 : x.mem (cfg0 + 1) = prefBits.length)
    (hCfg19 : x.mem (cfg0 + 19) = cfg.mBase)
    (hPrefMem : MemBits x.mem cfg.winConstPtr prefBits)
    (hOut0 : x.mem out0 = win.first) (hOut1 : x.mem (out0 + 1) = win.count)
    (hOut2 : x.mem (out0 + 2) = win.baseL) (hOut3 : x.mem (out0 + 3) = win.addrsL.length)
    (hOut4 : x.mem (out0 + 4) = win.baseG) (hOut5 : x.mem (out0 + 5) = win.addrsG.length)
    (hOut6 : x.mem (out0 + 6) = qOff) (hOut7 : x.mem (out0 + 7) = win.querySlice.length)
    (hAddrsL : win.addrsL = List.range' win.baseL win.addrsL.length)
    (hAddrsG : win.addrsG = List.range' win.baseG win.addrsG.length)
    (hLenVL : win.valsL.length = win.addrsL.length)
    (hLenVG : win.valsG.length = win.addrsG.length)
    (hValsL : ∀ i : Fin win.valsL.length, x.mem (inp0 + win.baseL + i.val) = win.valsL[i.val])
    (hValsG : ∀ i : Fin win.valsG.length, x.mem (inp0 + win.baseG + i.val) = win.valsG[i.val])
    (hQuery : ∀ i : Fin win.querySlice.length,
      x.mem (cfg.mBase + qOff + i.val) = win.querySlice[i.val])
    (hBelowCfg : cfg0 + 20 ≤ dst0) (hBelowOut : out0 + 8 ≤ dst0)
    (hBelowPref : cfg.winConstPtr + prefBits.length ≤ dst0)
    (hBelowVL : inp0 + win.baseL + win.valsL.length ≤ dst0)
    (hBelowVG : inp0 + win.baseG + win.valsG.length ≤ dst0)
    (hBelowQ : cfg.mBase + qOff + win.querySlice.length ≤ dst0)
    (hFit20 : Fits w 20) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitPref : Fits w (cfg.winConstPtr + prefBits.length))
    (hFitFirst : Fits w win.first) (hFitCount : Fits w win.count)
    (hFitBaseL : Fits w (win.baseL + win.addrsL.length))
    (hFitBaseG : Fits w (win.baseG + win.addrsG.length))
    (hFitValsL : ∀ v ∈ win.valsL, Fits w v) (hFitValsG : ∀ v ∈ win.valsG, Fits w v)
    (hFitQuery : ∀ v ∈ win.querySlice, Fits w v)
    (hFitArrL : Fits w (inp0 + win.baseL + win.valsL.length))
    (hFitArrG : Fits w (inp0 + win.baseG + win.valsG.length))
    (hFitArrQ : Fits w (cfg.mBase + qOff + win.querySlice.length))
    (hFitDst : Fits w (dst0 + (eFreeWindowParamsBin win).length)) :
    ∃ y, ExecWithin w code x y (ticks prefBits.length win) ∧
      y.regs dst = dst0 + (eFreeWindowParamsBin win).length ∧
      MemBits y.mem dst0 (eFreeWindowParamsBin win) ∧
      (∀ a, a < dst0 ∨ dst0 + (eFreeWindowParamsBin win).length ≤ a → y.mem a = x.mem a) := by
  set bits1 := prefBits ++ Cslib.Encoding.delimit (encNat win.first) ++
    Cslib.Encoding.delimit (encNat win.count) ++ Cslib.Encoding.delimit (encNat win.baseL) ++
    Cslib.Encoding.delimit (encList encNat win.addrsL)
  set bits2 := Cslib.Encoding.delimit (encList encNat win.valsL) ++
    Cslib.Encoding.delimit (encNat win.baseG) ++
    Cslib.Encoding.delimit (encList encNat win.addrsG) ++
    Cslib.Encoding.delimit (encList encNat win.valsG) ++
    encList encNat win.querySlice
  have hBinEq : eFreeWindowParamsBin win = bits1 ++ bits2 := by
    dsimp only [bits1, bits2]; rw [hPrefEq, eFreeWindowParamsBin_eq win]; simp [List.append_assoc]
  have hLenTot : (eFreeWindowParamsBin win).length = bits1.length + bits2.length := by
    rw [hBinEq, List.length_append]
  obtain ⟨z1, hR1, hC1, hO1, hI1, hD1, hB1, hFr1⟩ :=
    part1_exec x hCfg hOut hDst hInp hCfg0 hCfg1 hPrefMem hOut0 hOut1 hOut2 hOut3 hAddrsL
      hBelowOut hBelowPref hFit20 hFitCfg hFitOut hFitPref hFitFirst hFitCount hFitBaseL
      (hFitDst.of_le (by rw [hLenTot]; dsimp [bits1]; omega))
  change z1.regs subDst = dst0 + bits1.length at hD1
  change MemBits z1.mem dst0 bits1 at hB1
  change ∀ a, a < dst0 ∨ dst0 + bits1.length ≤ a → z1.mem a = x.mem a at hFr1
  have hBel1 : ∀ a < dst0, z1.mem a = x.mem a := fun a ha => hFr1 a (Or.inl ha)
  obtain ⟨y, hR2, hDy, hB2, hFr2⟩ :=
    part2_exec z1 hC1 hO1 hI1 hD1 ((hBel1 _ (by omega)).trans hCfg19)
      ((hBel1 _ (by omega)).trans hOut2) ((hBel1 _ (by omega)).trans hOut3)
      ((hBel1 _ (by omega)).trans hOut4) ((hBel1 _ (by omega)).trans hOut5)
      ((hBel1 _ (by omega)).trans hOut6) ((hBel1 _ (by omega)).trans hOut7)
      hAddrsG hLenVL hLenVG
      (fun i => (hBel1 _ (by have := i.isLt; omega)).trans (hValsL i))
      (fun i => (hBel1 _ (by have := i.isLt; omega)).trans (hValsG i))
      (fun i => (hBel1 _ (by have := i.isLt; omega)).trans (hQuery i))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      hFit20 hFitCfg hFitOut hFitBaseG hFitValsL hFitValsG hFitQuery hFitArrL hFitArrG hFitArrQ
      (hFitDst.of_le (by rw [hLenTot]; dsimp [bits2]; omega))
  change y.regs dst = dst0 + bits1.length + bits2.length at hDy
  change MemBits y.mem (dst0 + bits1.length) bits2 at hB2
  change ∀ a, a < dst0 + bits1.length ∨ dst0 + bits1.length + bits2.length ≤ a →
    y.mem a = z1.mem a at hFr2
  refine ⟨y, (hR1.seq hR2).mono (by unfold ticks; omega), by rw [hDy, hLenTot]; omega, ?_⟩
  rw [hBinEq]
  exact append_write hB1 hFr1 ⟨hB2, hFr2⟩

end EmitFreeWindow

namespace WriteFreeWindow

-- `ComputeWindowRanges` uses `Fin 21` with `cfgBase=0, outFrame=1, ell=2`, and `EmitFreeWindow`
-- uses `Fin 19` with `cfgBase=0, outFrame=1, dst=2, inputBase=3`.
-- Keep `cfgBase=0, outFrame=1, ell=2`; save `dst` in `21`, `inputBase` in `22` on `Code .exact 23`.
abbrev cfgBase : Fin 23 := 0
abbrev outFrame : Fin 23 := 1
abbrev ell : Fin 23 := 2
abbrev inpTmp : Fin 23 := 3
abbrev dstSave : Fin 23 := 21
abbrev inpSave : Fin 23 := 22

private def embComp : Fin 21 → Fin 23 := Fin.castLE (by decide : 21 ≤ 23)
private def embEmit : Fin 19 → Fin 23 := Fin.castLE (by decide : 19 ≤ 23)

/-- Compute all 8 window ranges into `outFrame[0..7]` and emit `eFreeWindowParamsBin` at
`dstSave`, storing the updated end pointer back into `dstSave`. -/
def code : Code .exact 23 :=
  .seq (ComputeWindowRanges.code.rename embComp) <|
    .seq (ram_exact[ell ← dstSave; inpTmp ← inpSave]) <|
      .seq (EmitFreeWindow.code.rename embEmit) <|
        ram_exact[dstSave ← ell]

/-- Tick budget for `WriteFreeWindow.code`. -/
def ticks (dSub1 prefLen : ℕ) (win : FreeWindowParams) : ℕ :=
  ComputeWindowRanges.ticks dSub1 + EmitFreeWindow.ticks prefLen win + 3

theorem exec {w cfg0 out0 inp0 dst0 ℓ : ℕ} {cfg : WindowCfg} {argTbl gateTbl : List (ℕ × ℕ)}
    {prefBits : List Bool} {win : FreeWindowParams} (x : Data 23)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hEll : x.regs ell = ℓ) (hDst : x.regs dstSave = dst0) (hInp : x.regs inpSave = inp0)
    (hCfgMem : ∀ i : Fin 20, x.mem (cfg0 + i.val) = cfg.toList[i.val]!)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1)
    (hNPos : 0 < cfg.nVal)
    (hArgLen : argTbl.length = cfg.dSub1) (hGateLen : gateTbl.length = cfg.dSub1)
    (hArgMem : ∀ i : Fin argTbl.length,
      x.mem (cfg.argTblPtr + 2 * i.val) = argTbl[i.val].1 ∧
      x.mem (cfg.argTblPtr + 2 * i.val + 1) = argTbl[i.val].2)
    (hGateMem : ∀ i : Fin gateTbl.length,
      x.mem (cfg.gateTblPtr + 2 * i.val) = gateTbl[i.val].1 ∧
      x.mem (cfg.gateTblPtr + 2 * i.val + 1) = gateTbl[i.val].2)
    (hPrefEq : prefBits = freeWindowConstPrefix win.w win.n win.t win.pc win.origStartRow
      win.adviceLen win.R win.sz win.wc)
    (hPrefLen : cfg.winConstLen = prefBits.length)
    (hPrefMem : MemBits x.mem cfg.winConstPtr prefBits)
    (hWinSpec :
      let res := computeRangesSpec cfg argTbl gateTbl ℓ
      win.first = res.1 ∧ win.count = res.2.1 ∧
      win.baseL = res.2.2.1 ∧ win.addrsL.length = res.2.2.2.1 ∧
      win.baseG = res.2.2.2.2.1 ∧ win.addrsG.length = res.2.2.2.2.2.1 ∧
      win.querySlice.length = res.2.2.2.2.2.2.2)
    (hAddrsL : win.addrsL = List.range' win.baseL win.addrsL.length)
    (hAddrsG : win.addrsG = List.range' win.baseG win.addrsG.length)
    (hLenVL : win.valsL.length = win.addrsL.length)
    (hLenVG : win.valsG.length = win.addrsG.length)
    (hValsL : ∀ i : Fin win.valsL.length, x.mem (inp0 + win.baseL + i.val) = win.valsL[i.val])
    (hValsG : ∀ i : Fin win.valsG.length, x.mem (inp0 + win.baseG + i.val) = win.valsG[i.val])
    (hQuery : ∀ i : Fin win.querySlice.length,
      x.mem (cfg.mBase + (computeRangesSpec cfg argTbl gateTbl ℓ).2.2.2.2.2.2.1 + i.val) =
        win.querySlice[i.val])
    (hDisjCfgOut : cfg0 + 20 ≤ out0 ∨ out0 + 8 ≤ cfg0)
    (hDisjArgOut : cfg.argTblPtr + 2 * argTbl.length ≤ out0 ∨ out0 + 8 ≤ cfg.argTblPtr)
    (hDisjGateOut : cfg.gateTblPtr + 2 * gateTbl.length ≤ out0 ∨ out0 + 8 ≤ cfg.gateTblPtr)
    (hDisjPrefOut : cfg.winConstPtr + prefBits.length ≤ out0 ∨ out0 + 8 ≤ cfg.winConstPtr)
    (hDisjVLOut : inp0 + win.baseL + win.valsL.length ≤ out0 ∨ out0 + 8 ≤ inp0 + win.baseL)
    (hDisjVGOut : inp0 + win.baseG + win.valsG.length ≤ out0 ∨ out0 + 8 ≤ inp0 + win.baseG)
    (hDisjQOut :
      cfg.mBase + (computeRangesSpec cfg argTbl gateTbl ℓ).2.2.2.2.2.2.1 + win.querySlice.length ≤
        out0 ∨
      out0 + 8 ≤ cfg.mBase + (computeRangesSpec cfg argTbl gateTbl ℓ).2.2.2.2.2.2.1)
    (hBelowCfg : cfg0 + 20 ≤ dst0) (hBelowOut : out0 + 8 ≤ dst0)
    (hBelowPref : cfg.winConstPtr + prefBits.length ≤ dst0)
    (hBelowVL : inp0 + win.baseL + win.valsL.length ≤ dst0)
    (hBelowVG : inp0 + win.baseG + win.valsG.length ≤ dst0)
    (hBelowQ :
      cfg.mBase + (computeRangesSpec cfg argTbl gateTbl ℓ).2.2.2.2.2.2.1 + win.querySlice.length ≤
        dst0)
    (hFitComp : ComputeWindowRanges.FitsSpec w cfg0 out0 ℓ cfg argTbl gateTbl)
    (hFitN : Fits w cfg.nVal)
    (hFitPref : Fits w (cfg.winConstPtr + prefBits.length))
    (hFitBaseL : Fits w (win.baseL + win.addrsL.length))
    (hFitBaseG : Fits w (win.baseG + win.addrsG.length))
    (hFitValsL : ∀ v ∈ win.valsL, Fits w v) (hFitValsG : ∀ v ∈ win.valsG, Fits w v)
    (hFitQuery : ∀ v ∈ win.querySlice, Fits w v)
    (hFitArrL : Fits w (inp0 + win.baseL + win.valsL.length))
    (hFitArrG : Fits w (inp0 + win.baseG + win.valsG.length))
    (hFitArrQ :
      Fits w (cfg.mBase + (computeRangesSpec cfg argTbl gateTbl ℓ).2.2.2.2.2.2.1 +
        win.querySlice.length))
    (hFitDst : Fits w (dst0 + (eFreeWindowParamsBin win).length)) :
    ∃ y, ExecWithin w code x y (ticks cfg.dSub1 prefBits.length win) ∧
      y.regs dstSave = dst0 + (eFreeWindowParamsBin win).length ∧
      MemBits y.mem dst0 (eFreeWindowParamsBin win) ∧
      (∀ a, (a < out0 ∨ out0 + 8 ≤ a) →
        (a < dst0 ∨ dst0 + (eFreeWindowParamsBin win).length ≤ a) → y.mem a = x.mem a) := by
  obtain ⟨hW0, hW1, hW2, hW3, hW4, hW5, hW7⟩ := hWinSpec
  set qOff := (computeRangesSpec cfg argTbl gateTbl ℓ).2.2.2.2.2.2.1
  obtain ⟨y1, hR1raw, hCfgY1, hOutY1, hmO0, hmO1, hmO2, hmO3, hmO4, hmO5, hmO6, hmO7, hFr1⟩ :=
    ComputeWindowRanges.exec (w := w) (x.comap embComp)
      hCfg hOut hEll
      hCfgMem hTwoPow hNPos hArgLen hGateLen hArgMem hGateMem
      hDisjCfgOut hDisjArgOut hDisjGateOut hFitComp hFitN
  have hR1 : ExecWithin w (ComputeWindowRanges.code.rename embComp) x (y1.extend embComp x)
      (ComputeWindowRanges.ticks cfg.dSub1) :=
    hR1raw.rename (Fin.castLE_injective _)
  set z1 := y1.extend embComp x
  have hFr1' : ∀ a, a < out0 ∨ out0 + 8 ≤ a → z1.mem a = x.mem a := hFr1
  have hCfg1 : z1.regs cfgBase = cfg0 :=
    (extend_castLE_apply _ y1 x ComputeWindowRanges.cfgBase).trans hCfgY1
  have hOut1 : z1.regs outFrame = out0 :=
    (extend_castLE_apply _ y1 x ComputeWindowRanges.outFrame).trans hOutY1
  have hDst1 : z1.regs dstSave = dst0 := (extend_castLE_ge _ y1 x dstSave (by decide)).trans hDst
  have hInp1 : z1.regs inpSave = inp0 := (extend_castLE_ge _ y1 x inpSave (by decide)).trans hInp
  have hS2 : ∃ z2,
      ExecWithin w (ram_exact[ell ← dstSave; inpTmp ← inpSave] : Code .exact 23) z1 z2 2 ∧
      z2.mem = z1.mem ∧ z2.regs cfgBase = cfg0 ∧ z2.regs outFrame = out0 ∧
      z2.regs ell = dst0 ∧ z2.regs inpTmp = inp0 := by
    wram_exec [hDst1, hInp1]
    exact ⟨rfl, hCfg1, hOut1, rfl, rfl⟩
  obtain ⟨z2, hR2, hm2, hCfg2, hOut2, hEll2, hInp2⟩ := hS2
  have hFr2 : ∀ a, a < out0 ∨ out0 + 8 ≤ a → z2.mem a = x.mem a := fun a ha => by
    rw [hm2]; exact hFr1' a ha
  have hCfgZ2 : ∀ i : Fin 20, z2.mem (cfg0 + i.val) = cfg.toList[i.val]! := fun i =>
    (hFr2 _ (by rcases hDisjCfgOut with h | h <;> omega)).trans (hCfgMem i)
  have hFitFirst : Fits w win.first := by
    rw [hW0]; exact hFitComp.fitFirst.of_le (by dsimp [computeRangesSpec]; omega)
  have hFitCount : Fits w win.count := by
    rw [hW1]; exact hFitComp.fitFirstCount.of_le (by dsimp [computeRangesSpec]; omega)
  obtain ⟨y3, hR3raw, hDy3, hBits3, hFr3⟩ :=
    EmitFreeWindow.exec (w := w) (cfg := cfg) (prefBits := prefBits) (win := win) (qOff := qOff)
      (z2.comap embEmit)
      hCfg2 hOut2 hEll2 hInp2
      hPrefEq
      (by change z2.mem cfg0 = _; simpa [WindowCfg.toList] using hCfgZ2 ⟨0, by decide⟩)
      (by change z2.mem (cfg0 + 1) = _; rw [← hPrefLen]; exact hCfgZ2 ⟨1, by decide⟩)
      (by change z2.mem (cfg0 + 19) = _; exact hCfgZ2 ⟨19, by decide⟩)
      (fun i => by
        change z2.mem _ = _
        rw [hFr2 _ (by have := i.isLt; rcases hDisjPrefOut with h | h <;> omega)]
        exact hPrefMem i)
      (by change z2.mem out0 = _; rw [hm2, hW0]; exact hmO0)
      (by change z2.mem (out0 + 1) = _; rw [hm2, hW1]; exact hmO1)
      (by change z2.mem (out0 + 2) = _; rw [hm2, hW2]; exact hmO2)
      (by change z2.mem (out0 + 3) = _; rw [hm2, hW3]; exact hmO3)
      (by change z2.mem (out0 + 4) = _; rw [hm2, hW4]; exact hmO4)
      (by change z2.mem (out0 + 5) = _; rw [hm2, hW5]; exact hmO5)
      (by change z2.mem (out0 + 6) = _; rw [hm2]; exact hmO6)
      (by change z2.mem (out0 + 7) = _; rw [hm2, hW7]; exact hmO7)
      hAddrsL hAddrsG hLenVL hLenVG
      (fun i => by
        change z2.mem _ = _; rw [hFr2 _ (by have := i.isLt; rcases hDisjVLOut with h | h <;> omega)]
        exact hValsL i)
      (fun i => by
        change z2.mem _ = _; rw [hFr2 _ (by have := i.isLt; rcases hDisjVGOut with h | h <;> omega)]
        exact hValsG i)
      (fun i => by
        change z2.mem _ = _; rw [hFr2 _ (by have := i.isLt; rcases hDisjQOut with h | h <;> omega)]
        exact hQuery i)
      hBelowCfg hBelowOut hBelowPref hBelowVL hBelowVG hBelowQ
      (hFitComp.fit24.of_le (by decide)) hFitComp.fitCfg hFitComp.fitOut hFitPref
      hFitFirst hFitCount hFitBaseL hFitBaseG hFitValsL hFitValsG hFitQuery
      hFitArrL hFitArrG hFitArrQ hFitDst
  have hR3 : ExecWithin w (EmitFreeWindow.code.rename embEmit) z2 (y3.extend embEmit z2)
      (EmitFreeWindow.ticks prefBits.length win) :=
    hR3raw.rename (Fin.castLE_injective _)
  set z3 := y3.extend embEmit z2
  have hEll3 : z3.regs ell = dst0 + (eFreeWindowParamsBin win).length :=
    (extend_castLE_apply _ y3 z2 EmitFreeWindow.dst).trans hDy3
  let y := z3.set dstSave (z3.regs ell)
  have hR4 : ExecWithin w (ram_exact[dstSave ← ell] : Code .exact 23) z3 y 1 := ExecWithin.copy
  exact ⟨y, (hR1.seq (hR2.seq (hR3.seq hR4))).mono (by unfold ticks; omega), hEll3,
    hBits3, fun a haOut haDst => (hFr3 a haDst).trans (hFr2 a haOut)⟩

end WriteFreeWindow

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
