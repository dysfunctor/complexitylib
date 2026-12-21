/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.ExactNotation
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

private theorem append_write_eq {before mid after : ℕ → ℕ} {dst m n : ℕ} {xs ys : List Bool}
    (hm : xs.length = m) (hn : ys.length = n)
    (head : MemBits mid dst xs)
    (frame : ∀ a, a < dst ∨ dst + m ≤ a → mid a = before a)
    (tail : MemBits after (dst + m) ys ∧
      ∀ a, a < dst + m ∨ dst + m + n ≤ a → after a = mid a) :
    MemBits after dst (xs ++ ys) ∧
      ∀ a, a < dst ∨ dst + (m + n) ≤ a → after a = before a := by
  subst hm; subst hn
  simpa only [List.length_append, Nat.add_assoc] using append_write head frame tail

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

/-- Address of the halo word selected by a lane and its affine-XOR descriptor. -/
abbrev address (base lane : ℕ) (entry : ℕ × ℕ × ℕ) : ℕ :=
  let (offset, mask, stride) := entry
  base + (offset + (mask ^^^ lane) * stride)

theorem exec {w : ℕ} (tblBase cB0 s0 dst0 : ℕ) (entries : List (ℕ × ℕ × ℕ)) (x : Data 12)
    (hTbl : x.regs tblPtr = tblBase) (hCB : x.regs cBBase = cB0)
    (hS : x.regs sVal = s0) (hDst : x.regs dst = dst0) (hRem : x.regs rem = entries.length)
    (hEntries : ∀ i : Fin entries.length,
      let (offset, mask, stride) := entries[i.val]
      x.mem (tblBase + 3 * i.val) = offset ∧
      x.mem (tblBase + 3 * i.val + 1) = mask ∧
      x.mem (tblBase + 3 * i.val + 2) = stride)
    (hFitTbl : Fits w (tblBase + 3 * entries.length))
    (hFitDst : Fits w (dst0 + entries.length))
    (hFitXor : ∀ e ∈ entries,
      let (_, mask, _) := e
      Fits w (mask ^^^ s0))
    (hFitAddr : ∀ e ∈ entries, Fits w (address cB0 s0 e))
    (hDisjTbl : tblBase + 3 * entries.length ≤ dst0 ∨ dst0 + entries.length ≤ tblBase)
    (hDisjCB : ∀ e ∈ entries,
      address cB0 s0 e < dst0 ∨ dst0 + entries.length ≤ address cB0 s0 e)
    (hFit1 : Fits w 1) :
    ∃ y, ExecWithin w code x y (ticks entries.length) ∧
      y.regs dst = dst0 + entries.length ∧
      (∀ i : Fin entries.length,
        y.mem (dst0 + i.val) = x.mem (address cB0 s0 entries[i.val])) ∧
      (∀ a, a < dst0 ∨ dst0 + entries.length ≤ a → y.mem a = x.mem a) := by
  have h0 : Fits w 0 := hFit1.of_le (by decide)
  suffices hLoop : ∀ k ≤ entries.length, ∀ z : Data 12,
      z.regs tblPtr = tblBase + 3 * k → z.regs cBBase = cB0 → z.regs sVal = s0 →
      z.regs dst = dst0 + k → z.regs rem = entries.length - k →
      z.regs zero = 0 → z.regs one = 1 →
      (∀ i : Fin entries.length, i.val < k →
        z.mem (dst0 + i.val) = x.mem (address cB0 s0 entries[i.val])) →
      (∀ a, a < dst0 ∨ dst0 + k ≤ a → z.mem a = x.mem a) →
      ∃ y, ExecWithin w (.loop (.lt zero rem) body) z y (16 * (entries.length - k) + 2) ∧
        y.regs dst = dst0 + entries.length ∧
        (∀ i : Fin entries.length,
          y.mem (dst0 + i.val) = x.mem (address cB0 s0 entries[i.val])) ∧
        (∀ a, a < dst0 ∨ dst0 + entries.length ≤ a → y.mem a = x.mem a) by
    obtain ⟨y, hRunL, hDy, hOutY, hFrY⟩ := hLoop 0 (Nat.zero_le _) ((x.set zero 0).set one 1)
      (by wram_simp [hTbl]) (by wram_simp [hCB]) (by wram_simp [hS]) (by wram_simp [hDst])
      (by wram_simp [hRem]) (by wram_simp) rfl (fun _ hi => by omega) (fun _ _ => rfl)
    exact ⟨y, (((ExecWithin.const h0).seq (ExecWithin.const hFit1)).seq hRunL).mono
      (by unfold ticks; omega), hDy, hOutY, hFrY⟩
  intro k hk
  induction hdiff : entries.length - k generalizing k with
  | zero =>
    intro z _ _ _ hdz hrz hz _ hPrev hFr
    obtain rfl : k = entries.length := by omega
    refine ⟨z, (ExecWithin.loop_exit ?_).mono (by omega), hdz, fun i => hPrev i i.isLt, hFr⟩
    change ¬z.regs zero < z.regs rem; rw [hz, hrz]; simp
  | succ d ih =>
    intro z htz hcz hsz hdz hrz hz ho hPrev hFr
    have hklt : k < entries.length := by omega
    have hgo : (Cond.lt zero rem).Holds z := by
      change z.regs zero < z.regs rem; rw [hz, hrz]; exact Nat.succ_pos d
    set e := entries[k]
    have heMem : e ∈ entries := List.getElem_mem hklt
    have hTblFr (j : ℕ) (hj : j < 3) : z.mem (tblBase + 3 * k + j) = x.mem (tblBase + 3 * k + j) :=
      hFr _ (by rcases hDisjTbl with h | h <;> omega)
    have hE := hEntries ⟨k, hklt⟩
    have hCBAt : z.mem (address cB0 s0 e) = x.mem (address cB0 s0 e) :=
      hFr _ ((hDisjCB e heMem).imp_right fun h => (Nat.add_le_add_left hk _).trans h)
    have hFitA := hFitAddr e heMem
    dsimp only [address] at hCBAt hFitA
    have hFitS := hFitA.of_le (Nat.le_add_left ..)
    have hStep : ∃ z', ExecWithin w body z z' 14 ∧
        z'.regs tblPtr = tblBase + 3 * (k + 1) ∧ z'.regs cBBase = cB0 ∧ z'.regs sVal = s0 ∧
        z'.regs dst = dst0 + (k + 1) ∧ z'.regs rem = d ∧ z'.regs zero = 0 ∧ z'.regs one = 1 ∧
        z'.mem (dst0 + k) = x.mem (address cB0 s0 e) ∧
        ∀ a, a ≠ dst0 + k → z'.mem a = z.mem a := by
      have hE0 : z.mem (tblBase + 3 * k) = e.1 := by
        have h0 := hTblFr 0 (by omega); rw [Nat.add_zero] at h0; exact h0.trans hE.1
      have hE1 : z.mem (tblBase + 3 * k + 1) = e.2.1 := (hTblFr 1 (by omega)).trans hE.2.1
      have hE2 : z.mem (tblBase + 3 * k + 2) = e.2.2 := (hTblFr 2 (by omega)).trans hE.2.2
      wram_exec [body, htz, hcz, hsz, hdz, hrz, hz, ho, hE0, hE1, hE2, hCBAt,
        hFitXor e heMem, hFitS.of_le (Nat.le_add_left ..), hFitS, hFitA, hFitTbl, hFitDst]
      exact ⟨by change tblBase + 3 * k + 1 + 1 + 1 = _; omega, hcz, hsz, rfl, rfl, hz, ho,
        by simp [Data.set, Data.write], fun a hne => by
          simp only [Data.set, Data.write, Function.update_of_ne hne]⟩
    obtain ⟨z', hRunB, ht', hc', hs', hd', hr', hz', ho', hmK, hFr'⟩ := hStep
    obtain ⟨y, hRunRest, hDy, hOutY, hFrY⟩ := ih (k + 1) (by omega) (by omega) z'
      ht' hc' hs' hd' hr' hz' ho'
      (fun i hi => by
        by_cases hik : i.val = k
        · rw [show entries[i.val] = e by simp only [e, hik], hik]; exact hmK
        · exact (hFr' _ (by omega)).trans (hPrev i (by omega)))
      (fun a ha => (hFr' a (by omega)).trans (hFr a (by omega)))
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

private abbrev RecvRegs (tCur dir0 pay0 wArr0 stArr0 q s0 dCur remV : ℕ) (z : Data 16) : Prop :=
  z.regs tblPtr = tCur ∧ z.regs dirBase = dir0 ∧ z.regs payBase = pay0 ∧
  z.regs widthArr = wArr0 ∧ z.regs startArr = stArr0 ∧ z.regs qDir = q ∧
  z.regs sVal = s0 ∧ z.regs dst = dCur ∧ z.regs rem = remV ∧ z.regs zero = 0

private theorem body_exec {w : ℕ} (tCur dir0 pay0 wArr0 stArr0 q s0 dCur remN : ℕ)
    (e1 e2 : ℕ) (dirB payB : List Bool) (wVal stVal : ℕ) (z : Data 16)
    (hRegs : RecvRegs tCur dir0 pay0 wArr0 stArr0 q s0 dCur (remN + 1) z)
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
      RecvRegs (tCur + 2) dir0 pay0 wArr0 stArr0 q s0 (dCur + (q + wVal)) remN z5 ∧
      MemBits z5.mem dCur (dirB ++ payB) ∧
      (∀ a, a < dCur ∨ dCur + (q + wVal) ≤ a → z5.mem a = z.mem a) := by
  obtain ⟨ht, hd, hp, hwA, hstA, hq, hs, hdz, hrz, hzz⟩ := hRegs
  unfold body prepDir copySub prepPay finishIter
  have hFitXor : Fits w (e2 ^^^ s0) := hFitArc.of_le (by omega)
  have hFitDir' : Fits w (dir0 + (e1 + (e2 ^^^ s0)) * q + dirB.length) := hDL ▸ hFitDir
  have hFitDst1 : Fits w (dCur + dirB.length) := hFitDst.of_le (by omega)
  wram_exec [ht, hd, hq, hs, hdz, hE1, hE2, hFit1, hFitT2, hFitXor, hFitArc, hFitDir]
  wram_call (copyBits_exec_bits (dir0 + (e1 + (e2 ^^^ s0)) * q) dCur dirB
      (hDisj := Or.inl (by rw [hDL]; exact hDirBelow))) renamed
    [hDirMem, hFitDir', hFitDst1] with z2 ⟨⟨hd2, bitsD, frD⟩, regs2⟩
  have hE1_2 : z2.mem tCur = e1 := (frD _ (Or.inl (by omega))).trans hE1
  have hE2_2 : z2.mem (tCur + 1) = e2 := (frD _ (Or.inl (by omega))).trans hE2
  have hWAt2 : z2.mem (wArr0 + (e1 + (e2 ^^^ s0))) = wVal :=
    (frD _ (Or.inl hArrBelow.1)).trans hWAt
  have hStAt2 : z2.mem (stArr0 + (e1 + (e2 ^^^ s0))) = stVal :=
    (frD _ (Or.inl hArrBelow.2)).trans hStAt
  have hPayM2 : MemBits z2.mem (pay0 + stVal) payB :=
    fun i => (frD _ (Or.inl (by have := i.isLt; omega))).trans (hPayMem i)
  have hFitPay' : Fits w (pay0 + stVal + payB.length) := hPL ▸ hFitPay
  have hFitDst2 : Fits w (dCur + q + payB.length) := hFitDst.of_le (by omega)
  wram_exec [regs2, ht, hd, hp, hwA, hstA, hq, hs, hrz, hzz, hd2, hDL, hE1_2, hE2_2, hWAt2,
    hStAt2, hFit1, hFitT2, hFitRem, hFitXor, hFitArc, hFitArr.1, hFitArr.2, hFitPay]
  wram_call (copyBits_exec_bits (pay0 + stVal) (dCur + q) payB
      (hDisj := Or.inl (by rw [hPL]; omega))) renamed
    [hPayM2, hFitPay', hFitDst2] with z4 ⟨⟨hd4, bitsP, frP⟩, regs4⟩
  wram_exec [regs4, hd4, hPL]
  dsimp only [RecvRegs]
  wram_simp *
  have ⟨hb, hf⟩ := append_write_eq (before := z.mem) hDL hPL bitsD
    (fun a ha => by wram_simp [frD a (hDL.symm ▸ ha)])
    ⟨bitsP, fun a ha => by wram_simp [frP a (hPL.symm ▸ ha)]⟩
  exact ⟨by unfold CopyBits.ticks; omega, by omega, hb, hf⟩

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
  set block : ℕ × ℕ → List Bool := fun e =>
    dirBits (e.1 + (e.2 ^^^ s0)) ++ payBits (e.1 + (e.2 ^^^ s0))
  suffices hLoop : ∀ (es : List (ℕ × ℕ)) (tCur dCur : ℕ) (z : Data 16),
      RecvRegs tCur dir0 pay0 wArr0 stArr0 q s0 dCur es.length z →
      (∀ a < dst0, z.mem a = x.mem a) → dst0 ≤ dCur →
      (∀ i : Fin es.length, x.mem (tCur + 2 * i.val) = es[i.val].1 ∧
        x.mem (tCur + 2 * i.val + 1) = es[i.val].2) →
      (∀ e ∈ es, e ∈ entries) → tCur + 2 * es.length ≤ dst0 →
      Fits w (tCur + 2 * es.length) → Fits w (dCur + (es.flatMap block).length) →
      ∃ y, ExecWithin w (.loop (.lt zero rem) body) z y
          (((es.map fun e => wFn (e.1 + (e.2 ^^^ s0))).map fun len => 7 * q + 7 * len + 36).sum +
            2) ∧
        y.regs dst = dCur + (es.flatMap block).length ∧
        MemBits y.mem dCur (es.flatMap block) ∧
        (∀ a, a < dCur ∨ dCur + (es.flatMap block).length ≤ a → y.mem a = z.mem a) by
    obtain ⟨y, hRunL, hDy, hBitsY, hFrY⟩ := hLoop entries tblBase dst0 (x.set zero 0)
      (by dsimp only [RecvRegs]; wram_simp [hTbl, hDir, hPay, hWArr, hStArr, hQ, hS, hDst, hRem])
      (fun _ _ => rfl) le_rfl hEntries (fun _ h => h) hTblBelow hFitTbl hFitDst
    exact ⟨y, ((ExecWithin.const h0).seq hRunL).mono (by unfold ticks; omega), hDy, hBitsY, hFrY⟩
  intro es
  induction es with
  | nil =>
    intro tCur dCur z hRegs _ _ _ _ _ _ _
    refine ⟨z, (ExecWithin.loop_exit ?_).mono (by simp), by simpa using hRegs.2.2.2.2.2.2.2.1,
      memBits_nil z.mem dCur, fun _ _ => rfl⟩
    change ¬z.regs zero < z.regs rem
    rw [hRegs.2.2.2.2.2.2.2.2.2, hRegs.2.2.2.2.2.2.2.2.1]
    simp
  | cons e rest ih =>
    intro tCur dCur z hRegs hBelow hdGe hEnt hSub hTB hFT hFD
    have hgo : (Cond.lt zero rem).Holds z := by
      change z.regs zero < z.regs rem
      rw [hRegs.2.2.2.2.2.2.2.2.2, hRegs.2.2.2.2.2.2.2.2.1]
      simp
    have heIn : e ∈ entries := hSub e (List.mem_cons_self ..)
    set arcIdx := e.1 + (e.2 ^^^ s0)
    have hDL : (dirBits arcIdx).length = q := hDirLen e heIn
    have hPL : (payBits arcIdx).length = wFn arcIdx := hPayLen e heIn
    have hBL : (block e).length = q + wFn arcIdx := by
      simp only [block, List.length_append]
      exact congrArg₂ (· + ·) hDL hPL
    have hRestLen : ((e :: rest).flatMap block).length =
        q + wFn arcIdx + (rest.flatMap block).length := by
      rw [List.flatMap_cons, List.length_append, hBL]
    have hE1 : z.mem tCur = e.1 :=
      (hBelow _ (by simp only [List.length_cons] at hTB; omega)).trans
        (by simpa using (hEnt ⟨0, Nat.zero_lt_succ _⟩).1)
    have hE2 : z.mem (tCur + 1) = e.2 :=
      (hBelow _ (by simp only [List.length_cons] at hTB; omega)).trans
        (by simpa using (hEnt ⟨0, Nat.zero_lt_succ _⟩).2)
    obtain ⟨z5, hBodyRun, hRegs5, hBits5, hFrZ5⟩ :=
      body_exec tCur dir0 pay0 wArr0 stArr0 q s0 dCur rest.length e.1 e.2
        (dirBits arcIdx) (payBits arcIdx) (wFn arcIdx) (stFn arcIdx) z hRegs hE1 hE2 hDL hPL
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
    have hEntRest (i : Fin rest.length) :
        x.mem (tCur + 2 + 2 * i.val) = rest[i.val].1 ∧
        x.mem (tCur + 2 + 2 * i.val + 1) = rest[i.val].2 := by
      simpa only [Fin.val_mk, List.getElem_cons_succ,
        show tCur + 2 + 2 * i.val = tCur + 2 * (i.val + 1) by omega] using
        hEnt ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    obtain ⟨y, hRunRest, hDy, hBitsRest, hFrRest⟩ :=
      ih (tCur + 2) (dCur + (q + wFn arcIdx)) z5 hRegs5
        (fun a ha => (hFrZ5 a (Or.inl (by omega))).trans (hBelow a ha)) (by omega) hEntRest
        (fun e' he' => hSub e' (List.mem_cons_of_mem _ he'))
        (by simp only [List.length_cons] at hTB; omega)
        (hFT.of_le (by simp only [List.length_cons]; omega))
        (hFD.of_le (by rw [hRestLen]; omega))
    refine ⟨y, (ExecWithin.loop_iter hgo hBodyRun hRunRest).mono (by
      simp only [List.map_cons, List.sum_cons]; dsimp only [arcIdx]; omega),
      by rw [hRestLen]; omega, ?_⟩
    rw [List.flatMap_cons]
    exact append_write_eq hBL rfl hBits5 hFrZ5 ⟨hBitsRest, hFrRest⟩ |> fun ⟨hb, hf⟩ =>
      ⟨hb, by rwa [← hBL, ← List.length_append] at hf⟩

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

private theorem length_pair_flatMap (l : List Bool) :
    (l.flatMap fun b => [true, b]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons _ _ ih =>
    simp [ih]
    omega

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
      change ¬z.regs zero < z.regs prefRem
      rw [hz, hp]
      simp
    | succ p ih =>
      intro cur z hp hr hs hd hz ho ht hFitC
      have hgo : (Cond.lt zero prefRem).Holds z := by
        change z.regs zero < z.regs prefRem
        rw [hz, hp]
        simp
      have hStep : ∃ z', ExecWithin w prefBody z z' 5 ∧
          z'.regs prefRem = p ∧ z'.regs rRem = r ∧ z'.regs sCur = (BitString.equivFin r s).val ∧
          z'.regs dst = cur + 2 ∧ z'.regs zero = 0 ∧ z'.regs one = 1 ∧ z'.regs two = 2 ∧
          MemBits z'.mem cur [true, false] ∧ ∀ a, a < cur ∨ cur + 2 ≤ a → z'.mem a = z.mem a := by
        wram_exec [prefBody, hp, hd, hz, ho, hFitC]
        refine ⟨rfl, hr, hs, rfl, hz, ho, ht,
          memBits_pair (by wram_simp [Bool.toNat_true]) (by wram_simp [Bool.toNat_false]),
          fun a ha => by wram_simp⟩
      obtain ⟨z', hRunB, hp', hr', hs', hd', hz', ho', ht', hBits', hFr'⟩ := hStep
      obtain ⟨z1, hRunRest, hr1, hs1, hd1, hz1, ho1, ht1, hBits1, hFr1⟩ :=
        ih (cur + 2) z' hp' hr' hs' hd' hz' ho' ht' (hFitC.of_le (by omega))
      refine ⟨z1, (ExecWithin.loop_iter hgo hRunB hRunRest).mono (by omega), hr1, hs1,
        by omega, hz1, ho1, ht1, ?_⟩
      rw [List.replicate_succ, List.flatMap_cons]
      simpa only [List.length_cons, List.length_nil, Nat.add_zero, Nat.mul_succ, Nat.add_comm 2]
        using append_write_eq rfl (by rw [length_pair_flatMap, List.length_replicate]) hBits' hFr'
          ⟨hBits1, hFr1⟩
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
      change ¬z.regs zero < z.regs rRem
      rw [hz, hr]
      simp
    | succ k ih =>
      intro sk cur z hr hs hd hz ho ht hFitSk hFitC
      have hgo : (Cond.lt zero rRem).Holds z := by
        change z.regs zero < z.regs rRem
        rw [hz, hr]
        simp
      have ⟨hMod, hDiv⟩ := lsb_bits_tail k sk
      have hStep : ∃ z', ExecWithin w sBody z z' 7 ∧
          z'.regs rRem = k ∧ z'.regs sCur = (BitString.equivFin k (fun i => sk i.succ)).val ∧
          z'.regs dst = cur + 2 ∧ z'.regs zero = 0 ∧ z'.regs one = 1 ∧ z'.regs two = 2 ∧
          MemBits z'.mem cur [true, sk 0] ∧ ∀ a, a < cur ∨ cur + 2 ≤ a → z'.mem a = z.mem a := by
        wram_exec [sBody, hr, hs, hd, hz, ho, ht, hFit2, hFitSk, hFitC]
        refine ⟨rfl, hDiv, rfl, hz, ho, ht,
          memBits_pair (by wram_simp [Bool.toNat_true]) (by wram_simp [hMod]),
          fun a ha => by wram_simp⟩
      obtain ⟨z', hRunB, hr', hs', hd', hz', ho', ht', hBits', hFr'⟩ := hStep
      obtain ⟨z2, hRunRest, hd2, hz2, ho2, hBits2, hFr2⟩ :=
        ih (fun i => sk i.succ) (cur + 2) z' hr' hs' hd' hz' ho' ht'
          (by rw [← hDiv]; exact hFitSk.of_le (Nat.div_le_self _ 2)) (hFitC.of_le (by omega))
      refine ⟨z2, (ExecWithin.loop_iter hgo hRunB hRunRest).mono (by omega), by omega, hz2, ho2, ?_⟩
      rw [List.ofFn_succ, List.flatMap_cons]
      simpa only [List.length_cons, List.length_nil, Nat.add_zero, Nat.mul_succ, Nat.add_comm 2]
        using append_write_eq rfl (by rw [length_pair_flatMap, List.length_ofFn]) hBits' hFr'
          ⟨hBits2, hFr2⟩
  wram_exec [code, init, hPref, hR, hS, hDst, hFit2]
  wram_call (hPrefLoop pref dst0) [hFitDst.of_le (show dst0 + 2 * pref ≤ _ by omega)]
    with z1 ⟨hR1, hS1, hD1, hZ1, hO1, hT1, hBitsP, hFr1⟩
  wram_call (hSLoop r s (dst0 + 2 * pref)) [hR1, hS1, hD1, hZ1, hO1, hT1, hFitS,
    hFitDst.of_le (show dst0 + 2 * pref + 2 * r ≤ _ by omega)] with z2 ⟨hD2, hZ2, hO2, hBitsS, hFr2⟩
  wram_exec [finish, hD2, hZ2, hO2, hFitDst]
  have hLenSh : (Cslib.Encoding.delimit (List.replicate pref false ++ List.ofFn s)).length =
      2 * (pref + r) + 1 := by
    rw [length_delimit, List.length_append, List.length_replicate, List.length_ofFn]
  refine ⟨by unfold ticks; omega, by wram_simp [hLenSh]; omega, ?_⟩
  rw [hLenSh, delimit_eq_flatMap_append, List.flatMap_append, List.append_assoc]
  have hPLen : ((List.replicate pref false).flatMap fun b => [true, b]).length = 2 * pref := by
    rw [length_pair_flatMap, List.length_replicate]
  have hSLen : ((List.ofFn s).flatMap fun b => [true, b]).length = 2 * r := by
    rw [length_pair_flatMap, List.length_ofFn]
  have hEnd : MemBits ((z2.write (dst0 + 2 * pref + 2 * r) 0).set dst
      (dst0 + 2 * pref + 2 * r + 1)).mem (dst0 + 2 * pref + 2 * r) [false] ∧
      ∀ a, a < dst0 + 2 * pref + 2 * r ∨ dst0 + 2 * pref + 2 * r + 1 ≤ a →
        ((z2.write (dst0 + 2 * pref + 2 * r) 0).set dst
          (dst0 + 2 * pref + 2 * r + 1)).mem a = z2.mem a :=
    ⟨memBits_singleton (by
        simp only [Data.set_mem, Data.write_mem, Function.update_self, Bool.toNat_false]),
      fun a ha => by
        simp only [Data.set_mem, Data.write_mem,
          Function.update_of_ne (show a ≠ dst0 + 2 * pref + 2 * r by omega)]⟩
  have hAll := append_write_eq hPLen (by rw [List.length_append, hSLen, List.length_singleton])
    hBitsP hFr1 (append_write_eq hSLen List.length_singleton hBitsS hFr2 hEnd)
  exact ⟨hAll.1, fun a ha => hAll.2 a (by omega)⟩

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

/-- Memory holds the 20-word `WindowCfg` record at `cfg0`. -/
private abbrev CfgMem (mem : ℕ → ℕ) (cfg0 : ℕ) (cfg : WindowCfg) : Prop :=
  ∀ i : Fin 20, mem (cfg0 + i.val) = cfg.toList[i.val]!

/-- Memory holds a 2-word-per-entry pair table at `ptr`. -/
private abbrev PairTblMem (mem : ℕ → ℕ) (ptr : ℕ) (tbl : List (ℕ × ℕ)) : Prop :=
  ∀ i : Fin tbl.length, mem (ptr + 2 * i.val) = tbl[i.val].1 ∧
    mem (ptr + 2 * i.val + 1) = tbl[i.val].2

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

/-- Offset into the query tape, in words, for the literal window of lane `ℓ`. -/
abbrev WindowCfg.queryOffset (c : WindowCfg) (argTbl gateTbl : List (ℕ × ℕ)) (ℓ : ℕ) : ℕ :=
  let (_, _, _, _, _, _, offset, _) := computeRangesSpec c argTbl gateTbl ℓ
  offset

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

/-- Run `findLeafSub` on `cfgBase[tblSlot]` and clamp `2 * (flAcc - subK) - zPad` by `adviceLen`
into register `b`, preserving `cfgBase, outFrame, rFirst, rCount, e` and all memory. -/
private def leafToAdvice (tblSlot subK : ℕ) : Code .exact 21 :=
  .seq (ram_exact[a ← #tblSlot; a ← cfgBase + a; flTab ← *a;
      a ← #13; a ← cfgBase + a; flRem ← *a;
      a ← #14; a ← cfgBase + a; flPow ← *a]) <|
    .seq findLeafSub <|
    .seq (ram_exact[a ← #subK]) <|
    .seq (satSub b flAcc a) <|
    .seq (ram_exact[a ← #2; b ← a * b; a ← #12; a ← cfgBase + a; c ← *a]) <|
    .seq (satSub b b c) <|
    .seq (ram_exact[a ← #5; a ← cfgBase + a; d ← *a]) <|
    minInPlace b d

private def leafBaseTail (tblSlot subK outSlot : ℕ) : Code .exact 21 :=
  .seq (ram_exact[a ← #1; flG ← flG + a]) <|
    .seq (leafToAdvice tblSlot subK) <|
    ram_exact[a ← #outSlot; a ← outFrame + a; *a ← b]

private def leafLenTail (tblSlot baseSlot outSlot : ℕ) : Code .exact 21 :=
  .seq (leafToAdvice tblSlot 0) <|
    .seq (ram_exact[a ← #baseSlot; a ← outFrame + a; c ← *a]) <|
    .seq (satSub b b c) <|
    ram_exact[a ← #outSlot; a ← outFrame + a; *a ← b]

/-- Prepare `FindLeafLoop` for `qStartL` on `argTbl`, run it, store `baseL` at `outFrame[2]`. -/
private def stepBaseL : Code .exact 21 :=
  .seq (ram_exact[a ← #8; b ← rFirst / a; a ← #11; a ← cfgBase + a; c ← *a]) <|
    .seq (satSub flG b c) (leafBaseTail 16 2 2)

/-- Prepare `FindLeafLoop` for `qEndL` on `argTbl`, run it, store `lenL` at `outFrame[3]`. -/
private def stepLenL : Code .exact 21 :=
  .seq (ram_exact[a ← #8; b ← rFirst / a;
      c ← #7; d ← rFirst + rCount; d ← d + c; d ← d / a]) <|
    .seq (satSub d d b) <|
    .seq (ram_exact[d ← b + d; a ← #11; a ← cfgBase + a; c ← *a]) <|
    .seq (satSub flG d c) (leafLenTail 16 2 3)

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
  .seq (ram_exact[a ← #10; a ← cfgBase + a; c ← *a]) <|
    .seq (satSub flG e c) (leafBaseTail 15 1 4)

/-- Run `FindLeafLoop` on `gateTbl` for `lenG` (`outFrame[5]`) using `e = gLo` and `outFrame[4]`. -/
private def stepLenG : Code .exact 21 :=
  .seq (ram_exact[a ← #1; b ← rCount + a; b ← e + b; a ← #10; a ← cfgBase + a; c ← *a]) <|
    .seq (satSub flG b c) (leafLenTail 15 4 5)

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
    (hCfgMem : CfgMem x.mem cfg0 cfg)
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
    (h : CfgMem mem cfg0 cfg) :
    mem (cfg0 + 5) = cfg.adviceLen ∧ mem (cfg0 + 12) = cfg.zPad ∧
    mem (cfg0 + 13) = cfg.dSub1 ∧ mem (cfg0 + 14) = cfg.twoPowDSub1 :=
  ⟨h 5, h 12, h 13, h 14⟩

/-- A leaf lookup preserves the ten caller registers and every memory cell. -/
private theorem findLeafSub_exec {w : ℕ} (base g : ℕ) (tbl : List (ℕ × ℕ)) (x : Data 21)
    (hTab : x.regs flTab = base) (hRem : x.regs flRem = tbl.length)
    (hPow : x.regs flPow = 2 ^ tbl.length) (hG : x.regs flG = g)
    (hMem : PairTblMem x.mem base tbl)
    (hFit : Fits w (base + 2 * tbl.length)) (hFitPow : Fits w (2 ^ tbl.length))
    (hSums : ∀ p ∈ tbl, Fits w (p.1 + p.2)) (hFit2 : Fits w 2) :
    ∃ y, ExecWithin w findLeafSub x y (FindLeafLoop.ticks tbl.length) ∧
      y.mem = x.mem ∧ (∀ j : Fin 21, j.val < 10 → y.regs j = x.regs j) ∧
      y.regs flAcc = findLeafRec tbl g := by
  obtain ⟨y, run, mem, acc⟩ := FindLeafLoop.exec base g tbl (x.comap (Fin.natAdd 10))
    hTab hRem hPow hG hMem hFit hFitPow hSums hFit2
  refine ⟨y.extend (Fin.natAdd 10 : Fin 11 → Fin 21) x, run.rename (Fin.natAdd_injective 11 10),
    mem, extend_natAdd_lt (k := 10) y x,
    (extend_natAdd_apply (k := 10) y x FindLeafLoop.acc).trans acc⟩

section StepExec

variable {w cfg0 out0 first count : ℕ} {cfg : WindowCfg}

private theorem leafToAdvice_exec {tblPtr g eVal : ℕ} {tbl : List (ℕ × ℕ)}
    (tblSlot subK : ℕ) (hSlot : tblSlot < 20) (hSubK : subK ≤ 2) (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hFirst : x.regs rFirst = first) (hCount : x.regs rCount = count)
    (hE : x.regs e = eVal) (hG : x.regs flG = g)
    (hCfgMem : CfgMem x.mem cfg0 cfg) (hTblPtr : x.mem (cfg0 + tblSlot) = tblPtr)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1)
    (hTblLen : tbl.length = cfg.dSub1) (hTblMem : PairTblMem x.mem tblPtr tbl)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20))
    (hFitTab : Fits w (tblPtr + 2 * tbl.length))
    (hFitPow : Fits w (2 * 2 ^ cfg.dSub1)) (hFitSums : ∀ p ∈ tbl, Fits w (p.1 + p.2)) :
    ∃ y, ExecWithin w (leafToAdvice tblSlot subK) x y (17 * cfg.dSub1 + 37) ∧
      y.mem = x.mem ∧ y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.regs rFirst = first ∧ y.regs rCount = count ∧ y.regs e = eVal ∧
      y.regs b = min cfg.adviceLen (2 * (findLeafRec tbl g - subK) - cfg.zPad) := by
  obtain ⟨hAdvice, hPad, hDepth, hPower⟩ := leafConfig hCfgMem
  have hLeaf := hTblLen ▸ findLeafRec_le tbl g
  wram_exec [leafToAdvice, hCfg, hTblPtr, hDepth, hPower]
  wram_call (findLeafSub_exec tblPtr g tbl) [hG, hTblLen, hTwoPow, hTblMem] with y ⟨hm, regs, acc⟩
  wram_exec
  wram_call satSub_exec [acc]
  wram_exec [regs, hCfg, hm, hPad, acc]
  wram_call satSub_exec
  wram_exec [regs, hCfg, hm, hAdvice]
  wram_call minInPlace_exec
  refine ⟨by unfold FindLeafLoop.ticks; omega, ?_⟩
  wram_simp [regs, hm, hCfg, hOut, hFirst, hCount, hE]

private theorem leafBaseTail_exec {tblPtr g eVal : ℕ} {tbl : List (ℕ × ℕ)}
    (tblSlot subK outSlot : ℕ) (hSlot : tblSlot < 20) (hSubK : subK ≤ 2) (hOutS : outSlot < 8)
    (x : Data 21) (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hFirst : x.regs rFirst = first) (hCount : x.regs rCount = count)
    (hE : x.regs e = eVal) (hG : x.regs flG = g)
    (hCfgMem : CfgMem x.mem cfg0 cfg) (hTblPtr : x.mem (cfg0 + tblSlot) = tblPtr)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1)
    (hTblLen : tbl.length = cfg.dSub1) (hTblMem : PairTblMem x.mem tblPtr tbl)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitG : Fits w (g + 1)) (hFitTab : Fits w (tblPtr + 2 * tbl.length))
    (hFitPow : Fits w (2 * 2 ^ cfg.dSub1)) (hFitSums : ∀ p ∈ tbl, Fits w (p.1 + p.2)) :
    ∃ y, ExecWithin w (leafBaseTail tblSlot subK outSlot) x y (17 * cfg.dSub1 + 42) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.regs rFirst = first ∧ y.regs rCount = count ∧ y.regs e = eVal ∧
      y.mem (out0 + outSlot) = min cfg.adviceLen (2 * (findLeafRec tbl (g + 1) - subK) - cfg.zPad) ∧
      ∀ addr, addr ≠ out0 + outSlot → y.mem addr = x.mem addr := by
  wram_exec [leafBaseTail, hG]
  wram_call (leafToAdvice_exec tblSlot subK hSlot hSubK)
    [hCfg, hOut, hFirst, hCount, hE, hCfgMem, hTblPtr, hTwoPow, hTblLen, hTblMem, hFitTab]
    with y ⟨hm, hCfg1, hOut1, hF1, hC1, hE1, hB1⟩
  wram_exec [hOut1, hB1]
  wram_simp [hCfg1, hOut1, hF1, hC1, hE1]
  intro addr h; wram_simp [hm]

private theorem leafLenTail_exec {tblPtr g eVal baseV : ℕ} {tbl : List (ℕ × ℕ)}
    (tblSlot baseSlot outSlot : ℕ) (hSlot : tblSlot < 20) (hBaseS : baseSlot < 8)
    (hOutS : outSlot < 8) (x : Data 21) (hCfg : x.regs cfgBase = cfg0)
    (hOut : x.regs outFrame = out0) (hFirst : x.regs rFirst = first)
    (hCount : x.regs rCount = count) (hE : x.regs e = eVal) (hG : x.regs flG = g)
    (hBase : x.mem (out0 + baseSlot) = baseV) (hCfgMem : CfgMem x.mem cfg0 cfg)
    (hTblPtr : x.mem (cfg0 + tblSlot) = tblPtr) (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1)
    (hTblLen : tbl.length = cfg.dSub1) (hTblMem : PairTblMem x.mem tblPtr tbl)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitTab : Fits w (tblPtr + 2 * tbl.length))
    (hFitPow : Fits w (2 * 2 ^ cfg.dSub1)) (hFitSums : ∀ p ∈ tbl, Fits w (p.1 + p.2)) :
    ∃ y, ExecWithin w (leafLenTail tblSlot baseSlot outSlot) x y (17 * cfg.dSub1 + 46) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.regs rFirst = first ∧ y.regs rCount = count ∧
      y.mem (out0 + outSlot) = min cfg.adviceLen (2 * findLeafRec tbl g - cfg.zPad) - baseV ∧
      ∀ addr, addr ≠ out0 + outSlot → y.mem addr = x.mem addr := by
  have hLeaf := hTblLen ▸ findLeafRec_le tbl g
  apply WP.exists_execWithin
  unfold leafLenTail
  wram_call (leafToAdvice_exec tblSlot 0 hSlot (by decide))
    [hCfg, hOut, hFirst, hCount, hE, hG, hCfgMem, hTblPtr, hTwoPow, hTblLen, hTblMem, hFitTab]
    with y ⟨hm, hCfg1, hOut1, hF1, hC1, _, hB1⟩
  wram_exec [hm, hOut1, hBase]
  wram_call satSub_exec [hB1]
  wram_exec [hOut1]
  wram_simp [hCfg1, hOut1, hF1, hC1, hB1, Nat.sub_zero]
  intro addr h
  wram_simp [hm]

private theorem stepGLo_exec (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hFirst : x.regs rFirst = first) (hCount : x.regs rCount = count)
    (hCfgMem : CfgMem x.mem cfg0 cfg) (hNPos : 0 < cfg.nVal)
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
  unfold vertBound at hFitVert ⊢; dsimp only at hFitVert ⊢
  wram_exec [stepGLo, hCfg, hLit]
  wram_call satSub_exec [hFirst]
  wram_exec [hCfg, hFirst, hN, hHead]
  wram_call satSub_exec
  wram_exec
  wram_call minInPlace_exec
  wram_exec [hCfg, hInputs]
  wram_call satSub_exec
  wram_simp [hCfg, hOut, hFirst, hCount]

private theorem stepQueryRange_exec (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hFirst : x.regs rFirst = first) (hCount : x.regs rCount = count)
    (hCfgMem : CfgMem x.mem cfg0 cfg)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitFC : Fits w (first + count)) (hFitQEnd : Fits w (cfg.qBase + cfg.qSpan)) :
    let qStart := max first cfg.qBase
    let qEnd := min (first + count) (cfg.qBase + cfg.qSpan)
    ∃ y, ExecWithin w stepQueryRange x y 30 ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.mem (out0 + 6) = qStart - cfg.qBase ∧ y.mem (out0 + 7) = qEnd - qStart ∧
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
  intro addr h h1; wram_simp

end StepExec

private theorem tables_of_frame {mem mem' : ℕ → ℕ} {lo hi out0 cfg0 ptr : ℕ}
    {cfg : WindowCfg} {tbl : List (ℕ × ℕ)}
    (frame : ∀ a, a < lo ∨ hi ≤ a → mem' a = mem a)
    (hCfg : cfg0 + 20 ≤ out0 ∨ out0 + 8 ≤ cfg0)
    (hTbl : ptr + 2 * tbl.length ≤ out0 ∨ out0 + 8 ≤ ptr)
    (readCfg : CfgMem mem cfg0 cfg) (readTbl : PairTblMem mem ptr tbl)
    (start : out0 ≤ lo) (stop : hi ≤ out0 + 8) :
    CfgMem mem' cfg0 cfg ∧ PairTblMem mem' ptr tbl :=
  ⟨fun i => (frame _ (by omega)).trans (readCfg i),
    fun i => ⟨(frame _ (by omega)).trans (readTbl i).1, (frame _ (by omega)).trans (readTbl i).2⟩⟩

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
    let (first, count, baseL, lenL, baseG, lenG, qOff, qLen) :=
      computeRangesSpec cfg argTbl gateTbl ℓ
    ∃ y, ExecWithin w code x y (ticks cfg.dSub1) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.mem out0 = first ∧ y.mem (out0 + 1) = count ∧
      y.mem (out0 + 2) = baseL ∧ y.mem (out0 + 3) = lenL ∧
      y.mem (out0 + 4) = baseG ∧ y.mem (out0 + 5) = lenG ∧
      y.mem (out0 + 6) = qOff ∧ y.mem (out0 + 7) = qLen ∧
      ∀ addr, addr < out0 ∨ out0 + 8 ≤ addr → y.mem addr = x.mem addr := by
  dsimp only [computeRangesSpec]
  set first := min cfg.mLit (ℓ * cfg.twoLow - cfg.pad)
  set count := min cfg.mLit (ℓ * cfg.twoLow + cfg.twoLow - cfg.pad) - first
  set baseL := min cfg.adviceLen
    (2 * (findLeafRec argTbl (first / 8 - cfg.kOff + 1) - 2) - cfg.zPad)
  set lenL := min cfg.adviceLen
    (2 * findLeafRec argTbl (first / 8 + ((first + count + 7) / 8 - first / 8) - cfg.kOff) -
      cfg.zPad) - baseL
  have hCountLe : count ≤ cfg.twoLow := by dsimp [first, count]; omega
  have hFirstLe : first ≤ cfg.mLit := Nat.min_le_left ..
  have hF24 := hFit.fit24
  have hFCfg := hFit.fitCfg
  have hFOut := hFit.fitOut
  have hFPow := hFit.fitPow
  have hFitVert : Fits w (vertBound cfg.litBase cfg.nVal cfg.headLen first + cfg.twoLow + 1) :=
    hFit.fitVert
  have hFFC : Fits w (first + count + 7) := hFit.fitFirstCount.of_le (by omega)
  have hFK := hFit.fitKOff
  have hFG := hFit.fitGOff
  obtain ⟨z1, hR1, hCfg1, hOut1, hF1, hC1, hm0, hm1, hFr1⟩ :=
    stepFirstCount_exec x hCfg hOut hEll hCfgMem hF24 hFCfg hFOut hFit.fitBase
  have hFr1' (a) (ha : a < out0 ∨ out0 + 8 ≤ a) : z1.mem a = x.mem a := hFr1 a (by omega) (by omega)
  obtain ⟨hCfg1M, hArg1M⟩ :=
    tables_of_frame hFr1' hDisjCfg hDisjArg hCfgMem hArgMem le_rfl le_rfl
  have hR2 : ∃ z2, ExecWithin w stepBaseL z1 z2 (17 * cfg.dSub1 + 51) ∧
      z2.regs cfgBase = cfg0 ∧ z2.regs outFrame = out0 ∧
      z2.regs rFirst = first ∧ z2.regs rCount = count ∧
      z2.mem (out0 + 2) = baseL ∧ ∀ a, a ≠ out0 + 2 → z2.mem a = z1.mem a := by
    have hOff : z1.mem (cfg0 + 11) = cfg.kOff := hCfg1M 11
    wram_exec [stepBaseL, hCfg1, hF1, hOff]
    wram_call satSub_exec
    wram_call (leafBaseTail_exec 16 2 2 (by decide) (by decide) (by decide))
      [hCfg1, hOut1, hF1, hC1, hCfg1M, hCfg1M 16, hTwoPow, hArgLen, hArg1M, hFit.fitArgTab,
        hFit.fitArgSums] with z2 ⟨hCfg2, hOut2, hF2, hC2, _, hm2, hFr2⟩
    exact ⟨by omega, hCfg2, hOut2, hF2, hC2, hm2, hFr2⟩
  obtain ⟨z2, hR2, hCfg2, hOut2, hF2, hC2, hm2, hFr2⟩ := hR2
  have hFr2' (a) (ha : a < out0 ∨ out0 + 8 ≤ a) : z2.mem a = x.mem a :=
    (hFr2 a (by omega)).trans (hFr1' a ha)
  obtain ⟨hCfg2M, hArg2M⟩ :=
    tables_of_frame hFr2' hDisjCfg hDisjArg hCfgMem hArgMem le_rfl le_rfl
  have hR3 : ∃ z3, ExecWithin w stepLenL z2 z3 (17 * cfg.dSub1 + 62) ∧
      z3.regs cfgBase = cfg0 ∧ z3.regs outFrame = out0 ∧
      z3.regs rFirst = first ∧ z3.regs rCount = count ∧
      z3.mem (out0 + 3) = lenL ∧ ∀ a, a ≠ out0 + 3 → z3.mem a = z2.mem a := by
    have hOff : z2.mem (cfg0 + 11) = cfg.kOff := hCfg2M 11
    wram_exec [stepLenL, hF2, hC2]
    wram_call satSub_exec
    wram_exec [hCfg2, hOff]
    wram_call satSub_exec
    wram_call (leafLenTail_exec 16 2 3 (by decide) (by decide) (by decide))
      [hCfg2, hOut2, hF2, hC2, hm2, hCfg2M, hCfg2M 16, hTwoPow, hArgLen, hArg2M,
        hFit.fitArgTab, hFit.fitArgSums] with z3 ⟨hCfg3, hOut3, hF3, hC3, hm3, hFr3⟩
    exact ⟨by omega, hCfg3, hOut3, hF3, hC3, hm3, hFr3⟩
  obtain ⟨z3, hR3, hCfg3, hOut3, hF3, hC3, hm3, hFr3⟩ := hR3
  have hFr3' (a) (ha : a < out0 ∨ out0 + 8 ≤ a) : z3.mem a = x.mem a :=
    (hFr3 a (by omega)).trans (hFr2' a ha)
  obtain ⟨hCfg3M, hGate3M⟩ :=
    tables_of_frame hFr3' hDisjCfg hDisjGate hCfgMem hGateMem le_rfl le_rfl
  obtain ⟨z4, hR4, hm4, hCfg4, hOut4, hF4, hC4, hE4⟩ :=
    stepGLo_exec z3 hCfg3 hOut3 hF3 hC3 hCfg3M hNPos hF24 hFCfg
      (hFit.fitFirst.of_le (Nat.le_succ _)) hFitN (hFitVert.of_le (by omega))
  have hCfg4M : CfgMem z4.mem cfg0 cfg := hm4.symm ▸ hCfg3M
  have hGate4M : PairTblMem z4.mem cfg.gateTblPtr gateTbl := hm4.symm ▸ hGate3M
  set baseG := min cfg.adviceLen (2 * (findLeafRec gateTbl
    (vertBound cfg.litBase cfg.nVal cfg.headLen first - cfg.inputs - cfg.gOff + 1) - 1) - cfg.zPad)
  have hR5 : ∃ z5, ExecWithin w stepBaseG z4 z5 (17 * cfg.dSub1 + 49) ∧
      z5.regs cfgBase = cfg0 ∧ z5.regs outFrame = out0 ∧
      z5.regs rFirst = first ∧ z5.regs rCount = count ∧
      z5.regs e = vertBound cfg.litBase cfg.nVal cfg.headLen first - cfg.inputs ∧
      z5.mem (out0 + 4) = baseG ∧
      ∀ a, a ≠ out0 + 4 → z5.mem a = z4.mem a := by
    have hOff : z4.mem (cfg0 + 10) = cfg.gOff := hCfg4M 10
    wram_exec [stepBaseG, hCfg4, hOff]
    wram_call satSub_exec [hE4]
    wram_call (leafBaseTail_exec (tbl := gateTbl) 15 1 4 (by decide) (by decide) (by decide))
      [hCfg4, hOut4, hF4, hC4, hE4, hCfg4M, hCfg4M 15, hTwoPow, hGateLen, hGate4M,
        hFit.fitGateTab, hFit.fitGateSums] with z5 ⟨hCfg5, hOut5, hF5, hC5, hE5, hm4', hFr5⟩
    exact ⟨by omega, hCfg5, hOut5, hF5, hC5, hE5, hm4', hFr5⟩
  obtain ⟨z5, hR5, hCfg5, hOut5, hF5, hC5, hE5, hm4', hFr5⟩ := hR5
  have hFr5' (a) (ha : a < out0 ∨ out0 + 8 ≤ a) : z5.mem a = x.mem a :=
    (hFr5 a (by omega)).trans ((congrFun hm4 a).trans (hFr3' a ha))
  obtain ⟨hCfg5M, hGate5M⟩ :=
    tables_of_frame hFr5' hDisjCfg hDisjGate hCfgMem hGateMem le_rfl le_rfl
  have hR6 : ∃ z6, ExecWithin w stepLenG z5 z6 (17 * cfg.dSub1 + 57) ∧
      z6.regs cfgBase = cfg0 ∧ z6.regs outFrame = out0 ∧
      z6.regs rFirst = first ∧ z6.regs rCount = count ∧
      z6.mem (out0 + 5) = min cfg.adviceLen (2 * findLeafRec gateTbl
        (vertBound cfg.litBase cfg.nVal cfg.headLen first - cfg.inputs + (count + 1) - cfg.gOff) -
        cfg.zPad) - baseG ∧
      ∀ a, a ≠ out0 + 5 → z6.mem a = z5.mem a := by
    have hOff : z5.mem (cfg0 + 10) = cfg.gOff := hCfg5M 10
    have hFitGHi : Fits w (vertBound cfg.litBase cfg.nVal cfg.headLen first - cfg.inputs +
        (count + 1)) := hFitVert.of_le (by omega)
    wram_exec [stepLenG, hCfg5, hC5, hE5, hOff]
    wram_call satSub_exec
    wram_call (leafLenTail_exec 15 4 5 (by decide) (by decide) (by decide))
      [hCfg5, hOut5, hF5, hC5, hE5, hm4', hCfg5M, hCfg5M 15, hTwoPow, hGateLen, hGate5M,
        hFit.fitGateTab, hFit.fitGateSums] with z6 ⟨hCfg6, hOut6, hF6, hC6, hm5, hFr6⟩
    exact ⟨by omega, hCfg6, hOut6, hF6, hC6, hm5, hFr6⟩
  obtain ⟨z6, hR6, hCfg6, hOut6, hF6, hC6, hm5, hFr6⟩ := hR6
  have hFr6' (a) (ha : a < out0 ∨ out0 + 8 ≤ a) : z6.mem a = x.mem a :=
    (hFr6 a (by omega)).trans (hFr5' a ha)
  obtain ⟨hCfg6M, _⟩ :=
    tables_of_frame hFr6' hDisjCfg hDisjGate hCfgMem hGateMem le_rfl le_rfl
  obtain ⟨y, hR7, hCfgY, hOutY, hm6, hm7, hFr7⟩ :=
    stepQueryRange_exec z6 hCfg6 hOut6 hF6 hC6 hCfg6M hF24 hFCfg hFOut
      (hFit.fitFirstCount.of_le (by omega)) hFit.fitQEnd
  have hFr47 (a : ℕ) (ha : a < out0 + 4) : y.mem a = z3.mem a :=
    (hFr7 a (by omega) (by omega)).trans ((hFr6 a (by omega)).trans
      ((hFr5 a (by omega)).trans (congrFun hm4 a)))
  refine ⟨y, (((hR1.seq (hR2.seq hR3)).seq (hR4.seq (hR5.seq (hR6.seq hR7))))).mono
      (by unfold ticks; omega), hCfgY, hOutY,
    (hFr47 _ (by omega)).trans ((hFr3 _ (by omega)).trans ((hFr2 _ (by omega)).trans hm0)),
    (hFr47 _ (by omega)).trans ((hFr3 _ (by omega)).trans ((hFr2 _ (by omega)).trans hm1)),
    (hFr47 _ (by omega)).trans ((hFr3 _ (by omega)).trans hm2),
    (hFr47 _ (by omega)).trans hm3,
    (hFr7 _ (by omega) (by omega)).trans ((hFr6 _ (by omega)).trans hm4'),
    (hFr7 _ (by omega) (by omega)).trans hm5, hm6, hm7,
    fun a ha => (hFr7 a (by omega) (by omega)).trans (hFr6' a ha)⟩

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

private def natStep (slot : ℕ) : Code .exact 19 :=
  .seq (ram_exact[tmp ← #slot; tmp ← outFrame + tmp; sub0 ← *tmp]) natSub

private def progStep (sBase sLen : ℕ) : Code .exact 19 :=
  .seq (ram_exact[tmp ← #sBase; tmp ← outFrame + tmp; sub0 ← *tmp;
    tmp ← #sLen; tmp ← outFrame + tmp; sub2 ← *tmp]) delProgSub

private def memStep (sBase sLen : ℕ) : Code .exact 19 :=
  .seq (ram_exact[tmp ← #sBase; tmp ← outFrame + tmp; sub0 ← *tmp; sub0 ← inputBase + sub0;
    tmp ← #sLen; tmp ← outFrame + tmp; sub2 ← *tmp]) delMemSub

private def step9Query : Code .exact 19 :=
  .seq (ram_exact[tmp ← #19; tmp ← cfgBase + tmp; tmp ← *tmp;
    tmp2 ← #6; tmp2 ← outFrame + tmp2; tmp2 ← *tmp2; sub0 ← tmp + tmp2;
    tmp ← #7; tmp ← outFrame + tmp; sub2 ← *tmp]) listSub

private def stepFinish : Code .exact 19 :=
  ram_exact[dst ← subDst]

private def part1 : Code .exact 19 :=
  .seq step0Prefix <| .seq (natStep 0) <| .seq (natStep 1) <| .seq (natStep 2) (progStep 2 3)

private def part2 : Code .exact 19 :=
  .seq (memStep 2 3) <| .seq (natStep 4) <| .seq (progStep 4 5) <|
  .seq (memStep 4 5) <| .seq step9Query stepFinish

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

/-- Invariant threaded across the `EmitFreeWindow` steps. -/
private abbrev EmitState (cfg0 out0 inp0 dst0 : ℕ) (xmem : ℕ → ℕ) (acc : List Bool)
    (z : Data 19) : Prop :=
  z.regs cfgBase = cfg0 ∧ z.regs outFrame = out0 ∧ z.regs inputBase = inp0 ∧
  z.regs subDst = dst0 + acc.length ∧ MemBits z.mem dst0 acc ∧
  ∀ a, a < dst0 ∨ dst0 + acc.length ≤ a → z.mem a = xmem a

private theorem EmitState.advance {cfg0 out0 inp0 dst0 : ℕ} {xmem : ℕ → ℕ}
    {acc s : List Bool} {z y : Data 19} (h : EmitState cfg0 out0 inp0 dst0 xmem acc z)
    (hC : y.regs cfgBase = cfg0) (hO : y.regs outFrame = out0) (hI : y.regs inputBase = inp0)
    (hD : y.regs subDst = dst0 + acc.length + s.length)
    (hB : MemBits y.mem (dst0 + acc.length) s)
    (hF : ∀ a, a < dst0 + acc.length ∨ dst0 + acc.length + s.length ≤ a → y.mem a = z.mem a) :
    EmitState cfg0 out0 inp0 dst0 xmem (acc ++ s) y := by
  obtain ⟨hB', hF'⟩ := append_write h.2.2.2.2.1 h.2.2.2.2.2 ⟨hB, hF⟩
  exact ⟨hC, hO, hI, by rw [List.length_append, ← Nat.add_assoc]; exact hD, hB', hF'⟩

/-- Generic helper for emitting a `WriteDelimitNat` step reading `outFrame[slot]`. -/
private theorem emitNatStep {w cfg0 out0 inp0 dst0 val : ℕ} {xmem : ℕ → ℕ} {acc : List Bool}
    (slot : ℕ) (hSlot : slot < 8) (z : Data 19)
    (hS : EmitState cfg0 out0 inp0 dst0 xmem acc z) (hVal : xmem (out0 + slot) = val)
    (hBelowOut : out0 + 8 ≤ dst0) (hFit20 : Fits w 20) (hFitOut : Fits w (out0 + 8))
    (hFitVal : Fits w val)
    (hFitDst : Fits w (dst0 + acc.length + (Cslib.Encoding.delimit (encNat val)).length)) :
    ∃ y, ExecWithin w (natStep slot) z y (WriteDelimitNat.ticks val + 3) ∧
      EmitState cfg0 out0 inp0 dst0 xmem (acc ++ Cslib.Encoding.delimit (encNat val)) y := by
  rcases hS with ⟨hCfg, hOut, hInp, hCur, hB, hFr⟩
  have hValZ : z.mem (out0 + slot) = val := (hFr (out0 + slot) (.inl (by omega))).trans hVal
  unfold natStep natSub
  wram_exec [hOut, hValZ]
  wram_call (WriteDelimitNat.exec val (dst0 + acc.length)) renamed
    [hCur, hFitVal, by simpa [length_delimit, encNat_apply] using hFitDst]
    with y ⟨⟨hd, bits, frame⟩, regs⟩
  refine ⟨by omega, EmitState.advance ⟨hCfg, hOut, hInp, hCur, hB, hFr⟩ ?_ ?_ ?_ ?_ bits frame⟩
  all_goals wram_simp *

/-- Generic helper for emitting `WriteDelimitListNatProg` reading `(base, len)` at
`outFrame[sBase], outFrame[sLen]`. -/
private theorem emitProgStep {w cfg0 out0 inp0 dst0 base len : ℕ} {xmem : ℕ → ℕ} {acc : List Bool}
    (sBase sLen : ℕ) (hSB : sBase < 8) (hSL : sLen < 8) (z : Data 19)
    (hS : EmitState cfg0 out0 inp0 dst0 xmem acc z)
    (hBase : xmem (out0 + sBase) = base) (hLen : xmem (out0 + sLen) = len)
    (hBelowOut : out0 + 8 ≤ dst0) (hFit20 : Fits w 20) (hFitOut : Fits w (out0 + 8))
    (hFitVal : Fits w (base + len))
    (hFitDst : Fits w (dst0 + acc.length +
      (Cslib.Encoding.delimit (encList encNat (List.range' base len))).length)) :
    ∃ y, ExecWithin w (progStep sBase sLen) z y (WriteDelimitListNatProg.ticks base len + 6) ∧
      EmitState cfg0 out0 inp0 dst0 xmem
        (acc ++ Cslib.Encoding.delimit (encList encNat (List.range' base len))) y := by
  rcases hS with ⟨hCfg, hOut, hInp, hCur, hB, hFr⟩
  have hBaseZ : z.mem (out0 + sBase) = base := (hFr (out0 + sBase) (.inl (by omega))).trans hBase
  have hLenZ : z.mem (out0 + sLen) = len := (hFr (out0 + sLen) (.inl (by omega))).trans hLen
  unfold progStep delProgSub
  wram_exec [hOut, hBaseZ, hLenZ]
  wram_call (WriteDelimitListNatProg.exec base len (dst0 + acc.length)) renamed
    [hCur] with y ⟨⟨hd, bits, frame⟩, regs⟩
  refine ⟨by omega, EmitState.advance ⟨hCfg, hOut, hInp, hCur, hB, hFr⟩ ?_ ?_ ?_ ?_ bits frame⟩
  all_goals wram_simp *

/-- Generic helper for emitting `WriteDelimitListNatMem` reading `(base, len)` at
`outFrame[sBase], outFrame[sLen]` and values at `inputBase + base`. -/
private theorem emitMemStep {w cfg0 out0 inp0 dst0 base : ℕ} {xmem : ℕ → ℕ} {acc : List Bool}
    {xs : List ℕ} (sBase sLen : ℕ) (hSB : sBase < 8) (hSL : sLen < 8) (z : Data 19)
    (hS : EmitState cfg0 out0 inp0 dst0 xmem acc z)
    (hBase : xmem (out0 + sBase) = base) (hLen : xmem (out0 + sLen) = xs.length)
    (hVals : ∀ i : Fin xs.length, xmem (inp0 + base + i.val) = xs[i.val])
    (hBelowOut : out0 + 8 ≤ dst0) (hBelow : inp0 + base + xs.length ≤ dst0)
    (hFit20 : Fits w 20) (hFitOut : Fits w (out0 + 8)) (hFitVals : ∀ v ∈ xs, Fits w v)
    (hFitArr : Fits w (inp0 + base + xs.length))
    (hFitDst : Fits w (dst0 + acc.length + (Cslib.Encoding.delimit (encList encNat xs)).length)) :
    ∃ y, ExecWithin w (memStep sBase sLen) z y (WriteDelimitListNatMem.ticks xs + 7) ∧
      EmitState cfg0 out0 inp0 dst0 xmem (acc ++ Cslib.Encoding.delimit (encList encNat xs)) y := by
  rcases hS with ⟨hCfg, hOut, hInp, hCur, hB, hFr⟩
  have hBaseZ : z.mem (out0 + sBase) = base := (hFr (out0 + sBase) (.inl (by omega))).trans hBase
  have hLenZ : z.mem (out0 + sLen) = xs.length := (hFr (out0 + sLen) (.inl (by omega))).trans hLen
  have hValsZ (i : Fin xs.length) : z.mem (inp0 + base + i.val) = xs[i.val] :=
    (hFr _ (.inl ((Nat.add_lt_add_left i.isLt (inp0 + base)).trans_le hBelow))).trans (hVals i)
  unfold memStep delMemSub
  wram_exec [hOut, hInp, hBaseZ, hLenZ]
  wram_call (WriteDelimitListNatMem.exec (inp0 + base) (dst0 + acc.length) xs
      (hDisj := Or.inl (hBelow.trans (Nat.le_add_right _ _)))) renamed
    [hCur, hValsZ] with y ⟨⟨hd, bits, frame⟩, regs⟩
  refine ⟨by omega, EmitState.advance ⟨hCfg, hOut, hInp, hCur, hB, hFr⟩ ?_ ?_ ?_ ?_ bits frame⟩
  all_goals wram_simp *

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
  have hBinEq : eFreeWindowParamsBin win =
      prefBits ++ Cslib.Encoding.delimit (encNat win.first) ++
      Cslib.Encoding.delimit (encNat win.count) ++ Cslib.Encoding.delimit (encNat win.baseL) ++
      Cslib.Encoding.delimit (encList encNat win.addrsL) ++
      Cslib.Encoding.delimit (encList encNat win.valsL) ++
      Cslib.Encoding.delimit (encNat win.baseG) ++
      Cslib.Encoding.delimit (encList encNat win.addrsG) ++
      Cslib.Encoding.delimit (encList encNat win.valsG) ++ encList encNat win.querySlice := by
    rw [hPrefEq, eFreeWindowParamsBin_eq win]
  have hFit (p q : List Bool) (h : p.length + q.length ≤ (eFreeWindowParamsBin win).length) :
      Fits w (dst0 + p.length + q.length) := hFitDst.of_le (by omega)
  have hLenTot := congrArg List.length hBinEq
  simp only [List.length_append] at hLenTot
  have hS0 : ∃ z0, ExecWithin w step0Prefix x z0 (CopyBits.ticks prefBits.length + 5) ∧
      EmitState cfg0 out0 inp0 dst0 x.mem prefBits z0 := by
    have hFit0 : Fits w (dst0 + prefBits.length) := hFitDst.of_le (by omega)
    unfold step0Prefix copySub
    wram_exec [hCfg, hDst, hCfg0, hCfg1]
    wram_call (copyBits_exec_bits cfg.winConstPtr dst0 prefBits (hDisj := Or.inl hBelowPref))
      renamed [hPrefMem, hFitPref, hFit0] with z0 ⟨⟨hd, bits, frame⟩, regs⟩
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, bits, frame⟩
    all_goals wram_simp *
  obtain ⟨z0, hR0, hE0⟩ := hS0
  obtain ⟨z1, hR1, hE1⟩ := emitNatStep 0 (by decide) z0 hE0 hOut0 hBelowOut hFit20 hFitOut
    hFitFirst (hFit _ _ (by omega))
  obtain ⟨z2, hR2, hE2⟩ := emitNatStep 1 (by decide) z1 hE1 hOut1 hBelowOut hFit20 hFitOut
    hFitCount (hFit _ _ (by simp only [List.length_append]; omega))
  obtain ⟨z3, hR3, hE3⟩ := emitNatStep 2 (by decide) z2 hE2 hOut2 hBelowOut hFit20 hFitOut
    (hFitBaseL.of_le (by omega)) (hFit _ _ (by simp only [List.length_append]; omega))
  obtain ⟨z4, hR4, hE4⟩ := emitProgStep 2 3 (by decide) (by decide) z3 hE3 hOut2 hOut3 hBelowOut
    hFit20 hFitOut hFitBaseL
    (by rw [← hAddrsL]; exact hFit _ _ (by simp only [List.length_append]; omega))
  rw [← hAddrsL] at hE4
  obtain ⟨z5, hR5, hE5⟩ := emitMemStep (xs := win.valsL) 2 3 (by decide) (by decide) z4 hE4 hOut2
    (hOut3.trans hLenVL.symm) hValsL hBelowOut hBelowVL hFit20 hFitOut hFitValsL hFitArrL
    (hFit _ _ (by simp only [List.length_append]; omega))
  obtain ⟨z6, hR6, hE6⟩ := emitNatStep 4 (by decide) z5 hE5 hOut4 hBelowOut hFit20 hFitOut
    (hFitBaseG.of_le (by omega)) (hFit _ _ (by simp only [List.length_append]; omega))
  obtain ⟨z7, hR7, hE7⟩ := emitProgStep 4 5 (by decide) (by decide) z6 hE6 hOut4 hOut5 hBelowOut
    hFit20 hFitOut hFitBaseG
    (by rw [← hAddrsG]; exact hFit _ _ (by simp only [List.length_append]; omega))
  rw [← hAddrsG] at hE7
  obtain ⟨z8, hR8, hE8⟩ := emitMemStep (xs := win.valsG) 4 5 (by decide) (by decide) z7 hE7 hOut4
    (hOut5.trans hLenVG.symm) hValsG hBelowOut hBelowVG hFit20 hFitOut hFitValsG hFitArrG
    (hFit _ _ (by simp only [List.length_append]; omega))
  obtain ⟨hC8, hO8, hI8, hD8, hB8, hFr8⟩ := hE8
  have hS9 : ∃ z9, ExecWithin w step9Query z8 z9 (WriteEncListNatMem.ticks win.querySlice + 10) ∧
      EmitState cfg0 out0 inp0 dst0 x.mem (eFreeWindowParamsBin win) z9 := by
    have hQ8 (i : Fin win.querySlice.length) :=
      (hFr8 (cfg.mBase + qOff + i.val)
        (.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) hBelowQ))).trans (hQuery i)
    have hFit9 : Fits w (z8.regs subDst + (encList encNat win.querySlice).length) := by
      rw [hD8]
      exact hFitDst.of_le (by
        simp only [hLenTot, List.length_append, Nat.add_assoc]
        exact le_rfl)
    have hCfg19' : z8.mem (cfg0 + 19) = cfg.mBase :=
      (hFr8 (cfg0 + 19) (.inl (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (by decide : 19 < 20) cfg0) hBelowCfg))).trans hCfg19
    have hOut6' : z8.mem (out0 + 6) = qOff :=
      (hFr8 (out0 + 6) (.inl (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (by decide : 6 < 8) out0) hBelowOut))).trans hOut6
    have hOut7' : z8.mem (out0 + 7) = win.querySlice.length :=
      (hFr8 (out0 + 7) (.inl (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (by decide : 7 < 8) out0) hBelowOut))).trans hOut7
    unfold step9Query listSub
    wram_exec [hC8, hO8, hCfg19', hOut6', hOut7']
    wram_call (WriteEncListNatMem.exec (cfg.mBase + qOff) (z8.regs subDst) win.querySlice
        (hDisj := Or.inl (by rw [hD8]; exact hBelowQ.trans (Nat.le_add_right _ _)))) renamed
      [hQ8, hFit9] with z9 ⟨⟨hd, bits, frame⟩, regs⟩
    refine ⟨by omega, ?_⟩
    rw [hBinEq]
    refine EmitState.advance ⟨hC8, hO8, hI8, hD8, hB8, hFr8⟩ ?_ ?_ ?_ ?_
      (hD8 ▸ bits) (hD8 ▸ frame)
    all_goals wram_simp * [hD8]
  obtain ⟨z9, hR9, _, _, _, hD9, hB9, hFr9⟩ := hS9
  refine ⟨z9.set dst (z9.regs subDst),
    ((hR0.seq (hR1.seq (hR2.seq (hR3.seq hR4)))).seq
      (hR5.seq (hR6.seq (hR7.seq (hR8.seq (hR9.seq ExecWithin.copy)))))).mono
      (by unfold ticks; omega),
    by rw [Data.set_regs_self, hD9], hB9, hFr9⟩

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
      let (first, count, baseL, lenL, baseG, lenG, _, qLen) :=
        computeRangesSpec cfg argTbl gateTbl ℓ
      win.first = first ∧ win.count = count ∧
      win.baseL = baseL ∧ win.addrsL.length = lenL ∧
      win.baseG = baseG ∧ win.addrsG.length = lenG ∧ win.querySlice.length = qLen)
    (hAddrsL : win.addrsL = List.range' win.baseL win.addrsL.length)
    (hAddrsG : win.addrsG = List.range' win.baseG win.addrsG.length)
    (hLenVL : win.valsL.length = win.addrsL.length)
    (hLenVG : win.valsG.length = win.addrsG.length)
    (hValsL : ∀ i : Fin win.valsL.length, x.mem (inp0 + win.baseL + i.val) = win.valsL[i.val])
    (hValsG : ∀ i : Fin win.valsG.length, x.mem (inp0 + win.baseG + i.val) = win.valsG[i.val])
    (hQuery : ∀ i : Fin win.querySlice.length,
      x.mem (cfg.mBase + cfg.queryOffset argTbl gateTbl ℓ + i.val) = win.querySlice[i.val])
    (hDisjCfgOut : cfg0 + 20 ≤ out0 ∨ out0 + 8 ≤ cfg0)
    (hDisjArgOut : cfg.argTblPtr + 2 * argTbl.length ≤ out0 ∨ out0 + 8 ≤ cfg.argTblPtr)
    (hDisjGateOut : cfg.gateTblPtr + 2 * gateTbl.length ≤ out0 ∨ out0 + 8 ≤ cfg.gateTblPtr)
    (hDisjPrefOut : cfg.winConstPtr + prefBits.length ≤ out0 ∨ out0 + 8 ≤ cfg.winConstPtr)
    (hDisjVLOut : inp0 + win.baseL + win.valsL.length ≤ out0 ∨ out0 + 8 ≤ inp0 + win.baseL)
    (hDisjVGOut : inp0 + win.baseG + win.valsG.length ≤ out0 ∨ out0 + 8 ≤ inp0 + win.baseG)
    (hDisjQOut :
      cfg.mBase + cfg.queryOffset argTbl gateTbl ℓ + win.querySlice.length ≤ out0 ∨
      out0 + 8 ≤ cfg.mBase + cfg.queryOffset argTbl gateTbl ℓ)
    (hBelowCfg : cfg0 + 20 ≤ dst0) (hBelowOut : out0 + 8 ≤ dst0)
    (hBelowPref : cfg.winConstPtr + prefBits.length ≤ dst0)
    (hBelowVL : inp0 + win.baseL + win.valsL.length ≤ dst0)
    (hBelowVG : inp0 + win.baseG + win.valsG.length ≤ dst0)
    (hBelowQ : cfg.mBase + cfg.queryOffset argTbl gateTbl ℓ + win.querySlice.length ≤ dst0)
    (hFitComp : ComputeWindowRanges.FitsSpec w cfg0 out0 ℓ cfg argTbl gateTbl)
    (hFitN : Fits w cfg.nVal)
    (hFitPref : Fits w (cfg.winConstPtr + prefBits.length))
    (hFitBaseL : Fits w (win.baseL + win.addrsL.length))
    (hFitBaseG : Fits w (win.baseG + win.addrsG.length))
    (hFitValsL : ∀ v ∈ win.valsL, Fits w v) (hFitValsG : ∀ v ∈ win.valsG, Fits w v)
    (hFitQuery : ∀ v ∈ win.querySlice, Fits w v)
    (hFitArrL : Fits w (inp0 + win.baseL + win.valsL.length))
    (hFitArrG : Fits w (inp0 + win.baseG + win.valsG.length))
    (hFitArrQ : Fits w (cfg.mBase + cfg.queryOffset argTbl gateTbl ℓ + win.querySlice.length))
    (hFitDst : Fits w (dst0 + (eFreeWindowParamsBin win).length)) :
    ∃ y, ExecWithin w code x y (ticks cfg.dSub1 prefBits.length win) ∧
      y.regs dstSave = dst0 + (eFreeWindowParamsBin win).length ∧
      MemBits y.mem dst0 (eFreeWindowParamsBin win) ∧
      (∀ a, (a < out0 ∨ out0 + 8 ≤ a) →
        (a < dst0 ∨ dst0 + (eFreeWindowParamsBin win).length ≤ a) → y.mem a = x.mem a) := by
  dsimp only at hWinSpec
  obtain ⟨hW0, hW1, hW2, hW3, hW4, hW5, hW7⟩ := hWinSpec
  set qOff := cfg.queryOffset argTbl gateTbl ℓ
  apply WP.exists_execWithin
  unfold code embComp embEmit
  wram_call (ComputeWindowRanges.exec (w := w) (cfg := cfg) (argTbl := argTbl) (gateTbl := gateTbl))
    renamed (Fin.castLE_injective _)
    [hCfg, hOut, hEll, hCfgMem, hTwoPow, hNPos, hArgLen, hGateLen, hArgMem, hGateMem,
      hDisjCfgOut, hDisjArgOut, hDisjGateOut, hFitComp, hFitN]
    with z1 ⟨⟨hCfg1, hOut1, hmO0, hmO1, hmO2, hmO3, hmO4, hmO5, hmO6, hmO7, hFr1⟩, regs1⟩
  have read {ptr len : ℕ} (disj : ptr + len ≤ out0 ∨ out0 + 8 ≤ ptr) (i : Fin len) :
      z1.mem (ptr + i.val) = x.mem (ptr + i.val) := hFr1 _ (by omega)
  have hCfgZ1 (i : Fin 20) := (read hDisjCfgOut i).trans (hCfgMem i)
  have hFitFirst := hFitComp.fitFirst.of_le (hW0.le.trans (Nat.le_succ _))
  have hFitCount : Fits w win.count := hFitComp.fitFirstCount.of_le (by
    rw [hW1]; dsimp only [computeRangesSpec]
    exact ((Nat.sub_le ..).trans (Nat.min_le_left ..)).trans
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))
  wram_exec [regs1, hCfg1, hOut1, hDst, hInp]
  wram_call (EmitFreeWindow.exec (w := w) (cfg := cfg) (prefBits := prefBits) (win := win)
      (qOff := qOff) (cfg0 := cfg0) (out0 := out0) (inp0 := inp0) (dst0 := dst0))
    renamed (Fin.castLE_injective _)
    [hCfgZ1 0, (hCfgZ1 1).trans hPrefLen, hCfgZ1 19,
      fun i => (read hDisjPrefOut i).trans (hPrefMem i),
      hmO0.trans hW0.symm, hmO1.trans hW1.symm, hmO2.trans hW2.symm, hmO3.trans hW3.symm,
      hmO4.trans hW4.symm, hmO5.trans hW5.symm, hmO6, hmO7.trans hW7.symm,
      fun i => (read hDisjVLOut i).trans (hValsL i),
      fun i => (read hDisjVGOut i).trans (hValsG i),
      fun i => (read hDisjQOut i).trans (hQuery i),
      hFitComp.fit24.of_le (by decide : 20 ≤ 24), hFitComp.fitCfg, hFitComp.fitOut]
    with z3 ⟨⟨hDy3, hBits3, hFr3⟩, regs3⟩
  wram_exec [regs3, hDy3]
  wram_simp [ticks]
  exact ⟨by omega, hDy3, hBits3, fun a haOut haDst => (hFr3 a haDst).trans (hFr1 a haOut)⟩

end WriteFreeWindow

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
