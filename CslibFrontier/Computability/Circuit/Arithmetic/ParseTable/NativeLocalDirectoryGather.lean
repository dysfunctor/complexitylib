/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.ExactNotation
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalWindowGather
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFreeDiagramWindow
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalWindowGather
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalEncPrimitives
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalDirectoryCheck
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalGatherBridges
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalCoefficient
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Native WordRAM Local Directory Gather (`D4b`)

This module implements the two fixed-before-`n` exact-basis WordRAM programs that materialize
every `(b, s)` local job's six `SegmentIssuer` record segments directly from the compact
public-admission outputs (`lamIdx`, `cA`, `cB`, `widthArr`, `startArr`) and static tables:

1. `WriteLocalJobLane` (`Code .exact 34`): emits `eLocalJobLane lane` for a single base-lane pair
   `(b, s)` into `dst` by writing `delimit lane.shift` via `WriteShiftDelim` and looping over
   the base's 2-word seed table `(cursor, laneBaseVal)`, emitting `[false]` when `cursor > 0`
   (`none`) and `[true, true] ++ delimit (eFreeWindowParamsBin win)` via `WriteFreeWindow` +
   `CopyDelimitedBits` when `cursor = 0` (`some win`).
2. `LocalDirectoryGather` (`Code .exact 48`): loops over `b ∈ Fin outB` and `s ∈ Fin (2 ^ r)`
   and populates all `12 * J` cells of `recsBase` with valid `SegmentIssuer.Stored` records.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.Encoding Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
open Cslib.WordRAM.Probe.NativeTraceCheck Cslib.Circuits.Arithmetic.ParseTable
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

/-- A previously read table is still available after writes above its upper bound. -/
private theorem readTable_of_agree {mem mem' : ℕ → ℕ} {ptr n bound : ℕ} {xs : List ℕ}
    (read : ∀ i : Fin n, mem (ptr + i.val) = xs[i.val]!) (below : ptr + n ≤ bound)
    (agree : ∀ a < bound, mem' a = mem a) (i : Fin n) :
    mem' (ptr + i.val) = xs[i.val]! :=
  (agree _ ((Nat.add_lt_add_left i.isLt _).trans_le below)).trans (read i)

/-- A previously read 2-word pair table is preserved after writes above `bound`. -/
private theorem readPair_of_agree {mem mem' : ℕ → ℕ} {ptr bound : ℕ} {xs : List (ℕ × ℕ)}
    (read : ∀ i : Fin xs.length,
      mem (ptr + 2 * i.val) = xs[i.val].1 ∧ mem (ptr + 2 * i.val + 1) = xs[i.val].2)
    (below : ptr + 2 * xs.length ≤ bound) (agree : ∀ a < bound, mem' a = mem a)
    (i : Fin xs.length) :
    mem' (ptr + 2 * i.val) = xs[i.val].1 ∧ mem' (ptr + 2 * i.val + 1) = xs[i.val].2 :=
  ⟨(agree _ (by have := i.isLt; omega)).trans (read i).1,
   (agree _ (by have := i.isLt; omega)).trans (read i).2⟩

/-! ### Part 1: `WriteLocalJobLane` (`Code .exact 34`) -/

namespace WriteLocalJobLane

-- Caller registers `0..10` (preserved across callees at `Fin.natAdd 11`).
abbrev winCfgBase : Fin 34 := 0
abbrev outFrame : Fin 34 := 1
abbrev inputBase : Fin 34 := 2
abbrev seedTblPtr : Fin 34 := 3
abbrev seedRem : Fin 34 := 4
abbrev sVal : Fin 34 := 5
abbrev prefZeros : Fin 34 := 6
abbrev rVal : Fin 34 := 7
abbrev winBuf : Fin 34 := 8
abbrev dst : Fin 34 := 9
abbrev zero : Fin 34 := 10

-- Callee / scratch bank `11..33` (`Fin.natAdd 11`).
abbrev s0 : Fin 34 := 11
abbrev s1 : Fin 34 := 12
abbrev s2 : Fin 34 := 13
abbrev s3 : Fin 34 := 14
abbrev wDst : Fin 34 := 32
abbrev wInp : Fin 34 := 33

private def embShift : Fin 10 → Fin 34 := Fin.natAdd 11 ∘ Fin.castLE (by decide : 10 ≤ 23)
private def embWin : Fin 23 → Fin 34 := Fin.natAdd 11
private def embDel : Fin 8 → Fin 34 := Fin.natAdd 11 ∘ Fin.castLE (by decide : 8 ≤ 23)

private def shiftSub : Code .exact 34 := WriteShiftDelim.code.rename embShift
private def winSub : Code .exact 34 := WriteFreeWindow.code.rename embWin
private def delSub : Code .exact 34 := CopyDelimitedBits.code.rename embDel

private def stepShift : Code .exact 34 :=
  .seq (ram_exact[zero ← #0; s0 ← prefZeros; s1 ← rVal; s2 ← sVal; s3 ← dst]) <|
    .seq shiftSub (ram_exact[dst ← s3])

private def stepLoadSeed : Code .exact 34 :=
  ram_exact[s0 ← *seedTblPtr; s1 ← #1; seedTblPtr ← seedTblPtr + s1;
    s2 ← *seedTblPtr; seedTblPtr ← seedTblPtr + s1; seedRem ← seedRem - s1]

private def branchNone : Code .exact 34 :=
  ram_exact[*dst ← zero; dst ← dst + s1]

private def branchSomePrep : Code .exact 34 :=
  .seq (ram_exact[*dst ← s1; dst ← dst + s1; *dst ← s1; dst ← dst + s1]) <|
    .seq (.op (.exactBin .shiftLeft s3 sVal prefZeros)) <|
      ram_exact[s2 ← s2 ^^^ s3; s0 ← winCfgBase; s1 ← outFrame;
        wDst ← winBuf; wInp ← inputBase]

private def branchSomeFinish : Code .exact 34 :=
  .seq (ram_exact[s0 ← winBuf; s1 ← dst; s2 ← wDst - s0]) <|
    .seq delSub (ram_exact[dst ← s1])

private def branchSome : Code .exact 34 :=
  .seq branchSomePrep (.seq winSub branchSomeFinish)

private def loopBody : Code .exact 34 :=
  .seq stepLoadSeed (.branch (.lt zero s0) branchNone branchSome)

/-- Emit `eLocalJobLane lane` at `dst`, advancing `dst` past the emitted bits. -/
def code : Code .exact 34 :=
  .seq stepShift (.loop (.lt zero seedRem) loopBody)

/-- Tick budget for one seed entry of `WriteLocalJobLane.code`. -/
def seedTicks (dSub1 prefLen : ℕ) : Option FreeWindowParams → ℕ
  | none => 12
  | some win =>
      WriteFreeWindow.ticks dSub1 prefLen win +
        CopyDelimitedBits.ticks (eFreeWindowParamsBin win).length + 24

/-- Total tick budget for `WriteLocalJobLane.code`. -/
def ticks (pref r dSub1 prefLen : ℕ) (wps : List (Option FreeWindowParams)) : ℕ :=
  WriteShiftDelim.ticks pref r + (wps.map (seedTicks dSub1 prefLen)).sum + 12

/-- Specification of one seed entry `(cursor, laneBase)` paired with `Option FreeWindowParams`. -/
inductive SeedSpec (w cfg0 out0 inp0 winBuf0 : ℕ) (cfg : WindowCfg)
    (argTbl gateTbl : List (ℕ × ℕ)) (prefBits : List Bool) (sNum pref : ℕ)
    (mem : ℕ → ℕ) (cursor laneBase : ℕ) : Option FreeWindowParams → Prop where
  | mkNone (hCur : 0 < cursor) :
      SeedSpec w cfg0 out0 inp0 winBuf0 cfg argTbl gateTbl prefBits sNum pref mem
        cursor laneBase none
  | mkSome (win : FreeWindowParams) (hCur : cursor = 0)
      (hPrefEq : prefBits = freeWindowConstPrefix win.w win.n win.t win.pc win.origStartRow
        win.adviceLen win.R win.sz win.wc)
      (hWinSpec :
        let ℓ := laneBase ^^^ (sNum <<< pref)
        let (first, count, baseL, lenL, baseG, lenG, _, qLen) :=
          computeRangesSpec cfg argTbl gateTbl ℓ
        win.first = first ∧ win.count = count ∧
        win.baseL = baseL ∧ win.addrsL.length = lenL ∧
        win.baseG = baseG ∧ win.addrsG.length = lenG ∧ win.querySlice.length = qLen)
      (hAddrsL : win.addrsL = List.range' win.baseL win.addrsL.length)
      (hAddrsG : win.addrsG = List.range' win.baseG win.addrsG.length)
      (hLenVL : win.valsL.length = win.addrsL.length)
      (hLenVG : win.valsG.length = win.addrsG.length)
      (hValsL : ∀ i : Fin win.valsL.length, mem (inp0 + win.baseL + i.val) = win.valsL[i.val])
      (hValsG : ∀ i : Fin win.valsG.length, mem (inp0 + win.baseG + i.val) = win.valsG[i.val])
      (hQuery : ∀ i : Fin win.querySlice.length,
        mem (cfg.mBase + cfg.queryOffset argTbl gateTbl (laneBase ^^^ (sNum <<< pref)) + i.val) =
          win.querySlice[i.val])
      (hBelowVL : inp0 + win.baseL + win.valsL.length ≤ out0)
      (hBelowVG : inp0 + win.baseG + win.valsG.length ≤ out0)
      (hBelowQ :
        cfg.mBase + cfg.queryOffset argTbl gateTbl (laneBase ^^^ (sNum <<< pref)) +
          win.querySlice.length ≤ out0)
      (hFitShift : Fits w (sNum <<< pref))
      (hFitEll : Fits w (laneBase ^^^ (sNum <<< pref)))
      (hFitComp : ComputeWindowRanges.FitsSpec w cfg0 out0 (laneBase ^^^ (sNum <<< pref))
        cfg argTbl gateTbl)
      (hFitBaseL : Fits w (win.baseL + win.addrsL.length))
      (hFitBaseG : Fits w (win.baseG + win.addrsG.length))
      (hFitValsL : ∀ v ∈ win.valsL, Fits w v) (hFitValsG : ∀ v ∈ win.valsG, Fits w v)
      (hFitQuery : ∀ v ∈ win.querySlice, Fits w v)
      (hFitArrL : Fits w (inp0 + win.baseL + win.valsL.length))
      (hFitArrG : Fits w (inp0 + win.baseG + win.valsG.length))
      (hFitArrQ :
        Fits w (cfg.mBase + cfg.queryOffset argTbl gateTbl (laneBase ^^^ (sNum <<< pref)) +
          win.querySlice.length))
      (hFitWinBuf : Fits w (winBuf0 + (eFreeWindowParamsBin win).length)) :
      SeedSpec w cfg0 out0 inp0 winBuf0 cfg argTbl gateTbl prefBits sNum pref mem
        cursor laneBase (some win)

/-- A seed only reads memory below the output frame. -/
private theorem SeedSpec.of_agree {w cfg0 out0 inp0 winBuf0 sNum pref cursor laneBase : ℕ}
    {cfg : WindowCfg} {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool}
    {mem mem' : ℕ → ℕ} {ow : Option FreeWindowParams}
    (h : SeedSpec w cfg0 out0 inp0 winBuf0 cfg argTbl gateTbl prefBits sNum pref mem
      cursor laneBase ow) (agree : ∀ a < out0, mem' a = mem a) :
    SeedSpec w cfg0 out0 inp0 winBuf0 cfg argTbl gateTbl prefBits sNum pref mem'
      cursor laneBase ow := by
  cases h with
  | mkNone hCur => exact .mkNone hCur
  | mkSome win hCur hPE hWS hAL hAG hLVL hLVG hVL hVG hQ hBVL hBVG hBQ
      hFS hFE hFC hFBL hFBG hFVL hFVG hFQ hFAL hFAG hFAQ hFWB =>
    exact .mkSome win hCur hPE hWS hAL hAG hLVL hLVG
      (fun i => (agree _ (by omega)).trans (hVL i))
      (fun i => (agree _ (by omega)).trans (hVG i))
      (fun i => (agree _ (by omega)).trans (hQ i))
      hBVL hBVG hBQ hFS hFE hFC hFBL hFBG hFVL hFVG hFQ hFAL hFAG hFAQ hFWB

private theorem stepShift_exec {w pref r dst0 : ℕ} {s : BitString r} (x : Data 34)
    (hS : x.regs sVal = (BitString.equivFin r s).val)
    (hPref : x.regs prefZeros = pref) (hR : x.regs rVal = r) (hDst : x.regs dst = dst0)
    (hFitS : Fits w (BitString.equivFin r s).val)
    (hFitDst : Fits w (dst0 + (2 * (pref + r) + 1))) (hFit2 : Fits w 2) :
    let sh := List.replicate pref false ++ List.ofFn s
    ∃ y, ExecWithin w stepShift x y (WriteShiftDelim.ticks pref r + 6) ∧
      y.regs zero = 0 ∧ y.regs dst = dst0 + (Cslib.Encoding.delimit sh).length ∧
      MemBits y.mem dst0 (Cslib.Encoding.delimit sh) ∧
      (∀ a, a < dst0 ∨ dst0 + (Cslib.Encoding.delimit sh).length ≤ a → y.mem a = x.mem a) := by
  dsimp only
  unfold stepShift shiftSub
  wram_exec [hPref, hR, hS, hDst]
  wram_call (WriteShiftDelim.exec pref r s dst0) renamed
    [hFitS, hFitDst, hFit2] with y ⟨⟨hd, bits, frame⟩, regs⟩
  wram_exec [hd]
  wram_simp *
  exact ⟨bits, frame⟩

/-- Static window-config, table, layout, and fit invariants shared by `branchSome`/`loopBody`. -/
private structure LaneEnv (w cfg0 out0 winBuf0 : ℕ) (cfg : WindowCfg)
    (argTbl gateTbl : List (ℕ × ℕ)) (prefBits : List Bool) (mem : ℕ → ℕ) : Prop where
  cfgMem : ∀ i : Fin 20, mem (cfg0 + i.val) = cfg.toList[i.val]!
  twoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1
  nPos : 0 < cfg.nVal
  argLen : argTbl.length = cfg.dSub1
  gateLen : gateTbl.length = cfg.dSub1
  argMem : ∀ i : Fin argTbl.length,
    mem (cfg.argTblPtr + 2 * i.val) = argTbl[i.val].1 ∧
    mem (cfg.argTblPtr + 2 * i.val + 1) = argTbl[i.val].2
  gateMem : ∀ i : Fin gateTbl.length,
    mem (cfg.gateTblPtr + 2 * i.val) = gateTbl[i.val].1 ∧
    mem (cfg.gateTblPtr + 2 * i.val + 1) = gateTbl[i.val].2
  prefLen : cfg.winConstLen = prefBits.length
  prefMem : MemBits mem cfg.winConstPtr prefBits
  belowCfg : cfg0 + 20 ≤ out0
  belowArg : cfg.argTblPtr + 2 * argTbl.length ≤ out0
  belowGate : cfg.gateTblPtr + 2 * gateTbl.length ≤ out0
  belowPref : cfg.winConstPtr + prefBits.length ≤ out0
  outWin : out0 + 8 ≤ winBuf0
  fitN : Fits w cfg.nVal
  fitPref : Fits w (cfg.winConstPtr + prefBits.length)
  fit1 : Fits w 1

private theorem LaneEnv.of_agree {w cfg0 out0 winBuf0 : ℕ} {cfg : WindowCfg}
    {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool} {mem mem' : ℕ → ℕ}
    (h : LaneEnv w cfg0 out0 winBuf0 cfg argTbl gateTbl prefBits mem)
    (agree : ∀ a < out0, mem' a = mem a) :
    LaneEnv w cfg0 out0 winBuf0 cfg argTbl gateTbl prefBits mem' :=
  ⟨readTable_of_agree h.cfgMem h.belowCfg agree, h.twoPow, h.nPos, h.argLen, h.gateLen,
   readPair_of_agree h.argMem h.belowArg agree, readPair_of_agree h.gateMem h.belowGate agree,
   h.prefLen, memBits_congr h.prefMem fun a _ ha => agree a (by have := h.belowPref; omega),
   h.belowCfg, h.belowArg, h.belowGate, h.belowPref, h.outWin, h.fitN, h.fitPref, h.fit1⟩

private theorem branchSome_exec {w cfg0 out0 inp0 sNum pref winBuf0 dCur laneBase : ℕ}
    {cfg : WindowCfg} {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool}
    {win : FreeWindowParams} (z : Data 34)
    (hCfg : z.regs winCfgBase = cfg0) (hOut : z.regs outFrame = out0)
    (hInp : z.regs inputBase = inp0) (hS : z.regs sVal = sNum)
    (hPref : z.regs prefZeros = pref) (hWBuf : z.regs winBuf = winBuf0)
    (hDst : z.regs dst = dCur) (hs1 : z.regs s1 = 1) (hs2 : z.regs s2 = laneBase)
    (hEnv : LaneEnv w cfg0 out0 winBuf0 cfg argTbl gateTbl prefBits z.mem)
    (hWinDst : winBuf0 + (eFreeWindowParamsBin win).length ≤ dCur)
    (hFitDst : Fits w (dCur + 2 + (Cslib.Encoding.delimit (eFreeWindowParamsBin win)).length))
    (hSpec : SeedSpec w cfg0 out0 inp0 winBuf0 cfg argTbl gateTbl prefBits sNum pref z.mem
      0 laneBase (some win)) :
    let outBits := [true, true] ++ Cslib.Encoding.delimit (eFreeWindowParamsBin win)
    ∃ y, ExecWithin w branchSome z y
        (WriteFreeWindow.ticks cfg.dSub1 prefBits.length win +
          CopyDelimitedBits.ticks (eFreeWindowParamsBin win).length + 14) ∧
      y.regs dst = dCur + outBits.length ∧ MemBits y.mem dCur outBits ∧
      (∀ a, a < out0 ∨ (out0 + 8 ≤ a ∧ a < winBuf0) ∨
        (winBuf0 + (eFreeWindowParamsBin win).length ≤ a ∧ a < dCur) ∨
        dCur + outBits.length ≤ a → y.mem a = z.mem a) := by
  obtain ⟨hCfgMem, hTwoPow, hNPos, hArgLen, hGateLen, hArgMem, hGateMem, hPrefLen, hPrefMem,
    hBelowCfg, hBelowArg, hBelowGate, hBelowPref, hOutWin, hFitN, hFitPref, hFit1⟩ := hEnv
  cases hSpec with
  | mkSome _ _ hPrefEq hWinSpec hAddrsL hAddrsG hLenVL hLenVG hValsL hValsG hQuery
      hBelowVL hBelowVG hBelowQ hFitShift hFitEll hFitComp hFitBaseL hFitBaseG
      hFitValsL hFitValsG hFitQuery hFitArrL hFitArrG hFitArrQ hFitWinBuf =>
  dsimp only
  have hFitDel : Fits w (dCur + 2 + (2 * (eFreeWindowParamsBin win).length + 1)) := by
    simpa [length_delimit] using hFitDst
  unfold branchSome winSub branchSomeFinish delSub
  wram_exec [branchSomePrep, hCfg, hOut, hInp, hS, hPref, hWBuf, hDst, hs1, hs2,
    hFitShift, hFitEll]
  wram_call (WriteFreeWindow.exec (cfg0 := cfg0) (out0 := out0) (inp0 := inp0)
    (dst0 := winBuf0) (ℓ := laneBase ^^^ (sNum <<< pref)) (cfg := cfg)
    (argTbl := argTbl) (gateTbl := gateTbl) (prefBits := prefBits) (win := win)
    (hDisjCfgOut := Or.inl hBelowCfg) (hDisjArgOut := Or.inl hBelowArg)
    (hDisjGateOut := Or.inl hBelowGate) (hDisjPrefOut := Or.inl hBelowPref)
    (hDisjVLOut := Or.inl hBelowVL) (hDisjVGOut := Or.inl hBelowVG)
    (hDisjQOut := Or.inl hBelowQ)) renamed with y ⟨⟨hd, window, hFr⟩, regs⟩
  · wram_exec * [hd]
    wram_call (CopyDelimitedBits.exec winBuf0 (dCur + 2) (eFreeWindowParamsBin win)
      (hDisj := Or.inl (hWinDst.trans (Nat.le_add_right ..))))
      renamed with v ⟨⟨hd', bits, frame⟩, regs'⟩
    wram_exec [hd']
    wram_simp *
    refine ⟨by rw [List.length_append, ← Nat.add_assoc]; rfl, ?_, ?_⟩
    · refine memBits_append (memBits_pair ?_ ?_) bits
      · wram_simp [Bool.toNat_true, frame dCur (Or.inl (by omega)), hFr dCur (by omega) (by omega)]
      · wram_simp [Bool.toNat_true, frame (dCur + 1) (Or.inl (by omega)),
          hFr (dCur + 1) (by omega) (by omega)]
    · intro a ha
      simp only [List.length_append, List.length_cons, List.length_nil] at ha
      wram_simp [frame a (by omega), hFr a (by omega) (by omega)]
  all_goals
    intro i
    wram_simp [Data.comap_mem]
    first
    | exact hCfgMem i
    | exact hArgMem i
    | exact hGateMem i
    | exact hPrefMem i
    | exact hValsL i
    | exact hValsG i
    | exact hQuery i

private theorem body_exec {w cfg0 out0 inp0 tCur remN sNum pref winBuf0 dCur cursor laneBase : ℕ}
    {cfg : WindowCfg} {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool}
    {ow : Option FreeWindowParams} (z : Data 34)
    (hCfg : z.regs winCfgBase = cfg0) (hOut : z.regs outFrame = out0)
    (hInp : z.regs inputBase = inp0) (hTbl : z.regs seedTblPtr = tCur)
    (hRem : z.regs seedRem = remN + 1) (hS : z.regs sVal = sNum)
    (hPref : z.regs prefZeros = pref) (hWBuf : z.regs winBuf = winBuf0)
    (hDst : z.regs dst = dCur) (hZ : z.regs zero = 0)
    (hCurMem : z.mem tCur = cursor) (hBaseMem : z.mem (tCur + 1) = laneBase)
    (hEnv : LaneEnv w cfg0 out0 winBuf0 cfg argTbl gateTbl prefBits z.mem)
    (hWinCap : ∀ win, ow = some win → winBuf0 + (eFreeWindowParamsBin win).length ≤ dCur)
    (hOutDst : out0 + 8 ≤ dCur) (hFitT2 : Fits w (tCur + 2)) (hFitRem : Fits w remN)
    (hFitDst : Fits w (dCur + (match ow with
      | none => [false]
      | some win => [true, true] ++ Cslib.Encoding.delimit (eFreeWindowParamsBin win)).length))
    (hSpec : SeedSpec w cfg0 out0 inp0 winBuf0 cfg argTbl gateTbl prefBits sNum pref z.mem
      cursor laneBase ow) :
    let segBits := match ow with
      | none => [false]
      | some win => [true, true] ++ Cslib.Encoding.delimit (eFreeWindowParamsBin win)
    ∃ y, ExecWithin w loopBody z y (seedTicks cfg.dSub1 prefBits.length ow - 2) ∧
      y.regs seedTblPtr = tCur + 2 ∧ y.regs seedRem = remN ∧ y.regs dst = dCur + segBits.length ∧
      MemBits y.mem dCur segBits ∧
      (∀ a, a < out0 ∨ dCur + segBits.length ≤ a → y.mem a = z.mem a) ∧
      (∀ a, winBuf0 ≤ a → a < dCur →
        (∀ win, ow = some win → winBuf0 + (eFreeWindowParamsBin win).length ≤ a) →
        y.mem a = z.mem a) := by
  have hFit1 := hEnv.fit1
  cases ow with
  | none =>
    have hCur : 0 < cursor := by cases hSpec; assumption
    simp only [List.length_singleton] at hFitDst
    wram_exec [loopBody, stepLoadSeed, branchNone, hTbl, hRem, hCurMem, hBaseMem,
      hZ, hDst, hCur, seedTicks]
    wram_simp * [List.length_singleton]
    refine ⟨memBits_singleton (by wram_simp [Bool.toNat_false, Function.update_self]),
      fun _ _ => by wram_simp, fun _ _ _ _ => by wram_simp⟩
  | some win =>
    have hCur : cursor = 0 := by cases hSpec; assumption
    subst hCur
    rw [List.length_append, ← Nat.add_assoc] at hFitDst
    wram_exec [loopBody, stepLoadSeed, hTbl, hRem, hCurMem, hBaseMem, hZ]
    wram_call (branchSome_exec (cfg0 := cfg0) (out0 := out0) (inp0 := inp0) (sNum := sNum)
      (pref := pref) (winBuf0 := winBuf0) (dCur := dCur) (laneBase := laneBase) (cfg := cfg)
      (argTbl := argTbl) (gateTbl := gateTbl) (prefBits := prefBits) (win := win)
      (hWinDst := hWinCap win rfl) ..) framed [hCfg, hOut, hInp, hS, hPref, hWBuf, hDst]
      with v m ⟨hd, bits, frame⟩
    refine ⟨?_, hd, bits,
      fun a ha => frame a (ha.elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inr)),
      fun a _ ha cap => frame a (Or.inr (Or.inr (Or.inl ⟨cap win rfl, ha⟩)))⟩
    simp only [seedTicks]
    omega

/-- Full specification of `WriteLocalJobLane.code`: writes `eLocalJobLane lane` into `dst0`
(using scratch `outFrame[0..7]` and `winBuf`), leaving `< out0` and `[dst0 + len, ∞)` intact. -/
theorem exec {w cfg0 out0 inp0 tbl0 pref r winBuf0 dst0 : ℕ}
    {cfg : WindowCfg} {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool}
    {s : BitString r} {seeds : List (ℕ × ℕ)} {wps : List (Option FreeWindowParams)}
    (x : Data 34)
    (hCfg : x.regs winCfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hInp : x.regs inputBase = inp0) (hTbl : x.regs seedTblPtr = tbl0)
    (hRem : x.regs seedRem = wps.length) (hS : x.regs sVal = (BitString.equivFin r s).val)
    (hPref : x.regs prefZeros = pref) (hR : x.regs rVal = r)
    (hWBuf : x.regs winBuf = winBuf0) (hDst : x.regs dst = dst0)
    (hSeedsLen : seeds.length = wps.length)
    (hSeedsMem : ∀ i : Fin wps.length,
      x.mem (tbl0 + 2 * i.val) = seeds[i.val]!.1 ∧
      x.mem (tbl0 + 2 * i.val + 1) = seeds[i.val]!.2)
    (hSeedsSpec : ∀ i : Fin wps.length,
      SeedSpec w cfg0 out0 inp0 winBuf0 cfg argTbl gateTbl prefBits
        (BitString.equivFin r s).val pref x.mem seeds[i.val]!.1 seeds[i.val]!.2 wps[i.val])
    (hCfgMem : ∀ i : Fin 20, x.mem (cfg0 + i.val) = cfg.toList[i.val]!)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1) (hNPos : 0 < cfg.nVal)
    (hArgLen : argTbl.length = cfg.dSub1) (hGateLen : gateTbl.length = cfg.dSub1)
    (hArgMem : ∀ i : Fin argTbl.length,
      x.mem (cfg.argTblPtr + 2 * i.val) = argTbl[i.val].1 ∧
      x.mem (cfg.argTblPtr + 2 * i.val + 1) = argTbl[i.val].2)
    (hGateMem : ∀ i : Fin gateTbl.length,
      x.mem (cfg.gateTblPtr + 2 * i.val) = gateTbl[i.val].1 ∧
      x.mem (cfg.gateTblPtr + 2 * i.val + 1) = gateTbl[i.val].2)
    (hPrefLen : cfg.winConstLen = prefBits.length)
    (hPrefMem : MemBits x.mem cfg.winConstPtr prefBits)
    (hBelowTbl : tbl0 + 2 * wps.length ≤ out0)
    (hBelowCfg : cfg0 + 20 ≤ out0)
    (hBelowArg : cfg.argTblPtr + 2 * argTbl.length ≤ out0)
    (hBelowGate : cfg.gateTblPtr + 2 * gateTbl.length ≤ out0)
    (hBelowPref : cfg.winConstPtr + prefBits.length ≤ out0)
    (hOutWin : out0 + 8 ≤ winBuf0) (hWinDst0 : winBuf0 ≤ dst0)
    (hWinCap : ∀ win, some win ∈ wps → winBuf0 + (eFreeWindowParamsBin win).length ≤ dst0)
    (hFitS : Fits w (BitString.equivFin r s).val)
    (hFitTbl : Fits w (tbl0 + 2 * wps.length))
    (hFitN : Fits w cfg.nVal) (hFitPref : Fits w (cfg.winConstPtr + prefBits.length))
    (hFit2 : Fits w 2)
    (hFitDst : Fits w (dst0 +
      (eLocalJobLane ⟨List.replicate pref false ++ List.ofFn s, wps⟩).length)) :
    let lane : LocalJobLane := ⟨List.replicate pref false ++ List.ofFn s, wps⟩
    ∃ y, ExecWithin w code x y (ticks pref r cfg.dSub1 prefBits.length wps) ∧
      y.regs dst = dst0 + (eLocalJobLane lane).length ∧
      MemBits y.mem dst0 (eLocalJobLane lane) ∧
      (∀ a, a < out0 ∨ dst0 + (eLocalJobLane lane).length ≤ a → y.mem a = x.mem a) := by
  dsimp only
  set sh := List.replicate pref false ++ List.ofFn s
  let encode : Option FreeWindowParams → List Bool := fun ow =>
    match ow with
    | none => [false]
    | some win => [true, true] ++ Cslib.Encoding.delimit (eFreeWindowParamsBin win)
  have hLaneEq : eLocalJobLane ⟨sh, wps⟩ =
      Cslib.Encoding.delimit sh ++ wps.flatMap encode := eLocalJobLane_eq ⟨sh, wps⟩
  have hLenSh : (Cslib.Encoding.delimit sh).length = 2 * (pref + r) + 1 := by
    rw [length_delimit, List.length_append, List.length_replicate, List.length_ofFn]
  have hFitShDst : Fits w (dst0 + (2 * (pref + r) + 1)) := by
    rw [← hLenSh]
    exact hFitDst.of_le (by rw [hLaneEq, List.length_append]; omega)
  have hEnv0 : LaneEnv w cfg0 out0 winBuf0 cfg argTbl gateTbl prefBits x.mem :=
    ⟨hCfgMem, hTwoPow, hNPos, hArgLen, hGateLen, hArgMem, hGateMem, hPrefLen, hPrefMem,
     hBelowCfg, hBelowArg, hBelowGate, hBelowPref, hOutWin, hFitN, hFitPref,
     hFit2.of_le (by decide)⟩
  let done (k : ℕ) : List Bool := Cslib.Encoding.delimit sh ++ (wps.take k).flatMap encode
  let I (z : Data 34) : Prop :=
    let k := wps.length - z.regs seedRem
    z.regs seedRem ≤ wps.length ∧ z.regs seedTblPtr = tbl0 + 2 * k ∧
      z.regs dst = dst0 + (done k).length ∧ MemBits z.mem dst0 (done k) ∧
      ∀ a, a < out0 ∨ dst0 + (done k).length ≤ a → z.mem a = x.mem a
  let Φ (z : Data 34) : ℕ :=
    ((wps.drop (wps.length - z.regs seedRem)).map (seedTicks cfg.dSub1 prefBits.length)).sum
  have hDone0 : done 0 = Cslib.Encoding.delimit sh := by simp [done]
  apply WP.exists_execWithin
  unfold code
  wram_call (stepShift_exec (pref := pref) (r := r) (dst0 := dst0) (s := s) ..) framed
    [hS, hPref, hR, hDst, hFitS, hFitShDst, hFit2] with v0 m0 ⟨hz0, hdst0, hbits0, hfr0⟩
  wram_loop_potential I potential Φ [hCfg, hOut, hInp, hTbl, hRem, hS, hPref, hWBuf, hz0, hdst0,
    Nat.sub_self, Nat.mul_zero, Nat.add_zero, le_rfl, hDone0]
  · exact ⟨rfl, hbits0, fun a ha => hfr0 a (ha.imp (by omega) id)⟩
  · rintro v m ⟨hle, htbl, hdst, hbits, hfr⟩ hlt
    let k := wps.length - v seedRem
    have hk : k < wps.length := by omega
    have hbel (a) (ha : a < out0) : m a = x.mem a := hfr a (Or.inl ha)
    have hsd := hSeedsMem ⟨k, hk⟩
    have hdone : done (k + 1) = done k ++ encode wps[k] := by
      simp only [done, List.take_succ_eq_append_getElem hk, List.flatMap_append,
        List.flatMap_singleton, List.append_assoc]
    have hlenLe : (done k).length + (encode wps[k]).length ≤ (eLocalJobLane ⟨sh, wps⟩).length := by
      rw [← List.length_append, ← hdone, hLaneEq, List.length_append, List.length_append]
      have hsub := congrArg (List.length ∘ List.flatMap encode) (List.take_append_drop (k + 1) wps)
      simp only [Function.comp_def, List.flatMap_append, List.length_append] at hsub
      omega
    have hFitT : Fits w (tbl0 + 2 * k + 2) := hFitTbl.of_le (by omega)
    have hFitD : Fits w (dst0 + (done k).length + (encode wps[k]).length) :=
      hFitDst.of_le (by omega)
    wram_call (body_exec (cfg0 := cfg0) (out0 := out0) (inp0 := inp0) (tCur := tbl0 + 2 * k)
      (remN := v seedRem - 1) (sNum := (BitString.equivFin r s).val) (pref := pref)
      (winBuf0 := winBuf0) (dCur := dst0 + (done k).length) (cursor := (seeds[k]!).1)
      (laneBase := (seeds[k]!).2) (cfg := cfg) (argTbl := argTbl) (gateTbl := gateTbl)
      (prefBits := prefBits) (ow := wps[k])
      (hWinCap := fun win hw => by have := hWinCap win (hw ▸ List.getElem_mem hk); omega) ..) framed
      [k, hCfg, hOut, hInp, htbl, Nat.sub_add_cancel (by omega : 1 ≤ v seedRem), hS, hPref, hWBuf,
        hdst, hz0, (hbel _ (by omega)).trans hsd.1, (hbel _ (by omega)).trans hsd.2,
        hEnv0.of_agree hbel, hFitT, hFitD, (hSeedsSpec ⟨k, hk⟩).of_agree hbel]
      with v1 m1 ⟨htbl1, hrem1, hdst1, hbits1, hfr1, hmid1⟩
    · have hk1 : wps.length - v1 seedRem = k + 1 := by omega
      refine ⟨⟨by omega, by omega, by rw [hk1, hdone, List.length_append, hdst1, Nat.add_assoc],
          ?_, ?_⟩, ?_⟩
      · rw [hk1, hdone]
        exact memBits_append (memBits_congr hbits fun a ha1 ha2 =>
          hmid1 a (by omega) ha2 fun win hw => by
            have := hWinCap win (hw ▸ List.getElem_mem hk)
            omega) hbits1
      · intro a ha
        rw [hk1, hdone, List.length_append] at ha
        dsimp only [k, encode] at ha
        exact (hfr1 a (by omega)).trans (hfr a (by omega))
      · wram_simp [Φ]
        dsimp only [k] at hk1
        rw [List.drop_eq_getElem_cons (by omega : wps.length - v seedRem < wps.length),
          List.map_cons, List.sum_cons, hk1]
        cases wps[wps.length - v seedRem] <;> simp only [seedTicks] <;> omega
  · rintro v m ⟨hle, _, hdst, hbits, hfr⟩ hstop
    have hz : v seedRem = 0 := by omega
    have hdone : done wps.length = eLocalJobLane ⟨sh, wps⟩ := by simp [done, hLaneEq]
    simp only [hz, Nat.sub_zero, hdone] at hdst hbits hfr
    refine ⟨?_, hdst, hbits, hfr⟩
    wram_simp [Φ, ticks, hRem, Nat.sub_self, List.drop_zero]
    omega

end WriteLocalJobLane

/-! ### Part 2: `LocalDirectoryGather` (`Code .exact 48`) -/

/-- Static 23-word configuration header read by `LocalDirectoryGather.code` at `hdrBase`. -/
structure GatherCfg where
  /-- Base address of unpacked claim words (`cA`, stride `J = outB * twoPowR`). -/
  cABase : ℕ
  /-- Base address of flat guard bits (`cB`). -/
  cBBase : ℕ
  /-- Base address of directory width bits inside `cB`. -/
  dirBase : ℕ
  /-- Base address of received payload bits inside `cB`. -/
  payBase : ℕ
  /-- Base address of decoded per-arc widths (`widthArr`). -/
  widthArr : ℕ
  /-- Base address of decoded per-arc payload offsets (`startArr`). -/
  startArr : ℕ
  /-- Base address of `freeDiagramInput` words. -/
  inputBase : ℕ
  /-- Base address of the 20-word `WindowCfg` header. -/
  winCfgBase : ℕ
  /-- Base address of the 8-word `ComputeWindowRanges` scratch frame. -/
  outFrame : ℕ
  /-- Base address of the `WriteFreeWindow` scratch buffer. -/
  winBuf : ℕ
  /-- Base address of the `WriteLocalJobLane` scratch buffer. -/
  laneBuf : ℕ
  /-- Address of the 2-bit constant `[1, 0]` (`mid = [true, false]`). -/
  midPtr : ℕ
  /-- Address of the 3-bit constant `[1, 0, 0]` (`post = [true, false, false]`). -/
  postPtr : ℕ
  /-- Base address of the `12 * J`-cell `SegmentIssuer` record array. -/
  recsBase : ℕ
  /-- Base address of the dynamic arena for per-job `pre`, `adm`, and `recv` data. -/
  arenaBase : ℕ
  /-- Base address of the layout table mapping `lamIdx ↦ baseTblPtr`. -/
  layoutTblPtr : ℕ
  /-- Number of output bases (`outB`). -/
  outB : ℕ
  /-- Number of binary lanes per base (`2 ^ r`). -/
  twoPowR : ℕ
  /-- Lane bit-width `r`. -/
  rVal : ℕ
  /-- Number of leading zero bits prepended to `s` in `lane.shift`. -/
  prefZeros : ℕ
  /-- Bit-width `qDir` of each directory width field. -/
  qDir : ℕ
  /-- Number of half-arc sides per vertex (`deg + deg`). -/
  recvCount : ℕ
  /-- Total span of `s.claims` at stride `J` (`Fintype.card K * J`). -/
  claimsSpan : ℕ

/-- Flat 23-word representation of `GatherCfg` in memory at `[hdrBase, hdrBase + 23)`. -/
def GatherCfg.toList (c : GatherCfg) : List ℕ :=
  [c.cABase, c.cBBase, c.dirBase, c.payBase, c.widthArr, c.startArr, c.inputBase,
   c.winCfgBase, c.outFrame, c.winBuf, c.laneBuf, c.midPtr, c.postPtr, c.recsBase,
   c.arenaBase, c.layoutTblPtr, c.outB, c.twoPowR, c.rVal, c.prefZeros, c.qDir,
   c.recvCount, c.claimsSpan]

/-- Per-base 7-word static descriptor stored at `baseTblPtr + 7 * b`. -/
structure BaseEntry where
  /-- Address of precomputed `SegmentIssuer.tagged (delimit (eLocalJobBase base))` bits. -/
  baseTagPtr : ℕ
  /-- Bit-length of `baseTag`. -/
  baseTagLen : ℕ
  /-- Address of `seedCount` 2-word `(cursor, laneBaseVal)` seed entries. -/
  seedTblPtr : ℕ
  /-- Number of seed entries for this base. -/
  seedCount : ℕ
  /-- Address of `haloLen` 3-word `(staticBase, xorRow, stride)` halo entries. -/
  haloTblPtr : ℕ
  /-- Number of halo words for this base. -/
  haloLen : ℕ
  /-- Address of `recvCount` 2-word `(arcBase, xorMask)` half-arc entries. -/
  recvTblPtr : ℕ

/-- Flat 7-word representation of `BaseEntry` in memory at `[basePtr, basePtr + 7)`. -/
def BaseEntry.toList (e : BaseEntry) : List ℕ :=
  [e.baseTagPtr, e.baseTagLen, e.seedTblPtr, e.seedCount, e.haloTblPtr, e.haloLen, e.recvTblPtr]

namespace LocalDirectoryGather

-- Persistent caller registers `0..9` and caller temporaries `10..13` (all `< 14`, preserved across
-- every callee embedded at `Fin.natAdd 14`).
abbrev hdrBase : Fin 48 := 0
abbrev basePtr : Fin 48 := 1
abbrev bRem : Fin 48 := 2
abbrev sCur : Fin 48 := 3
abbrev twoPowR : Fin 48 := 4
abbrev curRec : Fin 48 := 5
abbrev idxCur : Fin 48 := 6
abbrev arenaPtr : Fin 48 := 7
abbrev zero : Fin 48 := 8
abbrev one : Fin 48 := 9
abbrev t0 : Fin 48 := 10
abbrev t1 : Fin 48 := 11
abbrev t2 : Fin 48 := 12
abbrev t3 : Fin 48 := 13

-- Callee window registers `14..23` (first 10 registers of `Fin.natAdd 14`).
abbrev c0 : Fin 48 := 14
abbrev c1 : Fin 48 := 15
abbrev c2 : Fin 48 := 16
abbrev c3 : Fin 48 := 17
abbrev c4 : Fin 48 := 18
abbrev c5 : Fin 48 := 19
abbrev c6 : Fin 48 := 20
abbrev c7 : Fin 48 := 21
abbrev c8 : Fin 48 := 22
abbrev c9 : Fin 48 := 23

private def embLane : Fin 34 → Fin 48 := Fin.natAdd 14
private def embCopy : Fin 6 → Fin 48 := fun i => ⟨14 + i.val, by omega⟩
private def embDel : Fin 8 → Fin 48 := fun i => ⟨14 + i.val, by omega⟩
private def embHalo : Fin 12 → Fin 48 := fun i => ⟨14 + i.val, by omega⟩
private def embRecv : Fin 16 → Fin 48 := fun i => ⟨14 + i.val, by omega⟩

-- Phase 0: initialize loop registers from `hdrBase` (reg 0) and `lamIdx` (reg 1).
private def stepInit1 : Code .exact 48 :=
  ram_exact[
    zero ← #0; one ← #1; idxCur ← #0;
    t0 ← #15; t0 ← hdrBase + t0; t0 ← *t0;
    t0 ← t0 + basePtr; basePtr ← *t0
  ]

private def stepInit2 : Code .exact 48 :=
  ram_exact[
    t0 ← #16; t0 ← hdrBase + t0; bRem ← *t0;
    t0 ← #17; t0 ← hdrBase + t0; twoPowR ← *t0;
    t0 ← #13; t0 ← hdrBase + t0; curRec ← *t0;
    t0 ← #14; t0 ← hdrBase + t0; arenaPtr ← *t0
  ]

private def stepInit : Code .exact 48 := .seq stepInit1 stepInit2

-- Phase 1: emit `pre` into `[arenaPtr, arenaPtr + pre.length)` and fill record cells
-- `curRec[0..5]` and `curRec[8..9]`.
private def prepLane1 : Code .exact 48 :=
  ram_exact[
    t0 ← #7; t0 ← hdrBase + t0; c0 ← *t0;
    t0 ← #8; t0 ← hdrBase + t0; c1 ← *t0;
    t0 ← #6; t0 ← hdrBase + t0; c2 ← *t0;
    t0 ← #2; t0 ← basePtr + t0; c3 ← *t0;
    t0 ← #3; t0 ← basePtr + t0; c4 ← *t0
  ]

private def prepLane2 : Code .exact 48 :=
  ram_exact[
    c5 ← sCur;
    t0 ← #19; t0 ← hdrBase + t0; c6 ← *t0;
    t0 ← #18; t0 ← hdrBase + t0; c7 ← *t0;
    t0 ← #9; t0 ← hdrBase + t0; c8 ← *t0;
    t0 ← #10; t0 ← hdrBase + t0; c9 ← *t0
  ]

private def prepCopyBase : Code .exact 48 :=
  ram_exact[
    t0 ← arenaPtr;
    t2 ← #10; t2 ← hdrBase + t2; t2 ← *t2;
    t1 ← c9 - t2;
    c0 ← *basePtr;
    c1 ← arenaPtr;
    t3 ← basePtr + one; c2 ← *t3
  ]

private def prepCopyLane : Code .exact 48 :=
  ram_exact[
    t2 ← #10; t2 ← hdrBase + t2; c0 ← *t2;
    c2 ← t1
  ]

private def storePreClaims : Code .exact 48 :=
  ram_exact[
    arenaPtr ← c1;
    *curRec ← t0;
    t2 ← curRec + one; *t2 ← arenaPtr;
    t2 ← t2 + one;
    c0 ← *hdrBase; c0 ← c0 + idxCur; *t2 ← c0;
    t2 ← t2 + one;
    t3 ← #22; t3 ← hdrBase + t3; t3 ← *t3;
    c0 ← c0 + t3; *t2 ← c0
  ]

private def storeMid : Code .exact 48 :=
  ram_exact[
    t2 ← #4; t2 ← curRec + t2;
    t3 ← #11; t3 ← hdrBase + t3; c0 ← *t3; *t2 ← c0;
    t2 ← t2 + one; c1 ← #2; c0 ← c0 + c1; *t2 ← c0
  ]

private def storePost : Code .exact 48 :=
  ram_exact[
    t2 ← #8; t2 ← curRec + t2;
    t3 ← #12; t3 ← hdrBase + t3; c0 ← *t3; *t2 ← c0;
    t2 ← t2 + one; c1 ← #3; c0 ← c0 + c1; *t2 ← c0
  ]

private def stepEmitLane : Code .exact 48 :=
  .seq prepLane1 (.seq prepLane2 (WriteLocalJobLane.code.rename embLane))

private def stepCopyPre : Code .exact 48 :=
  .seq prepCopyBase (.seq (CopyBits.code.rename embCopy)
    (.seq prepCopyLane (CopyDelimitedBits.code.rename embDel)))

private def stepEmitPreRec : Code .exact 48 :=
  .seq storePreClaims (.seq storeMid storePost)

private def stepEmitPre : Code .exact 48 :=
  .seq stepEmitLane (.seq stepCopyPre stepEmitPreRec)

-- Phase 2: emit `adm` halo words into `[arenaPtr, arenaPtr + haloLen)` and fill `curRec[6..7]`.
private def prepHalo : Code .exact 48 :=
  ram_exact[
    t0 ← arenaPtr;
    t2 ← #4; t2 ← basePtr + t2; c0 ← *t2;
    t2 ← hdrBase + one; c1 ← *t2;
    c2 ← sCur;
    c3 ← arenaPtr;
    t2 ← #5; t2 ← basePtr + t2; c4 ← *t2
  ]

private def storeHalo : Code .exact 48 :=
  ram_exact[
    arenaPtr ← c3;
    t2 ← #6; t2 ← curRec + t2; *t2 ← t0;
    t2 ← t2 + one; *t2 ← arenaPtr
  ]

private def stepEmitHalo : Code .exact 48 :=
  .seq prepHalo (.seq (GatherHalo.code.rename embHalo) storeHalo)

-- Phase 3: emit `recv` bits into `[arenaPtr, arenaPtr + recv.length)`, fill `curRec[10..11]`,
-- and advance `curRec += 12`, `idxCur += 1`, `sCur += 1`.
private def prepRecv1 : Code .exact 48 :=
  ram_exact[
    t0 ← arenaPtr;
    t2 ← #6; t2 ← basePtr + t2; c0 ← *t2;
    t2 ← #2; t2 ← hdrBase + t2; c1 ← *t2;
    t2 ← #3; t2 ← hdrBase + t2; c2 ← *t2;
    t2 ← #4; t2 ← hdrBase + t2; c3 ← *t2
  ]

private def prepRecv2 : Code .exact 48 :=
  ram_exact[
    t2 ← #5; t2 ← hdrBase + t2; c4 ← *t2;
    t2 ← #20; t2 ← hdrBase + t2; c5 ← *t2;
    c6 ← sCur;
    c7 ← arenaPtr;
    t2 ← #21; t2 ← hdrBase + t2; c8 ← *t2
  ]

private def storeRecvAdvance : Code .exact 48 :=
  ram_exact[
    arenaPtr ← c7;
    t2 ← #10; t2 ← curRec + t2; *t2 ← t0;
    t2 ← t2 + one; *t2 ← arenaPtr;
    t2 ← #12; curRec ← curRec + t2;
    idxCur ← idxCur + one;
    sCur ← sCur + one
  ]

private def stepEmitRecv : Code .exact 48 :=
  .seq prepRecv1 (.seq prepRecv2 (.seq (GatherRecv.code.rename embRecv) storeRecvAdvance))

private def innerBody : Code .exact 48 :=
  .seq stepEmitPre (.seq stepEmitHalo stepEmitRecv)

private def resetS : Code .exact 48 :=
  (ram_exact[sCur ← zero] : Code .exact 48)

private def stepNextBase : Code .exact 48 :=
  ram_exact[t0 ← #7; basePtr ← basePtr + t0; bRem ← bRem - one]

private def outerBody : Code .exact 48 :=
  .seq resetS (.seq (.loop (.lt sCur twoPowR) innerBody) stepNextBase)

/-- Fixed-before-`n` exact-basis WordRAM program that materializes all `J = outB * 2 ^ r`
`SegmentIssuer.Stored` local job records into `[recsBase, recsBase + 12 * J)` and dynamic arena
payloads starting at `arenaBase`, given only `hdrBase` (reg 0) and `lamIdx` (reg 1). -/
def code : Code .exact 48 :=
  .seq stepInit (.loop (.lt zero bRem) outerBody)

/-- Tick budget for one `(b, s)` inner iteration (including the `+ 2` loop-iteration overhead). -/
def jobTicks (pref r dSub1 prefLen qDir baseTagLen laneLen haloLen : ℕ)
    (wps : List (Option FreeWindowParams)) (recvWidths : List ℕ) : ℕ :=
  WriteLocalJobLane.ticks pref r dSub1 prefLen wps +
    CopyBits.ticks baseTagLen + CopyDelimitedBits.ticks laneLen +
    GatherHalo.ticks haloLen + GatherRecv.ticks qDir recvWidths + 130

/-- Arena words consumed by one `(b, s)` job (`pre + adm + recv`). -/
def jobArena (seg : Segments) : ℕ :=
  seg.pre.length + seg.adm.length + seg.recv.length

/-- Bounded `SegmentIssuer.Stored` invariant: record cells live in `[recsBase, recBound)`,
`claims`/`mid`/`post` live `< out0`, and `pre`/`adm`/`recv` live in `[arenaBase, arenaBound)`. -/
structure StoredBounded (w out0 recsBase recBound arenaBase arenaBound stride cell : ℕ)
    (mem : ℕ → ℕ) (s : Segments) : Prop where
  stored : Stored w mem stride cell s
  recLo : recsBase ≤ cell
  recHi : cell + 12 ≤ recBound
  preLo : arenaBase ≤ mem cell
  preHi : mem cell + s.pre.length ≤ arenaBound
  claimsHi : ∀ i : Fin s.claims.length, mem (cell + 2) + i.val * stride < out0
  midHi : mem (cell + 4) + s.mid.length ≤ out0
  admLo : arenaBase ≤ mem (cell + 6)
  admHi : mem (cell + 6) + s.adm.length ≤ arenaBound
  postHi : mem (cell + 8) + s.post.length ≤ out0
  recvLo : arenaBase ≤ mem (cell + 10)
  recvHi : mem (cell + 10) + s.recv.length ≤ arenaBound

/-- Preservation of `StoredBounded` whenever memory agrees on `< out0`, `[recsBase, recBound)`,
and `[arenaBase, arenaBound)` (and bounds can widen monotonically). -/
theorem StoredBounded.mono {w out0 recsBase recBound recBound' arenaBase arenaBound arenaBound'
    stride cell : ℕ} {mem₁ mem₂ : ℕ → ℕ} {s : Segments}
    (h : StoredBounded w out0 recsBase recBound arenaBase arenaBound stride cell mem₁ s)
    (hRecLe : recBound ≤ recBound') (hArLe : arenaBound ≤ arenaBound')
    (hOut : ∀ a, a < out0 → mem₂ a = mem₁ a)
    (hRec : ∀ a, recsBase ≤ a → a < recBound → mem₂ a = mem₁ a)
    (hAr : ∀ a, arenaBase ≤ a → a < arenaBound → mem₂ a = mem₁ a) :
    StoredBounded w out0 recsBase recBound' arenaBase arenaBound' stride cell mem₂ s := by
  have lo := h.recLo; have hi := h.recHi
  have inArena {start len : ℕ} (hl : arenaBase ≤ start) (hr : start + len ≤ arenaBound)
      (a : ℕ) (ha : start ≤ a) (hb : a < start + len) : mem₂ a = mem₁ a :=
    hAr a (hl.trans ha) (hb.trans_le hr)
  have bitsAt {slot : ℕ} {bs : List Bool} (hs : slot + 1 < 12)
      (hAt : BitsAt w mem₁ (cell + slot) bs)
      (hEq : ∀ a, mem₁ (cell + slot) ≤ a → a < mem₁ (cell + slot) + bs.length → mem₂ a = mem₁ a) :
      BitsAt w mem₂ (cell + slot) bs := by
    simp (disch := omega) only [BitsAt, hRec]
    exact ⟨hAt.1, hAt.2.1, memBits_congr hAt.2.2 hEq⟩
  have hCell {k : ℕ} (hk : k < 12) : mem₂ (cell + k) = mem₁ (cell + k) :=
    hRec _ (by omega) (by omega)
  refine ⟨⟨bitsAt (slot := 0) (by decide) h.stored.pre (inArena h.preLo h.preHi), ?_,
      bitsAt (slot := 4) (by decide) h.stored.mid (fun _ _ ha => hOut _ (ha.trans_le h.midHi)), ?_,
      bitsAt (slot := 8) (by decide) h.stored.post (fun _ _ ha => hOut _ (ha.trans_le h.postHi)),
      bitsAt (slot := 10) (by decide) h.stored.recv (inArena h.recvLo h.recvHi)⟩,
    lo, hi.trans hRecLe,
    by simpa only [Nat.add_zero] using hCell (k := 0) (by decide) ▸ h.preLo,
    by simpa only [Nat.add_zero] using (hCell (k := 0) (by decide) ▸ h.preHi).trans hArLe,
    hCell (k := 2) (by decide) ▸ h.claimsHi, hCell (k := 4) (by decide) ▸ h.midHi,
    hCell (k := 6) (by decide) ▸ h.admLo, (hCell (k := 6) (by decide) ▸ h.admHi).trans hArLe,
    hCell (k := 8) (by decide) ▸ h.postHi, hCell (k := 10) (by decide) ▸ h.recvLo,
    (hCell (k := 10) (by decide) ▸ h.recvHi).trans hArLe⟩
  · simp (disch := omega) only [WordsAt, hRec]
    exact ⟨h.stored.claims.1, h.stored.claims.2.1,
      fun i => (hOut _ (h.claimsHi i)).trans (h.stored.claims.2.2.1 i), h.stored.claims.2.2.2⟩
  · simp (disch := omega) only [WordsAt, hRec]
    exact ⟨h.stored.adm.1, h.stored.adm.2.1,
      fun i => (inArena h.admLo h.admHi _ (Nat.le_add_right ..) (by simp)).trans
        (h.stored.adm.2.2.1 i), h.stored.adm.2.2.2⟩

private abbrev OuterRegs (z : Data 48) (hdr0 bPtr bRemV twoPowV recCur idxV arCur : ℕ) : Prop :=
  z.regs hdrBase = hdr0 ∧ z.regs basePtr = bPtr ∧ z.regs bRem = bRemV ∧
  z.regs twoPowR = twoPowV ∧ z.regs curRec = recCur ∧ z.regs idxCur = idxV ∧
  z.regs arenaPtr = arCur ∧ z.regs zero = 0 ∧ z.regs one = 1

private abbrev MemFrame (gcfg : GatherCfg) (recLo arLo arHi : ℕ) (m₁ m₀ : ℕ → ℕ) : Prop :=
  (∀ a, a < gcfg.outFrame → m₁ a = m₀ a) ∧
  (∀ a, gcfg.recsBase ≤ a → a < recLo → m₁ a = m₀ a) ∧
  (∀ a, gcfg.arenaBase ≤ a → a < arLo → m₁ a = m₀ a) ∧
  (∀ a, arHi ≤ a → m₁ a = m₀ a)

private theorem MemFrame.refl {gcfg : GatherCfg} {r0 a0 b0 : ℕ} {m : ℕ → ℕ} :
    MemFrame gcfg r0 a0 b0 m m :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

private theorem MemFrame.trans {gcfg : GatherCfg} {r0 r1 a0 a1 b0 b1 : ℕ} {m₂ m₁ m₀ : ℕ → ℕ}
    (h₂ : MemFrame gcfg r1 a1 b1 m₂ m₁) (h₁ : MemFrame gcfg r0 a0 b0 m₁ m₀)
    (hr : r0 ≤ r1) (ha : a0 ≤ a1) (hb : b0 ≤ b1) :
    MemFrame gcfg r0 a0 b1 m₂ m₀ :=
  ⟨fun a h => (h₂.1 a h).trans (h₁.1 a h),
   fun a h1 h2 => (h₂.2.1 a h1 (h2.trans_le hr)).trans (h₁.2.1 a h1 h2),
   fun a h1 h2 => (h₂.2.2.1 a h1 (h2.trans_le ha)).trans (h₁.2.2.1 a h1 h2),
   fun a h => (h₂.2.2.2 a h).trans (h₁.2.2.2 a (hb.trans h))⟩

private theorem stepInit_exec {w hdr0 lamIdx baseTbl0 : ℕ} {gcfg : GatherCfg} (x : Data 48)
    (hHdr : x.regs hdrBase = hdr0) (hLam : x.regs basePtr = lamIdx)
    (hGcfg : ∀ i : Fin 23, x.mem (hdr0 + i.val) = gcfg.toList[i.val]!)
    (hLayout : x.mem (gcfg.layoutTblPtr + lamIdx) = baseTbl0)
    (hFitHdr : Fits w (hdr0 + 23)) (hFitLam : Fits w (gcfg.layoutTblPtr + lamIdx)) :
    ∃ z, ExecWithin w stepInit x z 20 ∧ z.mem = x.mem ∧
      OuterRegs z hdr0 baseTbl0 gcfg.outB gcfg.twoPowR gcfg.recsBase 0 gcfg.arenaBase := by
  wram_exec [stepInit, stepInit1, stepInit2, hHdr, hLam,
    show x.mem (hdr0 + 13) = gcfg.recsBase from hGcfg 13,
    show x.mem (hdr0 + 14) = gcfg.arenaBase from hGcfg 14,
    show x.mem (hdr0 + 15) = gcfg.layoutTblPtr from hGcfg 15, hLayout,
    show x.mem (hdr0 + 16) = gcfg.outB from hGcfg 16,
    show x.mem (hdr0 + 17) = gcfg.twoPowR from hGcfg 17]
  dsimp only [OuterRegs]
  wram_simp [hHdr]

/-- The `SegmentIssuer.Segments` record assembled by `LocalDirectoryGather` for `(b, s)`. -/
def jobSeg (gcfg : GatherCfg) (baseObj : LocalJobBase)
    (haloEntries : List (ℕ × ℕ × ℕ)) (recvEntries : List (ℕ × ℕ))
    (wps : List (Option FreeWindowParams)) (claims : List ℕ)
    (dirBits payBits : ℕ → List Bool) (mem : ℕ → ℕ) (s : BitString gcfg.rVal) : Segments :=
  let sNum := (BitString.equivFin gcfg.rVal s).val
  let lane : LocalJobLane := ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps⟩
  let haloWords := haloEntries.map fun e => mem (GatherHalo.address gcfg.cBBase sNum e)
  let recvBits := recvEntries.flatMap fun e =>
    dirBits (e.1 + (e.2 ^^^ sNum)) ++ payBits (e.1 + (e.2 ^^^ sNum))
  localJobSegments (baseObj, lane) claims haloWords recvBits

/-- Full read-only memory and layout specification for `LocalDirectoryGather.code` on a selected
layout `lamIdx` with base table `baseTbl0 = mem[gcfg.layoutTblPtr + lamIdx]`. -/
structure GatherSpec (w hdr0 baseTbl0 : ℕ) (gcfg : GatherCfg) (wcfg : WindowCfg)
    (argTbl gateTbl : List (ℕ × ℕ)) (prefBits : List Bool)
    (baseEntries : Fin gcfg.outB → BaseEntry)
    (baseObjs : Fin gcfg.outB → LocalJobBase)
    (seeds : Fin gcfg.outB → List (ℕ × ℕ))
    (haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ))
    (recvEntries : Fin gcfg.outB → List (ℕ × ℕ))
    (wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams))
    (claims : Fin gcfg.outB → BitString gcfg.rVal → List ℕ)
    (dirBits payBits : ℕ → List Bool) (wFn stFn : ℕ → ℕ)
    (mem : ℕ → ℕ) : Prop where
  twoPow : gcfg.twoPowR = 2 ^ gcfg.rVal
  gcfgMem : ∀ i : Fin 23, mem (hdr0 + i.val) = gcfg.toList[i.val]!
  baseMem : ∀ (b : Fin gcfg.outB) (i : Fin 7),
    mem (baseTbl0 + 7 * b.val + i.val) = (baseEntries b).toList[i.val]!
  baseTagLen : ∀ b : Fin gcfg.outB,
    (baseEntries b).baseTagLen =
      (tagged (Cslib.Encoding.delimit (eLocalJobBase (baseObjs b)))).length
  baseTagMem : ∀ b : Fin gcfg.outB,
    MemBits mem (baseEntries b).baseTagPtr
      (tagged (Cslib.Encoding.delimit (eLocalJobBase (baseObjs b))))
  midMem : MemBits mem gcfg.midPtr [true, false]
  postMem : MemBits mem gcfg.postPtr [true, false, false]
  wcfgMem : ∀ i : Fin 20, mem (gcfg.winCfgBase + i.val) = wcfg.toList[i.val]!
  twoPowD : wcfg.twoPowDSub1 = 2 ^ wcfg.dSub1
  nPos : 0 < wcfg.nVal
  argLen : argTbl.length = wcfg.dSub1
  gateLen : gateTbl.length = wcfg.dSub1
  argMem : ∀ i : Fin argTbl.length,
    mem (wcfg.argTblPtr + 2 * i.val) = argTbl[i.val].1 ∧
    mem (wcfg.argTblPtr + 2 * i.val + 1) = argTbl[i.val].2
  gateMem : ∀ i : Fin gateTbl.length,
    mem (wcfg.gateTblPtr + 2 * i.val) = gateTbl[i.val].1 ∧
    mem (wcfg.gateTblPtr + 2 * i.val + 1) = gateTbl[i.val].2
  prefLen : wcfg.winConstLen = prefBits.length
  prefMem : MemBits mem wcfg.winConstPtr prefBits
  seedsLen : ∀ b s, (seeds b).length = (wps b s).length
  seedCnt : ∀ b s, (wps b s).length = (baseEntries b).seedCount
  seedsMem : ∀ b (i : Fin (seeds b).length),
    mem ((baseEntries b).seedTblPtr + 2 * i.val) = (seeds b)[i.val]!.1 ∧
    mem ((baseEntries b).seedTblPtr + 2 * i.val + 1) = (seeds b)[i.val]!.2
  seedsSpec : ∀ b s (i : Fin (wps b s).length),
    WriteLocalJobLane.SeedSpec w gcfg.winCfgBase gcfg.outFrame gcfg.inputBase gcfg.winBuf
      wcfg argTbl gateTbl prefBits (BitString.equivFin gcfg.rVal s).val gcfg.prefZeros
      mem (seeds b)[i.val]!.1 (seeds b)[i.val]!.2 (wps b s)[i.val]
  claimsSpan : ∀ b s, (claims b s).length * (gcfg.outB * gcfg.twoPowR) = gcfg.claimsSpan
  claimsMem : ∀ b s (i : Fin (claims b s).length),
    mem (gcfg.cABase + (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val) +
      i.val * (gcfg.outB * gcfg.twoPowR)) = (claims b s)[i.val]
  claimsFit : ∀ b s (i : Fin (claims b s).length), Fits w (claims b s)[i.val]
  haloLen : ∀ b, (haloEntries b).length = (baseEntries b).haloLen
  haloMem : ∀ b (i : Fin (haloEntries b).length),
    let (offset, mask, stride) := (haloEntries b)[i.val]
    mem ((baseEntries b).haloTblPtr + 3 * i.val) = offset ∧
    mem ((baseEntries b).haloTblPtr + 3 * i.val + 1) = mask ∧
    mem ((baseEntries b).haloTblPtr + 3 * i.val + 2) = stride
  haloValFit : ∀ b s, ∀ e ∈ haloEntries b,
    Fits w (mem (GatherHalo.address gcfg.cBBase (BitString.equivFin gcfg.rVal s).val e))
  recvLen : ∀ b, (recvEntries b).length = gcfg.recvCount
  recvMem : ∀ b (i : Fin (recvEntries b).length),
    mem ((baseEntries b).recvTblPtr + 2 * i.val) = (recvEntries b)[i.val].1 ∧
    mem ((baseEntries b).recvTblPtr + 2 * i.val + 1) = (recvEntries b)[i.val].2
  dirLen : ∀ b s, ∀ e ∈ recvEntries b,
    (dirBits (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))).length = gcfg.qDir
  payLen : ∀ b s, ∀ e ∈ recvEntries b,
    (payBits (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))).length =
      wFn (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))
  dirMem : ∀ b s, ∀ e ∈ recvEntries b,
    MemBits mem (gcfg.dirBase + (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)) * gcfg.qDir)
      (dirBits (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)))
  payMem : ∀ b s, ∀ e ∈ recvEntries b,
    MemBits mem (gcfg.payBase + stFn (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)))
      (payBits (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)))
  wMem : ∀ b s, ∀ e ∈ recvEntries b,
    mem (gcfg.widthArr + (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))) =
      wFn (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))
  stMem : ∀ b s, ∀ e ∈ recvEntries b,
    mem (gcfg.startArr + (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))) =
      stFn (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))
  belowHdr : hdr0 + 23 ≤ gcfg.outFrame
  belowBaseTbl : baseTbl0 + 7 * gcfg.outB ≤ gcfg.outFrame
  belowBaseTag : ∀ b, (baseEntries b).baseTagPtr + (baseEntries b).baseTagLen ≤ gcfg.outFrame
  belowSeeds : ∀ b, (baseEntries b).seedTblPtr + 2 * (seeds b).length ≤ gcfg.outFrame
  belowHalo : ∀ b, (baseEntries b).haloTblPtr + 3 * (haloEntries b).length ≤ gcfg.outFrame
  belowRecv : ∀ b, (baseEntries b).recvTblPtr + 2 * (recvEntries b).length ≤ gcfg.outFrame
  belowWcfg : gcfg.winCfgBase + 20 ≤ gcfg.outFrame
  belowArg : wcfg.argTblPtr + 2 * argTbl.length ≤ gcfg.outFrame
  belowGate : wcfg.gateTblPtr + 2 * gateTbl.length ≤ gcfg.outFrame
  belowPref : wcfg.winConstPtr + prefBits.length ≤ gcfg.outFrame
  belowMid : gcfg.midPtr + 2 ≤ gcfg.outFrame
  belowPost : gcfg.postPtr + 3 ≤ gcfg.outFrame
  belowClaims : ∀ b s (i : Fin (claims b s).length),
    gcfg.cABase + (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val) +
      i.val * (gcfg.outB * gcfg.twoPowR) < gcfg.outFrame
  belowCB : ∀ b s, ∀ e ∈ haloEntries b,
    GatherHalo.address gcfg.cBBase (BitString.equivFin gcfg.rVal s).val e < gcfg.outFrame
  belowDir : ∀ b s, ∀ e ∈ recvEntries b,
    gcfg.dirBase + (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)) * gcfg.qDir +
      gcfg.qDir ≤ gcfg.outFrame
  belowPay : ∀ b s, ∀ e ∈ recvEntries b,
    gcfg.payBase + stFn (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)) +
      wFn (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)) ≤ gcfg.outFrame
  belowArr : ∀ b s, ∀ e ∈ recvEntries b,
    gcfg.widthArr + (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)) < gcfg.outFrame ∧
    gcfg.startArr + (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)) < gcfg.outFrame
  outWin : gcfg.outFrame + 8 ≤ gcfg.winBuf
  winLane0 : gcfg.winBuf ≤ gcfg.laneBuf
  laneRecs0 : gcfg.laneBuf ≤ gcfg.recsBase
  winCap : ∀ b s win, some win ∈ wps b s →
    gcfg.winBuf + (eFreeWindowParamsBin win).length ≤ gcfg.laneBuf
  laneRecs : ∀ b s,
    gcfg.laneBuf +
      (eLocalJobLane ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩).length ≤
      gcfg.recsBase
  recsAr : gcfg.recsBase + 12 * (gcfg.outB * gcfg.twoPowR) ≤ gcfg.arenaBase
  fitN : Fits w wcfg.nVal
  fitTwoPow : Fits w gcfg.twoPowR
  fitJ : Fits w (gcfg.outB * gcfg.twoPowR)
  fitClaimsEnd : ∀ (b : Fin gcfg.outB) (s : BitString gcfg.rVal),
    Fits w (gcfg.cABase + (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val) +
      gcfg.claimsSpan)
  fitXor : ∀ b s, ∀ e ∈ haloEntries b,
    let (_, mask, _) := e
    Fits w (mask ^^^ (BitString.equivFin gcfg.rVal s).val)
  fitArc : ∀ b s, ∀ e ∈ recvEntries b,
    Fits w (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))

/-- A lane is a valid offset in its row. Its twelve record words are before the arena. -/
private theorem record_bounds {c : GatherCfg} (twoPow : c.twoPowR = 2 ^ c.rVal)
    (recsAr : c.recsBase + 12 * (c.outB * c.twoPowR) ≤ c.arenaBase)
    (b : Fin c.outB) (s : BitString c.rVal) :
    let k := (BitString.equivFin c.rVal s).val
    let i := b.val * c.twoPowR + k
    k < c.twoPowR ∧ i < c.outB * c.twoPowR ∧ c.recsBase + 12 * i + 12 ≤ c.arenaBase := by
  intro k i
  have hk : k < c.twoPowR := by rw [twoPow]; exact (BitString.equivFin c.rVal s).isLt
  have hi : i < c.outB * c.twoPowR := by
    have h := Nat.mul_le_mul_right c.twoPowR b.isLt; rw [Nat.succ_mul] at h; omega
  exact ⟨hk, hi, by omega⟩

variable {w hdr0 lamIdx baseTbl0 : ℕ}
  {gcfg : GatherCfg} {wcfg : WindowCfg}
  {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool}
  {baseEntries : Fin gcfg.outB → BaseEntry}
  {baseObjs : Fin gcfg.outB → LocalJobBase}
  {seeds : Fin gcfg.outB → List (ℕ × ℕ)}
  {haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ)}
  {recvEntries : Fin gcfg.outB → List (ℕ × ℕ)}
  {wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams)}
  {claims : Fin gcfg.outB → BitString gcfg.rVal → List ℕ}
  {dirBits payBits : ℕ → List Bool} {wFn stFn : ℕ → ℕ}

private abbrev jobIdx (gcfg : GatherCfg) (b : Fin gcfg.outB) (s : BitString gcfg.rVal) : ℕ :=
  b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val

private abbrev jobRec (gcfg : GatherCfg) (b : Fin gcfg.outB) (s : BitString gcfg.rVal) : ℕ :=
  gcfg.recsBase + 12 * jobIdx gcfg b s

private abbrev jobLane (gcfg : GatherCfg) (wps : List (Option FreeWindowParams))
    (s : BitString gcfg.rVal) : LocalJobLane :=
  ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps⟩

private abbrev jobRecvBits (gcfg : GatherCfg) (recv : List (ℕ × ℕ))
    (dirBits payBits : ℕ → List Bool) (s : BitString gcfg.rVal) : List Bool :=
  recv.flatMap fun e =>
    let a := e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val)
    dirBits a ++ payBits a

section GatherSteps

variable {mem0 : ℕ → ℕ}
  (spec : GatherSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
    seeds haloEntries recvEntries wps claims dirBits payBits wFn stFn mem0)

include spec

private theorem outFrame_le_recs : gcfg.outFrame + 8 ≤ gcfg.recsBase :=
  spec.outWin.trans (spec.winLane0.trans spec.laneRecs0)

private theorem outFrame_le_arena : gcfg.outFrame + 8 ≤ gcfg.arenaBase :=
  (outFrame_le_recs spec).trans ((Nat.le_add_right ..).trans spec.recsAr)

private theorem belowBase (b : Fin gcfg.outB) : baseTbl0 + 7 * b.val + 7 ≤ gcfg.outFrame := by
  have := spec.belowBaseTbl
  have := b.isLt
  omega

private theorem readGcfg {mem : ℕ → ℕ} (hBel : ∀ a, a < gcfg.outFrame → mem a = mem0 a)
    (k v : ℕ) (hk : k < 23 := by decide) (hv : gcfg.toList[k]! = v := by rfl) :
    mem (hdr0 + k) = v :=
  hv ▸ readTable_of_agree spec.gcfgMem spec.belowHdr hBel ⟨k, hk⟩

private theorem readBase {mem : ℕ → ℕ} (hBel : ∀ a, a < gcfg.outFrame → mem a = mem0 a)
    (b : Fin gcfg.outB) (k v : ℕ) (hk : k < 7 := by decide)
    (hv : (baseEntries b).toList[k]! = v := by rfl) :
    mem (baseTbl0 + 7 * b.val + k) = v :=
  hv ▸ readTable_of_agree (spec.baseMem b) (belowBase spec b) hBel ⟨k, hk⟩

private theorem stepFits {n : ℕ} (b : Fin gcfg.outB) (hn : gcfg.outFrame ≤ n) (hFit : Fits w n) :
    Fits w gcfg.outFrame ∧ Fits w (hdr0 + 23) ∧ Fits w (baseTbl0 + 7 * b.val + 7) ∧ Fits w 2 :=
  have hOut := hFit.of_le hn
  have hHdr := hOut.of_le spec.belowHdr
  ⟨hOut, hHdr, hOut.of_le (belowBase spec b), hHdr.of_le (by omega)⟩

private theorem stepEmitLane_exec (b : Fin gcfg.outB) (s : BitString gcfg.rVal) (z : Data 48)
    (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = baseTbl0 + 7 * b.val)
    (hS : z.regs sCur = (BitString.equivFin gcfg.rVal s).val)
    (hBel : ∀ a, a < gcfg.outFrame → z.mem a = mem0 a)
    (hFitLaneBuf : Fits w (gcfg.laneBuf + (eLocalJobLane (jobLane gcfg (wps b s) s)).length)) :
    let lane := jobLane gcfg (wps b s) s
    ∃ y, ExecWithin w stepEmitLane z y
        (WriteLocalJobLane.ticks gcfg.prefZeros gcfg.rVal wcfg.dSub1 prefBits.length (wps b s) +
          28) ∧
      y.regs c9 = gcfg.laneBuf + (eLocalJobLane lane).length ∧
      MemBits y.mem gcfg.laneBuf (eLocalJobLane lane) ∧
      (∀ a, a < gcfg.outFrame ∨ gcfg.laneBuf + (eLocalJobLane lane).length ≤ a →
        y.mem a = z.mem a) := by
  have hOutLane := spec.outWin.trans spec.winLane0
  have hBe3 : z.mem (baseTbl0 + 7 * b.val + 3) = (wps b s).length :=
    (readBase spec hBel b 3 (baseEntries b).seedCount).trans (spec.seedCnt b s).symm
  have hBelowSeeds : (baseEntries b).seedTblPtr + 2 * (wps b s).length ≤ gcfg.outFrame :=
    spec.seedsLen b s ▸ spec.belowSeeds b
  obtain ⟨hFitOut, hFitHdr, hFitBase, hFit2⟩ := stepFits spec b (by omega) hFitLaneBuf
  have hSeedsMem (i : Fin (wps b s).length) :
      z.mem ((baseEntries b).seedTblPtr + 2 * i.val) = (seeds b)[i.val]!.1 ∧
      z.mem ((baseEntries b).seedTblPtr + 2 * i.val + 1) = (seeds b)[i.val]!.2 := by
    have hm := spec.seedsMem b ⟨i.val, (spec.seedsLen b s).symm ▸ i.isLt⟩
    have hi := i.isLt
    exact ⟨(hBel _ (by omega)).trans hm.1, (hBel _ (by omega)).trans hm.2⟩
  unfold stepEmitLane
  wram_exec [prepLane1, prepLane2, hH, hB, hS, readGcfg spec hBel 6 gcfg.inputBase,
    readGcfg spec hBel 7 gcfg.winCfgBase, readGcfg spec hBel 8 gcfg.outFrame,
    readGcfg spec hBel 9 gcfg.winBuf, readGcfg spec hBel 10 gcfg.laneBuf,
    readGcfg spec hBel 18 gcfg.rVal, readGcfg spec hBel 19 gcfg.prefZeros,
    readBase spec hBel b 2 (baseEntries b).seedTblPtr, hBe3]
  wram_call (WriteLocalJobLane.exec (cfg0 := gcfg.winCfgBase) (out0 := gcfg.outFrame)
    (inp0 := gcfg.inputBase) (tbl0 := (baseEntries b).seedTblPtr) (pref := gcfg.prefZeros)
    (winBuf0 := gcfg.winBuf) (dst0 := gcfg.laneBuf) (cfg := wcfg)
    (argTbl := argTbl) (gateTbl := gateTbl) (prefBits := prefBits) (s := s)
    (seeds := seeds b) (wps := wps b s)) renamed
    [spec.seedsLen b s, hSeedsMem, fun i => (spec.seedsSpec b s i).of_agree hBel,
      readTable_of_agree spec.wcfgMem spec.belowWcfg hBel, spec.twoPowD, spec.nPos, spec.argLen,
      spec.gateLen, readPair_of_agree spec.argMem spec.belowArg hBel,
      readPair_of_agree spec.gateMem spec.belowGate hBel, spec.prefLen,
      memBits_congr spec.prefMem fun a _ ha => hBel a (by have := spec.belowPref; omega),
      hBelowSeeds, spec.belowWcfg, spec.belowArg, spec.belowGate, spec.belowPref, spec.outWin,
      spec.winLane0, spec.winCap b s,
      spec.fitTwoPow.of_le (record_bounds spec.twoPow spec.recsAr b s).1.le,
      hFitOut.of_le hBelowSeeds, spec.fitN, hFitOut.of_le spec.belowPref, hFit2,
      hFitLaneBuf] with y ⟨⟨hd, bits, frame⟩, _⟩
  exact ⟨le_rfl, hd, bits, frame⟩

private theorem stepCopyPre_exec {arCur : ℕ} (b : Fin gcfg.outB) (s : BitString gcfg.rVal)
    (z3 : Data 48) (hH3 : z3.regs hdrBase = hdr0) (hB3 : z3.regs basePtr = baseTbl0 + 7 * b.val)
    (hA3 : z3.regs arenaPtr = arCur) (hO3 : z3.regs one = 1)
    (hc9_3 : z3.regs c9 = gcfg.laneBuf + (eLocalJobLane (jobLane gcfg (wps b s) s)).length)
    (hLaneMem : MemBits z3.mem gcfg.laneBuf (eLocalJobLane (jobLane gcfg (wps b s) s)))
    (hArGe : gcfg.arenaBase ≤ arCur) (hBel : ∀ a, a < gcfg.outFrame → z3.mem a = mem0 a)
    (hFitAr : Fits w (arCur +
      (Cslib.Encoding.delimit (eLocalJobStatic (baseObjs b, jobLane gcfg (wps b s) s))).length)) :
    let lane := jobLane gcfg (wps b s) s
    let preBits := Cslib.Encoding.delimit (eLocalJobStatic (baseObjs b, lane))
    ∃ y, ExecWithin w stepCopyPre z3 y
        (CopyBits.ticks (baseEntries b).baseTagLen +
          CopyDelimitedBits.ticks (eLocalJobLane lane).length + 13) ∧
      y.regs t0 = arCur ∧ y.regs c1 = arCur + preBits.length ∧
      MemBits y.mem arCur preBits ∧
      (∀ a, a < arCur ∨ arCur + preBits.length ≤ a → y.mem a = z3.mem a) := by
  dsimp only [jobLane] at *
  set lane : LocalJobLane := ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩
  have hBaseTagLen := spec.baseTagLen b
  rw [delimit_eLocalJobStatic, List.length_append, ← hBaseTagLen, ← Nat.add_assoc] at hFitAr ⊢
  rw [length_delimit] at hFitAr
  have hOutAr := outFrame_le_arena spec
  have hG10 := readGcfg spec hBel 10 gcfg.laneBuf
  obtain ⟨hFitOut, hFitHdr, hFitBase, hFit2⟩ := stepFits spec b (by omega) hFitAr
  have hFit1 : Fits w 1 := hFit2.of_le (by decide)
  have hFitBaseTag := hFitOut.of_le (spec.belowBaseTag b)
  have hLaneAr : gcfg.laneBuf + (eLocalJobLane lane).length ≤ arCur :=
    (spec.laneRecs b s).trans ((Nat.le_add_right ..).trans (spec.recsAr.trans hArGe))
  have hFitLaneBuf : Fits w (gcfg.laneBuf + (eLocalJobLane lane).length) := hFitAr.of_le (by omega)
  have hFitL := hFitLaneBuf.of_le (Nat.le_add_left ..)
  have hB0 : z3.mem (baseTbl0 + 7 * b.val) = (baseEntries b).baseTagPtr := by
    simpa using readBase spec hBel b 0 (baseEntries b).baseTagPtr
  unfold stepCopyPre
  wram_exec [prepCopyBase, hH3, hB3, hA3, hO3, hc9_3, hG10, hB0,
    readBase spec hBel b 1 (baseEntries b).baseTagLen]
  wram_call (CopyBits.exec_dst (baseEntries b).baseTagPtr arCur (baseEntries b).baseTagLen
    (hDisj := Or.inl (by have := spec.belowBaseTag b; omega)))
    renamed with y ⟨⟨hd, copied, hFr⟩, regs⟩
  have header : y.mem (hdr0 + 10) = gcfg.laneBuf :=
    (hFr _ (Or.inl (by have := spec.belowHdr; omega))).trans hG10
  have laneBits := memBits_congr hLaneMem fun a _ ha => hFr a (Or.inl (by omega))
  wram_exec * [prepCopyLane, header]
  wram_call (CopyDelimitedBits.exec gcfg.laneBuf (arCur + (baseEntries b).baseTagLen)
    (eLocalJobLane lane) (hDisj := Or.inl (hLaneAr.trans (Nat.le_add_right ..))))
    renamed with z ⟨⟨hd', bits, frame⟩, regs'⟩
  refine ⟨by omega, ?_⟩
  wram_simp *
  refine ⟨memBits_append (fun i => ?_) (by rw [← hBaseTagLen]; exact bits),
    fun a ha => (frame a (by omega)).trans (hFr a (by omega))⟩
  have hi : i.val < (baseEntries b).baseTagLen := by rw [hBaseTagLen]; exact i.isLt
  exact (frame _ (Or.inl (by omega))).trans ((copied i.val hi).trans
    ((hBel _ (by have := spec.belowBaseTag b; omega)).trans (spec.baseTagMem b i)))

private theorem stepEmitPreRec_exec {arCur arEnd : ℕ} (b : Fin gcfg.outB)
    (s : BitString gcfg.rVal) (z : Data 48)
    (hH : z.regs hdrBase = hdr0) (hCR : z.regs curRec = jobRec gcfg b s)
    (hI : z.regs idxCur = jobIdx gcfg b s) (hO : z.regs one = 1)
    (ht0 : z.regs t0 = arCur) (hc1 : z.regs c1 = arEnd)
    (hBel : ∀ a, a < gcfg.outFrame → z.mem a = mem0 a)
    (hFitRec : Fits w (jobRec gcfg b s + 12)) :
    let idx := jobIdx gcfg b s; let recCur := jobRec gcfg b s
    ∃ y, ExecWithin w stepEmitPreRec z y 34 ∧ y.regs arenaPtr = arEnd ∧
      y.mem recCur = arCur ∧ y.mem (recCur + 1) = arEnd ∧
      y.mem (recCur + 2) = gcfg.cABase + idx ∧
      y.mem (recCur + 3) = gcfg.cABase + idx + gcfg.claimsSpan ∧
      y.mem (recCur + 4) = gcfg.midPtr ∧ y.mem (recCur + 5) = gcfg.midPtr + 2 ∧
      y.mem (recCur + 8) = gcfg.postPtr ∧ y.mem (recCur + 9) = gcfg.postPtr + 3 ∧
      ∀ a, a < recCur ∨ a = recCur + 6 ∨ a = recCur + 7 ∨ recCur + 10 ≤ a →
        y.mem a = z.mem a := by
  dsimp only [jobRec, jobIdx] at *
  have hOutRec := outFrame_le_recs spec
  obtain ⟨hFitOut, hFitHdr, _, _⟩ := stepFits spec b (by omega) hFitRec
  have hFitMid := hFitOut.of_le spec.belowMid
  have hFitPost := hFitOut.of_le spec.belowPost
  have hFitClaims := spec.fitClaimsEnd b s
  have hBelowHdr : hdr0 + 23 ≤ gcfg.recsBase + 12 * (b.val * gcfg.twoPowR +
    (BitString.equivFin gcfg.rVal s).val) := by have := spec.belowHdr; omega
  have hG0 : z.mem hdr0 = gcfg.cABase := by simpa using readGcfg spec hBel 0 gcfg.cABase
  wram_exec [stepEmitPreRec, storePreClaims, storeMid, storePost, hH, hCR, hI, hO, ht0, hc1,
    hG0, readGcfg spec hBel 11 gcfg.midPtr, readGcfg spec hBel 12 gcfg.postPtr,
    readGcfg spec hBel 22 gcfg.claimsSpan]
  wram_simp *
  intro a ha
  wram_simp

private theorem stepEmitHalo_exec {arCur : ℕ} (b : Fin gcfg.outB) (s : BitString gcfg.rVal)
    (z : Data 48) (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = baseTbl0 + 7 * b.val)
    (hCR : z.regs curRec = jobRec gcfg b s) (hA : z.regs arenaPtr = arCur)
    (hO : z.regs one = 1) (hS : z.regs sCur = (BitString.equivFin gcfg.rVal s).val)
    (hArGe : gcfg.arenaBase ≤ arCur) (hBel : ∀ a, a < gcfg.outFrame → z.mem a = mem0 a)
    (hFitAr : Fits w (arCur + (haloEntries b).length)) :
    let sNum := (BitString.equivFin gcfg.rVal s).val; let recCur := jobRec gcfg b s
    ∃ y, ExecWithin w stepEmitHalo z y (GatherHalo.ticks (haloEntries b).length + 17) ∧
      y.regs arenaPtr = arCur + (haloEntries b).length ∧
      y.mem (recCur + 6) = arCur ∧ y.mem (recCur + 7) = arCur + (haloEntries b).length ∧
      (∀ i : Fin (haloEntries b).length,
        y.mem (arCur + i.val) =
          mem0 (GatherHalo.address gcfg.cBBase sNum (haloEntries b)[i.val])) ∧
      (∀ a, a ≠ recCur + 6 → a ≠ recCur + 7 →
        (a < arCur ∨ arCur + (haloEntries b).length ≤ a) → y.mem a = z.mem a) := by
  dsimp only [jobRec, jobIdx] at *
  have hOutAr := outFrame_le_arena spec
  have hRecAr := (record_bounds spec.twoPow spec.recsAr b s).2.2
  have hBe5 : z.mem (baseTbl0 + 7 * b.val + 5) = (haloEntries b).length :=
    (readBase spec hBel b 5 (baseEntries b).haloLen).trans (spec.haloLen b).symm
  have hOutLe : gcfg.outFrame ≤ arCur := by omega
  obtain ⟨hFitOut, hFitHdr, hFitBase, hFit2⟩ := stepFits spec b (by omega) hFitAr
  have hFitRec : Fits w (gcfg.recsBase + 12 * (b.val * gcfg.twoPowR +
    (BitString.equivFin gcfg.rVal s).val) + 12) := hFitAr.of_le (by omega)
  have hFit1 : Fits w 1 := hFit2.of_le (by decide)
  unfold stepEmitHalo
  wram_exec [prepHalo, hH, hB, hS, hA, hO, readGcfg spec hBel 1 gcfg.cBBase,
    readBase spec hBel b 4 (baseEntries b).haloTblPtr, hBe5]
  wram_call (GatherHalo.exec (baseEntries b).haloTblPtr gcfg.cBBase
    (BitString.equivFin gcfg.rVal s).val arCur (haloEntries b)
    (hDisjTbl := Or.inl ((spec.belowHalo b).trans hOutLe))
    (hDisjCB := fun e he => Or.inl ((spec.belowCB b s e he).trans_le hOutLe)))
    renamed [fun i : Fin (haloEntries b).length =>
        let hm := spec.haloMem b i; have hi := i.isLt; have := spec.belowHalo b
        And.intro ((hBel _ (by omega)).trans hm.1)
          (And.intro ((hBel _ (by omega)).trans hm.2.1) ((hBel _ (by omega)).trans hm.2.2)),
      hFitOut.of_le (spec.belowHalo b), hFitAr, spec.fitXor b s,
      fun e he => hFitOut.of_le (spec.belowCB b s e he).le, hFit1]
    with y ⟨⟨hd, out, frame⟩, regs⟩
  wram_exec * [storeHalo, hd]
  wram_simp *
  exact ⟨fun i => by
    wram_simp [out i, hBel _ (spec.belowCB b s _ (List.getElem_mem i.isLt))],
    fun a h6 h7 ha => by wram_simp [frame a ha]⟩

private theorem stepEmitRecv_exec {arCur : ℕ} (b : Fin gcfg.outB) (s : BitString gcfg.rVal)
    (z : Data 48) (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = baseTbl0 + 7 * b.val)
    (hCR : z.regs curRec = jobRec gcfg b s) (hI : z.regs idxCur = jobIdx gcfg b s)
    (hA : z.regs arenaPtr = arCur) (hO : z.regs one = 1)
    (hS : z.regs sCur = (BitString.equivFin gcfg.rVal s).val)
    (hArGe : gcfg.arenaBase ≤ arCur) (hBel : ∀ a, a < gcfg.outFrame → z.mem a = mem0 a)
    (hFitAr : Fits w (arCur + (jobRecvBits gcfg (recvEntries b) dirBits payBits s).length)) :
    let sNum := (BitString.equivFin gcfg.rVal s).val; let idx := jobIdx gcfg b s
    let recCur := jobRec gcfg b s
    let outBits := jobRecvBits gcfg (recvEntries b) dirBits payBits s
    let ws := (recvEntries b).map fun e => wFn (e.1 + (e.2 ^^^ sNum))
    ∃ y, ExecWithin w stepEmitRecv z y (GatherRecv.ticks gcfg.qDir ws + 34) ∧
      y.regs sCur = sNum + 1 ∧ y.regs curRec = gcfg.recsBase + 12 * (idx + 1) ∧
      y.regs idxCur = idx + 1 ∧ y.regs arenaPtr = arCur + outBits.length ∧
      y.mem (recCur + 10) = arCur ∧ y.mem (recCur + 11) = arCur + outBits.length ∧
      MemBits y.mem arCur outBits ∧
      (∀ a, a ≠ recCur + 10 → a ≠ recCur + 11 →
        (a < arCur ∨ arCur + outBits.length ≤ a) → y.mem a = z.mem a) := by
  dsimp only [jobRec, jobIdx] at *
  obtain ⟨hsLt, hIdxLt, hRecAr⟩ := record_bounds spec.twoPow spec.recsAr b s
  have hOutAr := outFrame_le_arena spec
  have hGcfg21 : z.mem (hdr0 + 21) = (recvEntries b).length :=
    (readGcfg spec hBel 21 gcfg.recvCount).trans (spec.recvLen b).symm
  have hOutLe : gcfg.outFrame ≤ arCur := by omega
  obtain ⟨hFitOut, hFitHdr, hFitBase, hFit2⟩ := stepFits spec b (by omega) hFitAr
  have hFitRec : Fits w (gcfg.recsBase + 12 * (b.val * gcfg.twoPowR +
    (BitString.equivFin gcfg.rVal s).val) + 12) := hFitAr.of_le (by omega)
  have hFitIdx := spec.fitJ.of_le hIdxLt
  have hFitS := spec.fitTwoPow.of_le hsLt
  have hFit1 : Fits w 1 := hFit2.of_le (by decide)
  unfold stepEmitRecv
  wram_exec [prepRecv1, prepRecv2, hH, hB, hS, hA, readGcfg spec hBel 2 gcfg.dirBase,
    readGcfg spec hBel 3 gcfg.payBase, readGcfg spec hBel 4 gcfg.widthArr,
    readGcfg spec hBel 5 gcfg.startArr, readGcfg spec hBel 20 gcfg.qDir, hGcfg21,
    readBase spec hBel b 6 (baseEntries b).recvTblPtr]
  wram_call (GatherRecv.exec (baseEntries b).recvTblPtr gcfg.dirBase gcfg.payBase gcfg.widthArr
    gcfg.startArr gcfg.qDir (BitString.equivFin gcfg.rVal s).val arCur (recvEntries b) dirBits
    payBits wFn stFn) renamed
    [readPair_of_agree (spec.recvMem b) (spec.belowRecv b) hBel, spec.dirLen b s, spec.payLen b s,
      fun e he => memBits_congr (spec.dirMem b s e he) fun a _ ha =>
        hBel a (by rw [spec.dirLen b s e he] at ha; exact ha.trans_le (spec.belowDir b s e he)),
      fun e he => memBits_congr (spec.payMem b s e he) fun a _ ha =>
        hBel a (by rw [spec.payLen b s e he] at ha; exact ha.trans_le (spec.belowPay b s e he)),
      fun e he => (hBel _ (spec.belowArr b s e he).1).trans (spec.wMem b s e he),
      fun e he => (hBel _ (spec.belowArr b s e he).2).trans (spec.stMem b s e he),
      hFitOut.of_le (spec.belowRecv b), fun e he => hFitOut.of_le (spec.belowDir b s e he),
      fun e he => hFitOut.of_le (spec.belowPay b s e he),
      fun e he => And.intro (hFitOut.of_le (spec.belowArr b s e he).1.le)
        (hFitOut.of_le (spec.belowArr b s e he).2.le),
      spec.fitArc b s, hFitAr, hFit1, (spec.belowRecv b).trans hOutLe,
      fun e he => (spec.belowDir b s e he).trans hOutLe,
      fun e he => (spec.belowPay b s e he).trans hOutLe,
      fun e he => And.intro ((spec.belowArr b s e he).1.trans_le hOutLe)
        ((spec.belowArr b s e he).2.trans_le hOutLe)]
    with y ⟨⟨hd, bits, frame⟩, regs⟩
  wram_exec * [storeRecvAdvance, hd]
  wram_simp *
  set recCur := gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val)
  refine ⟨by omega, fun i => ?_, fun a h10 h11 ha => by wram_simp [frame a ha]⟩
  simp only [Function.update_of_ne (by omega : arCur + i.val ≠ recCur + 11),
    Function.update_of_ne (by omega : arCur + i.val ≠ recCur + 10)]
  exact bits i

private theorem mkStoredBounded {arCur : ℕ} {mem : ℕ → ℕ}
    (b : Fin gcfg.outB) (s : BitString gcfg.rVal)
    (hArGe : gcfg.arenaBase ≤ arCur) (hBely : ∀ a, a < gcfg.outFrame → mem a = mem0 a)
    (hFitEnd : Fits w (arCur + jobArena (jobSeg gcfg (baseObjs b) (haloEntries b)
      (recvEntries b) (wps b s) (claims b s) dirBits payBits mem0 s)))
    (hy : let recCur := jobRec gcfg b s; let idx := jobIdx gcfg b s
      let preBits := Cslib.Encoding.delimit (eLocalJobStatic (baseObjs b, jobLane gcfg (wps b s) s))
      let recvBits := jobRecvBits gcfg (recvEntries b) dirBits payBits s
      mem recCur = arCur ∧ mem (recCur + 1) = arCur + preBits.length ∧
      mem (recCur + 2) = gcfg.cABase + idx ∧
      mem (recCur + 3) = gcfg.cABase + idx + gcfg.claimsSpan ∧
      mem (recCur + 4) = gcfg.midPtr ∧ mem (recCur + 5) = gcfg.midPtr + 2 ∧
      mem (recCur + 6) = arCur + preBits.length ∧
      mem (recCur + 7) = arCur + preBits.length + (haloEntries b).length ∧
      mem (recCur + 8) = gcfg.postPtr ∧ mem (recCur + 9) = gcfg.postPtr + 3 ∧
      mem (recCur + 10) = arCur + preBits.length + (haloEntries b).length ∧
      mem (recCur + 11) = arCur + preBits.length + (haloEntries b).length + recvBits.length ∧
      MemBits mem arCur preBits ∧
      (∀ i : Fin (haloEntries b).length, mem (arCur + preBits.length + i.val) =
        mem0 (GatherHalo.address gcfg.cBBase (BitString.equivFin gcfg.rVal s).val
          (haloEntries b)[i.val])) ∧
      MemBits mem (arCur + preBits.length + (haloEntries b).length) recvBits) :
    let idx := jobIdx gcfg b s
    let seg := jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s) (claims b s)
      dirBits payBits mem0 s
    StoredBounded w gcfg.outFrame gcfg.recsBase (gcfg.recsBase + 12 * (idx + 1)) gcfg.arenaBase
      (arCur + jobArena seg) (gcfg.outB * gcfg.twoPowR) (jobRec gcfg b s) mem seg := by
  obtain ⟨hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10, hy11,
    hPreBits, hHaloOut, hRecvBits⟩ := hy
  dsimp only [jobRec, jobIdx] at *
  set preBits := Cslib.Encoding.delimit (eLocalJobStatic (baseObjs b, jobLane gcfg (wps b s) s))
  set recvBits := jobRecvBits gcfg (recvEntries b) dirBits payBits s
  set seg := jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s) (claims b s)
    dirBits payBits mem0 s
  have hPreLen : seg.pre.length = preBits.length := rfl
  have hHaloLen : seg.adm.length = (haloEntries b).length := List.length_map ..
  have hRecvLen : seg.recv.length = recvBits.length := rfl
  have hArLen : jobArena seg = preBits.length + (haloEntries b).length + recvBits.length := by
    simp only [jobArena, hPreLen, hHaloLen, hRecvLen]
  have hOutAr := outFrame_le_arena spec
  have hFitOut : Fits w gcfg.outFrame := hFitEnd.of_le (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega, hy0 ▸ hArGe,
    by rw [hy0, hPreLen, hArLen]; omega,
    fun i => hy2 ▸ spec.belowClaims b s i, hy4 ▸ spec.belowMid, by rw [hy6]; omega,
    by rw [hy6, hArLen, hHaloLen]; omega, hy8 ▸ spec.belowPost, by rw [hy10]; omega,
    by rw [hy10, hRecvLen, hArLen]; omega⟩
  · exact ⟨by rw [hy1, hy0]; rfl, hy0 ▸ hFitEnd.of_le (by rw [hPreLen, hArLen]; omega),
      fun i => hy0 ▸ hPreBits i⟩
  · exact ⟨by rw [hy3, hy2, show seg.claims.length = (claims b s).length from rfl,
        spec.claimsSpan b s], by
      rw [hy2]
      change Fits w (_ + (claims b s).length * _)
      rw [spec.claimsSpan b s]
      exact spec.fitClaimsEnd b s,
      fun i => hy2 ▸ (hBely _ (spec.belowClaims b s i)).trans (spec.claimsMem b s i),
      spec.claimsFit b s⟩
  · exact ⟨by rw [hy5, hy4]; rfl, hy4 ▸ hFitOut.of_le spec.belowMid, fun i => by
      have hi : i.val < 2 := i.isLt
      exact hy4 ▸ (hBely _ (by have := spec.belowMid; omega)).trans (spec.midMem i)⟩
  · exact ⟨by rw [hy7, hy6, hHaloLen, Nat.mul_one],
      by rw [hy6, hHaloLen, Nat.mul_one]; exact hFitEnd.of_le (by rw [hArLen]; omega),
      fun i => by
        rw [hy6, Nat.mul_one]
        simpa only [seg, jobSeg, localJobSegments, List.getElem_map] using
          hHaloOut ⟨i.val, hHaloLen ▸ i.isLt⟩,
      fun i => by
        simpa only [seg, jobSeg, localJobSegments, List.getElem_map] using
          spec.haloValFit b s _ (List.getElem_mem (hHaloLen ▸ i.isLt))⟩
  · exact ⟨by rw [hy9, hy8]; rfl, hy8 ▸ hFitOut.of_le spec.belowPost, fun i => by
      have hi : i.val < 3 := i.isLt
      exact hy8 ▸ (hBely _ (by have := spec.belowPost; omega)).trans (spec.postMem i)⟩
  · exact ⟨by rw [hy11, hy10]; rfl, hy10 ▸ hFitEnd.of_le (by rw [hRecvLen, hArLen]; omega),
      fun i => hy10 ▸ hRecvBits i⟩

private theorem innerBody_exec {arCur : ℕ} (b : Fin gcfg.outB) (s : BitString gcfg.rVal)
    (z : Data 48) (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = baseTbl0 + 7 * b.val)
    (hCR : z.regs curRec = jobRec gcfg b s) (hI : z.regs idxCur = jobIdx gcfg b s)
    (hA : z.regs arenaPtr = arCur) (hO : z.regs one = 1)
    (hS : z.regs sCur = (BitString.equivFin gcfg.rVal s).val)
    (hArGe : gcfg.arenaBase ≤ arCur) (hBel : ∀ a, a < gcfg.outFrame → z.mem a = mem0 a)
    (hFitArEnd : Fits w (arCur + jobArena (jobSeg gcfg (baseObjs b) (haloEntries b)
      (recvEntries b) (wps b s) (claims b s) dirBits payBits mem0 s))) :
    let sNum := (BitString.equivFin gcfg.rVal s).val
    let idx := b.val * gcfg.twoPowR + sNum
    let seg := jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s)
      (claims b s) dirBits payBits mem0 s
    let lane : LocalJobLane := ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩
    let recvWs := (recvEntries b).map fun e => wFn (e.1 + (e.2 ^^^ sNum))
    ∃ y, ExecWithin w innerBody z y
        (jobTicks gcfg.prefZeros gcfg.rVal wcfg.dSub1 prefBits.length gcfg.qDir
          (baseEntries b).baseTagLen (eLocalJobLane lane).length (haloEntries b).length
          (wps b s) recvWs - 2) ∧
      y.regs sCur = sNum + 1 ∧ y.regs curRec = gcfg.recsBase + 12 * (idx + 1) ∧
      y.regs idxCur = idx + 1 ∧ y.regs arenaPtr = arCur + jobArena seg ∧
      StoredBounded w gcfg.outFrame gcfg.recsBase (gcfg.recsBase + 12 * (idx + 1))
        gcfg.arenaBase (arCur + jobArena seg) (gcfg.outB * gcfg.twoPowR)
        (gcfg.recsBase + 12 * idx) y.mem seg ∧
      MemFrame gcfg (gcfg.recsBase + 12 * idx) arCur (arCur + jobArena seg) y.mem z.mem := by
  dsimp only [jobRec, jobIdx] at *
  set idx := b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val
  set recCur := gcfg.recsBase + 12 * idx
  set preBits := Cslib.Encoding.delimit (eLocalJobStatic (baseObjs b, jobLane gcfg (wps b s) s))
  set recvBits := jobRecvBits gcfg (recvEntries b) dirBits payBits s
  set seg := jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s)
    (claims b s) dirBits payBits mem0 s
  have hArLen : jobArena seg = preBits.length + (haloEntries b).length + recvBits.length := by
    simp only [jobArena, seg, jobSeg, localJobSegments, List.length_map,
      preBits, jobLane, recvBits, jobRecvBits]
  have hRecAr : recCur + 12 ≤ gcfg.arenaBase := (record_bounds spec.twoPow spec.recsAr b s).2.2
  have hOutRec := outFrame_le_recs spec
  have hLaneRec : gcfg.laneBuf + (eLocalJobLane (jobLane gcfg (wps b s) s)).length ≤
      gcfg.recsBase := spec.laneRecs b s
  have hFitArPre : Fits w (arCur + preBits.length) := hFitArEnd.of_le (by rw [hArLen]; omega)
  have hFitLane : Fits w (gcfg.laneBuf + (eLocalJobLane (jobLane gcfg (wps b s) s)).length) :=
    hFitArPre.of_le (by omega)
  have hFitRec : Fits w (jobRec gcfg b s + 12) :=
    hFitArPre.of_le (by dsimp only [jobRec, jobIdx]; omega)
  have hFitHalo : Fits w (arCur + preBits.length + (haloEntries b).length) :=
    hFitArEnd.of_le (by rw [hArLen]; omega)
  have hFitRecv : Fits w (arCur + preBits.length + (haloEntries b).length + recvBits.length) := by
    simpa only [hArLen, ← Nat.add_assoc] using hFitArEnd
  apply WP.exists_execWithin
  unfold innerBody stepEmitPre
  wram_call (stepEmitLane_exec spec b s ..) framed [hH, hB, hS, hBel, hFitLane]
    with v1 m1 ⟨hc9, hLaneBits, hFr1⟩
  have hBel1 (a) (ha : a < gcfg.outFrame) : m1 a = mem0 a := (hFr1 a (Or.inl ha)).trans (hBel a ha)
  wram_call (stepCopyPre_exec (arCur := arCur) spec b s ..) framed
    [hH, hB, hA, hO, hc9, hLaneBits, hArGe, fun a ha => hBel1 a ha, hFitArPre]
    with v2 m2 ⟨ht0, hc1, hPreBits2, hFr2⟩
  wram_call (stepEmitPreRec_exec (arCur := arCur) (arEnd := arCur + preBits.length) spec b s ..)
    framed [recCur, idx, jobRec, jobIdx, preBits, hH, hCR, hI, hO, ht0, hc1, hFitRec]
    with v3 m3 ⟨ha3, hm3_0, hm3_1, hm3_2, hm3_3, hm3_4, hm3_5, hm3_8, hm3_9, hFr3⟩
  · have hPreBits3 := memBits_congr hPreBits2 fun a ha1 _ =>
      hFr3 a (Or.inr (Or.inr (Or.inr (by omega))))
    have hFrPre : MemFrame gcfg recCur arCur (arCur + preBits.length) m3 z.mem :=
      ⟨fun a ha => (hFr3 a (Or.inl (by omega))).trans
          ((hFr2 a (Or.inl (by omega))).trans (hFr1 a (Or.inl ha))),
       fun a _ ha2 => (hFr3 a (Or.inl ha2)).trans
          ((hFr2 a (Or.inl (by omega))).trans (hFr1 a (Or.inr (by omega)))),
       fun a _ ha2 => (hFr3 a (Or.inr (Or.inr (Or.inr (by omega))))).trans
          ((hFr2 a (Or.inl ha2)).trans (hFr1 a (Or.inr (by omega)))),
       fun a ha => (hFr3 a (Or.inr (Or.inr (Or.inr (by omega))))).trans
          ((hFr2 a (Or.inr ha)).trans (hFr1 a (Or.inr (by omega))))⟩
    have hBel3 (a) (ha : a < gcfg.outFrame) : m3 a = mem0 a := (hFrPre.1 a ha).trans (hBel a ha)
    wram_call (stepEmitHalo_exec (arCur := arCur + preBits.length) spec b s ..) framed
      [recCur, idx, jobRec, jobIdx, preBits, hH, hB, hCR, ha3, hO, hS, hFitHalo]
      with v4 m4 ⟨ha4, hm4_6, hm4_7, hHalo4, hFr4⟩
    · wram_call (stepEmitRecv_exec (arCur := arCur + preBits.length + (haloEntries b).length)
          spec b s ..)
        framed [recCur, idx, jobRec, jobIdx, preBits, hH, hB, hCR, hI, ha4, hO, hS, hFitRecv]
        with v5 m5 ⟨hs5, hcr5, hi5, ha5, hy10, hy11, hRecvBits, hFr5⟩
      · have hFrHR (a : ℕ)
            (h67 : a ≠ recCur + 6 ∧ a ≠ recCur + 7 ∧ a ≠ recCur + 10 ∧ a ≠ recCur + 11)
            (ha : a < arCur + preBits.length ∨ arCur + jobArena seg ≤ a) : m5 a = m3 a :=
          (hFr5 a h67.2.2.1 h67.2.2.2
              (by rw [hArLen] at ha; dsimp only [preBits, recvBits] at ha; omega)).trans
            (hFr4 a h67.1 h67.2.1 (by rw [hArLen] at ha; dsimp only [preBits] at ha; omega))
        have hFrHR_frame :
            MemFrame gcfg recCur (arCur + preBits.length) (arCur + jobArena seg) m5 m3 :=
          ⟨fun a ha => hFrHR a (by omega) (Or.inl (by omega)),
           fun a _ ha2 => hFrHR a (by omega) (Or.inl (by omega)),
           fun a _ ha2 => hFrHR a (by omega) (Or.inl ha2),
           fun a ha => hFrHR a (by omega) (Or.inr ha)⟩
        have keep (i : ℕ) (hi : i < 6 ∨ i = 8 ∨ i = 9) : m5 (recCur + i) = m3 (recCur + i) :=
          hFrHR _ (by omega) (Or.inl (by omega))
        refine ⟨by dsimp only [jobTicks, jobLane]; omega, hs5, hcr5, hi5,
          by
            simp only [ha5, hArLen, preBits, recvBits]
            omega,
          mkStoredBounded spec b s hArGe
            (fun a ha => (hFrHR_frame.1 a ha).trans (hBel3 a ha)) hFitArEnd
            ⟨(keep 0 (by decide)).trans hm3_0, (keep 1 (by decide)).trans hm3_1,
             (keep 2 (by decide)).trans hm3_2, (keep 3 (by decide)).trans hm3_3,
             (keep 4 (by decide)).trans hm3_4, (keep 5 (by decide)).trans hm3_5,
             (hFr5 (recCur + 6) (by omega) (by omega) (Or.inl (by omega))).trans hm4_6,
             (hFr5 (recCur + 7) (by omega) (by omega) (Or.inl (by omega))).trans hm4_7,
             (keep 8 (by decide)).trans hm3_8, (keep 9 (by decide)).trans hm3_9, hy10, hy11,
             memBits_congr hPreBits3 fun a ha1 ha2 => hFrHR_frame.2.2.1 a (by omega) ha2,
             fun i => (hFr5 (arCur + preBits.length + i.val) (by omega) (by omega)
               (Or.inl (by
                 have := i.isLt
                 dsimp only [preBits]
                 omega))).trans (hHalo4 i), hRecvBits⟩,
          hFrHR_frame.trans hFrPre le_rfl (Nat.le_add_right ..) (by rw [hArLen]; omega)⟩
      · exact fun a ha => (hFr4 a (by omega) (by omega) (Or.inl (by omega))).trans (hBel3 a ha)
  · exact fun a ha => (hFr2 a (Or.inl (by omega))).trans (hBel1 a ha)

end GatherSteps

/-- Arena words consumed by the `(b, sNum)` job (or `0` out of range). -/
def slotArena (gcfg : GatherCfg) (hTwoPow : gcfg.twoPowR = 2 ^ gcfg.rVal)
    (baseObjs : Fin gcfg.outB → LocalJobBase)
    (haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ))
    (recvEntries : Fin gcfg.outB → List (ℕ × ℕ))
    (wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams))
    (claims : Fin gcfg.outB → BitString gcfg.rVal → List ℕ)
    (dirBits payBits : ℕ → List Bool) (mem0 : ℕ → ℕ) (b : Fin gcfg.outB) (k : ℕ) : ℕ :=
  if hk : k < gcfg.twoPowR then
    let s := (BitString.equivFin gcfg.rVal).symm ⟨k, by rw [← hTwoPow]; exact hk⟩
    jobArena (jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s)
      (claims b s) dirBits payBits mem0 s)
  else 0

/-- Tick budget for the `(b, k)` inner-loop iteration (or `0` out of range). -/
def slotTicks (gcfg : GatherCfg) (wcfg : WindowCfg) (prefLen : ℕ)
    (hTwoPow : gcfg.twoPowR = 2 ^ gcfg.rVal)
    (baseEntries : Fin gcfg.outB → BaseEntry)
    (haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ))
    (recvEntries : Fin gcfg.outB → List (ℕ × ℕ))
    (wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams))
    (wFn : ℕ → ℕ) (b : Fin gcfg.outB) (k : ℕ) : ℕ :=
  if hk : k < gcfg.twoPowR then
    let s := (BitString.equivFin gcfg.rVal).symm ⟨k, by rw [← hTwoPow]; exact hk⟩
    let lane : LocalJobLane := ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩
    let recvWs := (recvEntries b).map fun e => wFn (e.1 + (e.2 ^^^ k))
    jobTicks gcfg.prefZeros gcfg.rVal wcfg.dSub1 prefLen gcfg.qDir
      (baseEntries b).baseTagLen (eLocalJobLane lane).length (haloEntries b).length
      (wps b s) recvWs
  else 0

/-- Total arena words consumed across all `J = gcfg.outB * gcfg.twoPowR` jobs. -/
def totalArena (gcfg : GatherCfg) (hTwoPow : gcfg.twoPowR = 2 ^ gcfg.rVal)
    (baseObjs : Fin gcfg.outB → LocalJobBase)
    (haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ))
    (recvEntries : Fin gcfg.outB → List (ℕ × ℕ))
    (wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams))
    (claims : Fin gcfg.outB → BitString gcfg.rVal → List ℕ)
    (dirBits payBits : ℕ → List Bool) (mem0 : ℕ → ℕ) : ℕ :=
  ((List.range gcfg.outB).map fun bIdx =>
    if hb : bIdx < gcfg.outB then
      ((List.range gcfg.twoPowR).map
        (slotArena gcfg hTwoPow baseObjs haloEntries recvEntries wps claims
          dirBits payBits mem0 ⟨bIdx, hb⟩)).sum
    else 0).sum

/-- Total tick budget for `LocalDirectoryGather.code`. -/
def totalTicks (gcfg : GatherCfg) (wcfg : WindowCfg) (prefLen : ℕ)
    (hTwoPow : gcfg.twoPowR = 2 ^ gcfg.rVal)
    (baseEntries : Fin gcfg.outB → BaseEntry)
    (haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ))
    (recvEntries : Fin gcfg.outB → List (ℕ × ℕ))
    (wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams))
    (wFn : ℕ → ℕ) : ℕ :=
  22 + ((List.range gcfg.outB).map fun bIdx =>
    if hb : bIdx < gcfg.outB then
      8 + ((List.range gcfg.twoPowR).map
        (slotTicks gcfg wcfg prefLen hTwoPow baseEntries haloEntries recvEntries wps wFn
          ⟨bIdx, hb⟩)).sum
    else 0).sum

private theorem sum_range_take_succ (f : ℕ → ℕ) {k n : ℕ} (hk : k < n) :
    (((List.range n).take (k + 1)).map f).sum = (((List.range n).take k).map f).sum + f k := by
  simp only [List.take_succ_eq_append_getElem (show k < (List.range n).length by simp [hk]),
    List.getElem_range, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]

private theorem sum_range_take_le (f : ℕ → ℕ) (k n : ℕ) :
    (((List.range n).take k).map f).sum ≤ ((List.range n).map f).sum := by
  have h : (((List.range n).take k).map f).sum + (((List.range n).drop k).map f).sum =
      ((List.range n).map f).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  omega

private theorem sum_range_drop_eq (f : ℕ → ℕ) {k n : ℕ} (hk : k < n) :
    (((List.range n).drop k).map f).sum = f k + (((List.range n).drop (k + 1)).map f).sum := by
  rw [List.drop_eq_getElem_cons (show k < (List.range n).length by simp [hk]),
    List.getElem_range, List.map_cons, List.sum_cons]

private theorem outerBody_exec {mem0 : ℕ → ℕ}
    (spec : GatherSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
      seeds haloEntries recvEntries wps claims dirBits payBits wFn stFn mem0)
    (b : Fin gcfg.outB) (arCur : ℕ) (z : Data 48)
    (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = baseTbl0 + 7 * b.val)
    (hBR : z.regs bRem = gcfg.outB - b.val) (hTR : z.regs twoPowR = gcfg.twoPowR)
    (hCR : z.regs curRec = gcfg.recsBase + 12 * (b.val * gcfg.twoPowR))
    (hI : z.regs idxCur = b.val * gcfg.twoPowR) (hA : z.regs arenaPtr = arCur)
    (hZ : z.regs zero = 0) (hO : z.regs one = 1)
    (hArGe : gcfg.arenaBase ≤ arCur)
    (hBel : ∀ a, a < gcfg.outFrame → z.mem a = mem0 a)
    (hFitAr : Fits w (arCur + ((List.range gcfg.twoPowR).map
      (slotArena gcfg spec.twoPow baseObjs haloEntries recvEntries wps claims
        dirBits payBits mem0 b)).sum)) :
    let arRow := ((List.range gcfg.twoPowR).map
      (slotArena gcfg spec.twoPow baseObjs haloEntries recvEntries wps claims
        dirBits payBits mem0 b)).sum
    let tkRow := ((List.range gcfg.twoPowR).map
      (slotTicks gcfg wcfg prefBits.length spec.twoPow baseEntries haloEntries recvEntries
        wps wFn b)).sum
    ∃ y, ExecWithin w outerBody z y (tkRow + 6) ∧
      y.regs basePtr = baseTbl0 + 7 * (b.val + 1) ∧ y.regs bRem = gcfg.outB - (b.val + 1) ∧
      y.regs curRec = gcfg.recsBase + 12 * ((b.val + 1) * gcfg.twoPowR) ∧
      y.regs idxCur = (b.val + 1) * gcfg.twoPowR ∧ y.regs arenaPtr = arCur + arRow ∧
      (∀ s : BitString gcfg.rVal,
        StoredBounded w gcfg.outFrame gcfg.recsBase
          (gcfg.recsBase + 12 * ((b.val + 1) * gcfg.twoPowR))
          gcfg.arenaBase (arCur + arRow) (gcfg.outB * gcfg.twoPowR)
          (gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val))
          y.mem (jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s)
            (claims b s) dirBits payBits mem0 s)) ∧
      MemFrame gcfg (gcfg.recsBase + 12 * (b.val * gcfg.twoPowR)) arCur (arCur + arRow)
        y.mem z.mem := by
  dsimp only
  let job (s : BitString gcfg.rVal) := jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b)
    (wps b s) (claims b s) dirBits payBits mem0 s
  let arF := slotArena gcfg spec.twoPow baseObjs haloEntries recvEntries wps claims
    dirBits payBits mem0 b
  let tkF := slotTicks gcfg wcfg prefBits.length spec.twoPow baseEntries haloEntries recvEntries
    wps wFn b
  let arDone (k : ℕ) := (((List.range gcfg.twoPowR).take k).map arF).sum
  let idx0 := b.val * gcfg.twoPowR
  have tableFits : Fits w (baseTbl0 + 7 * gcfg.outB) := hFitAr.of_le <|
    spec.belowBaseTbl.trans ((outFrame_le_arena spec).trans' (Nat.le_add_right _ 8) |>.trans
      (by omega))
  let I (y : Data 48) : Prop :=
    y.regs sCur ≤ gcfg.twoPowR ∧ y.regs curRec = gcfg.recsBase + 12 * (idx0 + y.regs sCur) ∧
      y.regs idxCur = idx0 + y.regs sCur ∧ y.regs arenaPtr = arCur + arDone (y.regs sCur) ∧
      (∀ s : BitString gcfg.rVal, (BitString.equivFin gcfg.rVal s).val < y.regs sCur →
        StoredBounded w gcfg.outFrame gcfg.recsBase (gcfg.recsBase + 12 * (idx0 + y.regs sCur))
          gcfg.arenaBase (arCur + arDone (y.regs sCur)) (gcfg.outB * gcfg.twoPowR)
          (gcfg.recsBase + 12 * (idx0 + (BitString.equivFin gcfg.rVal s).val)) y.mem (job s)) ∧
      MemFrame gcfg (gcfg.recsBase + 12 * idx0) arCur (arCur + arDone (y.regs sCur)) y.mem z.mem
  let Φ (y : Data 48) : ℕ := (((List.range gcfg.twoPowR).drop (y.regs sCur)).map tkF).sum
  wram_exec [outerBody, resetS, hZ]
  wram_loop_potential I potential Φ [hH, hB, hBR, hTR, hCR, hI, hA, hZ, hO,
    Nat.add_zero, Nat.zero_le, show arDone 0 = 0 from by simp [arDone], idx0]
  · exact MemFrame.refl
  · rintro v m ⟨hle, hcr, hi, ha, hst, hfr⟩ hlt
    have hk : v sCur < gcfg.twoPowR := by omega
    set s0 : BitString gcfg.rVal := (BitString.equivFin gcfg.rVal).symm ⟨v sCur, spec.twoPow ▸ hk⟩
    have hs0Val : (BitString.equivFin gcfg.rVal s0).val = v sCur := by simp [s0]
    have hArStep : arDone (v sCur + 1) = arDone (v sCur) + jobArena (job s0) := by
      simpa only [arF, slotArena, dite_eq_left hk, s0, job] using sum_range_take_succ arF hk
    have hFitJob : Fits w (arCur + arDone (v sCur) + jobArena (job s0)) :=
      hFitAr.of_le ((Nat.add_assoc arCur _ _).symm ▸ Nat.add_le_add_left
        (hArStep.symm.le.trans (sum_range_take_le arF (v sCur + 1) gcfg.twoPowR)) arCur)
    wram_call (innerBody_exec spec b s0 (arCur := arCur + arDone (v sCur)) ..) framed
      [idx0, jobRec, jobIdx, hH, hB, hcr, hi, ha, hO, hs0Val, hFitJob]
      with v1 m1 ⟨hs1, hcr1, hi1, ha1, hst0, hfr1⟩
    · have hAr1 : arDone (v1 sCur) = arDone (v sCur) + jobArena (job s0) := hs1 ▸ hArStep
      dsimp only [job] at hAr1
      refine ⟨⟨by omega, by omega, by omega, by omega, fun s hlt' => ?_, ?_⟩, ?_⟩
      · rcases lt_or_eq_of_le (Nat.le_of_lt_succ (hs1 ▸ hlt')) with hprev | heq
        · exact (hst s hprev).mono (by omega) (by omega)
            hfr1.1 (fun a h1 h2 => hfr1.2.1 a h1 (by omega)) hfr1.2.2.1
        · obtain rfl := (BitString.equivFin gcfg.rVal).injective (Fin.ext (heq.trans hs0Val.symm))
          rw [hs0Val]
          refine hst0.mono ?_ ?_ (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) <;> omega
      · exact hAr1 ▸ Nat.add_assoc arCur _ _ ▸ hfr1.trans hfr (by omega) (by omega) (by omega)
      · wram_simp [Φ]
        simp only [sum_range_drop_eq tkF hk, hs1, tkF, slotTicks, dite_eq_left hk, s0, jobTicks]
        omega
    · exact fun a ha' => (hfr.1 a ha').trans (hBel a ha')
  · rintro v m ⟨hle, hcr, hi, ha, hst, hfr⟩ hstop
    have := b.isLt
    simp only [show v sCur = gcfg.twoPowR by omega, ← Nat.succ_mul,
      show arDone gcfg.twoPowR = ((List.range gcfg.twoPowR).map arF).sum from by simp [arDone]]
      at hcr hi ha hst hfr
    wram_exec [stepNextBase, hB, hBR, hO]
    wram_simp [Φ, tkF, List.drop_zero]
    exact ⟨by omega, by omega, by omega, hcr, hi, ha,
      fun s => hst s (spec.twoPow.symm ▸ (BitString.equivFin gcfg.rVal s).isLt), hfr⟩

/-- Full specification of `LocalDirectoryGather.code`: given only `hdrBase` (reg 0) and `lamIdx`
(reg 1) with `mem[gcfg.layoutTblPtr + lamIdx] = baseTbl0` and `GatherSpec`, running
`LocalDirectoryGather.code` populates `SegmentIssuer.Stored` for all `J = gcfg.outB * gcfg.twoPowR`
jobs at `[gcfg.recsBase, gcfg.recsBase + 12 * J)`, leaving `< gcfg.outFrame` and
`[gcfg.arenaBase + totalArena, ∞)` untouched. -/
theorem exec
    (x : Data 48)
    (hHdr : x.regs hdrBase = hdr0) (hLam : x.regs basePtr = lamIdx)
    (hLayout : x.mem (gcfg.layoutTblPtr + lamIdx) = baseTbl0)
    (hFitLam : Fits w (gcfg.layoutTblPtr + lamIdx))
    (spec : GatherSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
      seeds haloEntries recvEntries wps claims dirBits payBits wFn stFn x.mem)
    (hFitEnd : Fits w (gcfg.arenaBase +
      totalArena gcfg spec.twoPow baseObjs haloEntries recvEntries wps claims
        dirBits payBits x.mem)) :
    let arTot := totalArena gcfg spec.twoPow baseObjs haloEntries recvEntries wps claims
      dirBits payBits x.mem
    let tkTot := totalTicks gcfg wcfg prefBits.length spec.twoPow baseEntries haloEntries
      recvEntries wps wFn
    ∃ y, ExecWithin w code x y tkTot ∧
      (∀ (b : Fin gcfg.outB) (s : BitString gcfg.rVal),
        Stored w y.mem (gcfg.outB * gcfg.twoPowR)
          (gcfg.recsBase + 12 * (positionNumber gcfg.outB gcfg.rVal (b, s)).val)
          (jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s)
            (claims b s) dirBits payBits x.mem s)) ∧
      (∀ a, a < gcfg.outFrame → y.mem a = x.mem a) ∧
      (∀ a, gcfg.arenaBase + arTot ≤ a → y.mem a = x.mem a) := by
  dsimp only
  have hFitHdr : Fits w (hdr0 + 23) :=
    hFitEnd.of_le (by have := spec.belowHdr; have := outFrame_le_arena spec; omega)
  let rowAr (bIdx : ℕ) := if hb : bIdx < gcfg.outB then ((List.range gcfg.twoPowR).map
    (slotArena gcfg spec.twoPow baseObjs haloEntries recvEntries wps claims
      dirBits payBits x.mem ⟨bIdx, hb⟩)).sum else 0
  let rowTk (bIdx : ℕ) := if hb : bIdx < gcfg.outB then 8 + ((List.range gcfg.twoPowR).map
    (slotTicks gcfg wcfg prefBits.length spec.twoPow baseEntries haloEntries recvEntries
      wps wFn ⟨bIdx, hb⟩)).sum else 0
  let arDone (k : ℕ) := (((List.range gcfg.outB).take k).map rowAr).sum
  let I (z : Data 48) : Prop :=
    let k := gcfg.outB - z.regs bRem
    z.regs bRem ≤ gcfg.outB ∧ z.regs basePtr = baseTbl0 + 7 * k ∧
      z.regs curRec = gcfg.recsBase + 12 * (k * gcfg.twoPowR) ∧
      z.regs idxCur = k * gcfg.twoPowR ∧ z.regs arenaPtr = gcfg.arenaBase + arDone k ∧
      (∀ (b : Fin gcfg.outB) (s : BitString gcfg.rVal), b.val < k →
        StoredBounded w gcfg.outFrame gcfg.recsBase (gcfg.recsBase + 12 * (k * gcfg.twoPowR))
          gcfg.arenaBase (gcfg.arenaBase + arDone k) (gcfg.outB * gcfg.twoPowR)
          (gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val))
          z.mem (jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s)
            (claims b s) dirBits payBits x.mem s)) ∧
      MemFrame gcfg gcfg.recsBase gcfg.arenaBase (gcfg.arenaBase + arDone k) z.mem x.mem
  let Φ (z : Data 48) : ℕ := (((List.range gcfg.outB).drop (gcfg.outB - z.regs bRem)).map rowTk).sum
  have hAr0 : arDone 0 = 0 := by simp [arDone]
  apply WP.exists_execWithin
  unfold code
  wram_call (stepInit_exec (w := w) (hdr0 := hdr0) (lamIdx := lamIdx) (baseTbl0 := baseTbl0)
    (gcfg := gcfg) ..) framed [hHdr, hLam, spec.gcfgMem, hLayout, hFitHdr, hFitLam]
    with v0 m0 ⟨hm0, h0H, h0B, h0BR, h0TR, h0CR, h0I, h0A, h0Z, h0O⟩
  wram_loop_potential I potential Φ [h0H, h0B, h0BR, h0TR, h0CR, h0I, h0A, h0Z, h0O,
    Nat.sub_self, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, le_rfl, hAr0]
  · exact hm0 ▸ MemFrame.refl
  · rintro v m ⟨hle, hb, hcr, hi, ha, hst, hfr⟩ hlt
    let k := gcfg.outB - v bRem
    have hk : k < gcfg.outB := by omega
    let b0 : Fin gcfg.outB := ⟨k, hk⟩
    have hRowAr : rowAr k = ((List.range gcfg.twoPowR).map (slotArena gcfg spec.twoPow baseObjs
        haloEntries recvEntries wps claims dirBits payBits x.mem b0)).sum := by
      simp only [rowAr, dite_eq_left hk, b0]
    have hArStep : arDone (k + 1) = arDone k + ((List.range gcfg.twoPowR).map (slotArena gcfg
        spec.twoPow baseObjs haloEntries recvEntries wps claims dirBits payBits x.mem b0)).sum :=
      (sum_range_take_succ rowAr hk).trans (by rw [hRowAr])
    have hArLe : arDone (k + 1) ≤ totalArena gcfg spec.twoPow baseObjs haloEntries recvEntries
        wps claims dirBits payBits x.mem := sum_range_take_le rowAr (k + 1) gcfg.outB
    have hFitRow : Fits w (gcfg.arenaBase + arDone k + ((List.range gcfg.twoPowR).map
        (slotArena gcfg spec.twoPow baseObjs haloEntries recvEntries wps claims
          dirBits payBits x.mem b0)).sum) := hFitEnd.of_le (by omega)
    wram_call (outerBody_exec spec b0 (gcfg.arenaBase + arDone k) ..) framed
      [b0, k, h0H, hb, Nat.sub_sub_self hle, h0TR, hcr, hi, ha, h0Z, h0O, hFitRow]
      with v1 m1 ⟨hb1, hbr1, hcr1, hi1, ha1, hstRow, hfr1⟩
    · have hk1 : gcfg.outB - v1 bRem = k + 1 := by omega
      have hAr1 : gcfg.arenaBase + arDone (gcfg.outB - v1 bRem) =
          gcfg.arenaBase + arDone k + ((List.range gcfg.twoPowR).map (slotArena gcfg spec.twoPow
            baseObjs haloEntries recvEntries wps claims dirBits payBits x.mem b0)).sum := by
        rw [hk1, hArStep]
        omega
      dsimp only [k, b0] at hk1 hAr1 hArLe
      refine ⟨⟨by omega, by rw [hk1, hb1], by rw [hk1, hcr1], by rw [hk1, hi1], by omega,
          fun b s hlt' => ?_, ?_⟩, ?_⟩
      · rcases (show b.val < k ∨ b.val = k by omega) with hprev | heq
        · have hMulLe : (gcfg.outB - v bRem) * gcfg.twoPowR ≤
              (gcfg.outB - v bRem + 1) * gcfg.twoPowR := Nat.mul_le_mul_right _ (Nat.le_succ _)
          exact (hst b s hprev).mono (by rw [hk1]; omega) (by omega) hfr1.1 hfr1.2.1 hfr1.2.2.1
        · obtain rfl : b = b0 := Fin.ext heq
          exact (hstRow s).mono (by rw [hk1]) (by omega)
            (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      · rw [hAr1]
        exact hfr1.trans hfr (by omega) (by omega) (by omega)
      · wram_simp [Φ]
        rw [sum_range_drop_eq rowTk (by omega : gcfg.outB - v bRem < gcfg.outB), hk1]
        simp only [rowTk, dite_eq_left (by omega : gcfg.outB - v bRem < gcfg.outB)]
        omega
    · exact hfr.1
  · rintro v m ⟨hle, _, _, _, _, hst, hfr⟩ hstop
    have hz : v bRem = 0 := by omega
    have hArAll : arDone gcfg.outB = totalArena gcfg spec.twoPow baseObjs haloEntries recvEntries
        wps claims dirBits payBits x.mem := by simp [arDone, totalArena, rowAr]
    simp only [hz, Nat.sub_zero, hArAll] at hst hfr
    refine ⟨?_, fun b s => ?_, hfr.1, hfr.2.2.2⟩
    · dsimp only [Φ]
      simp only [totalTicks, h0BR, Nat.sub_self, List.drop_zero, rowTk]
      omega
    · rw [show (positionNumber gcfg.outB gcfg.rVal (b, s)).val =
          b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val by
        simp only [positionNumber, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
          Prod.map_apply, finProdFinEquiv_apply_val, spec.twoPow]
        ring]
      exact (hst b s b.isLt).stored

end LocalDirectoryGather

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
