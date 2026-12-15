/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalWindowGather
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFreeDiagramWindow
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalWindowGather
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalEncPrimitives
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalDirectoryCheck
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalGatherBridges
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalCoefficient
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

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
abbrev s4 : Fin 34 := 15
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
        let res := computeRangesSpec cfg argTbl gateTbl ℓ
        win.first = res.1 ∧ win.count = res.2.1 ∧
        win.baseL = res.2.2.1 ∧ win.addrsL.length = res.2.2.2.1 ∧
        win.baseG = res.2.2.2.2.1 ∧ win.addrsG.length = res.2.2.2.2.2.1 ∧
        win.querySlice.length = res.2.2.2.2.2.2.2)
      (hAddrsL : win.addrsL = List.range' win.baseL win.addrsL.length)
      (hAddrsG : win.addrsG = List.range' win.baseG win.addrsG.length)
      (hLenVL : win.valsL.length = win.addrsL.length)
      (hLenVG : win.valsG.length = win.addrsG.length)
      (hValsL : ∀ i : Fin win.valsL.length, mem (inp0 + win.baseL + i.val) = win.valsL[i.val])
      (hValsG : ∀ i : Fin win.valsG.length, mem (inp0 + win.baseG + i.val) = win.valsG[i.val])
      (hQuery : ∀ i : Fin win.querySlice.length,
        mem (cfg.mBase +
          (computeRangesSpec cfg argTbl gateTbl (laneBase ^^^ (sNum <<< pref))).2.2.2.2.2.2.1 +
          i.val) = win.querySlice[i.val])
      (hBelowVL : inp0 + win.baseL + win.valsL.length ≤ out0)
      (hBelowVG : inp0 + win.baseG + win.valsG.length ≤ out0)
      (hBelowQ :
        cfg.mBase +
          (computeRangesSpec cfg argTbl gateTbl (laneBase ^^^ (sNum <<< pref))).2.2.2.2.2.2.1 +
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
        Fits w (cfg.mBase +
          (computeRangesSpec cfg argTbl gateTbl (laneBase ^^^ (sNum <<< pref))).2.2.2.2.2.2.1 +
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

private theorem stepShift_exec {w cfg0 out0 inp0 tbl0 rem0 pref r winBuf0 dst0 : ℕ}
    {s : BitString r} (x : Data 34)
    (hCfg : x.regs winCfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hInp : x.regs inputBase = inp0) (hTbl : x.regs seedTblPtr = tbl0)
    (hRem : x.regs seedRem = rem0) (hS : x.regs sVal = (BitString.equivFin r s).val)
    (hPref : x.regs prefZeros = pref) (hR : x.regs rVal = r)
    (hWBuf : x.regs winBuf = winBuf0) (hDst : x.regs dst = dst0)
    (hFitS : Fits w (BitString.equivFin r s).val)
    (hFitDst : Fits w (dst0 + (2 * (pref + r) + 1))) (hFit2 : Fits w 2) :
    let sh := List.replicate pref false ++ List.ofFn s
    ∃ y, ExecWithin w stepShift x y (WriteShiftDelim.ticks pref r + 6) ∧
      y.regs winCfgBase = cfg0 ∧ y.regs outFrame = out0 ∧ y.regs inputBase = inp0 ∧
      y.regs seedTblPtr = tbl0 ∧ y.regs seedRem = rem0 ∧
      y.regs sVal = (BitString.equivFin r s).val ∧ y.regs prefZeros = pref ∧
      y.regs rVal = r ∧ y.regs winBuf = winBuf0 ∧
      y.regs dst = dst0 + (Cslib.Encoding.delimit sh).length ∧ y.regs zero = 0 ∧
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

private theorem branchSome_exec {w cfg0 out0 inp0 tNext remN sNum pref r winBuf0 dCur laneBase : ℕ}
    {cfg : WindowCfg} {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool}
    {win : FreeWindowParams} (z : Data 34)
    (hCfg : z.regs winCfgBase = cfg0) (hOut : z.regs outFrame = out0)
    (hInp : z.regs inputBase = inp0) (hTbl : z.regs seedTblPtr = tNext)
    (hRem : z.regs seedRem = remN) (hS : z.regs sVal = sNum)
    (hPref : z.regs prefZeros = pref) (hR : z.regs rVal = r)
    (hWBuf : z.regs winBuf = winBuf0) (hDst : z.regs dst = dCur)
    (hZ : z.regs zero = 0) (hs1 : z.regs s1 = 1) (hs2 : z.regs s2 = laneBase)
    (hCfgMem : ∀ i : Fin 20, z.mem (cfg0 + i.val) = cfg.toList[i.val]!)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1) (hNPos : 0 < cfg.nVal)
    (hArgLen : argTbl.length = cfg.dSub1) (hGateLen : gateTbl.length = cfg.dSub1)
    (hArgMem : ∀ i : Fin argTbl.length,
      z.mem (cfg.argTblPtr + 2 * i.val) = argTbl[i.val].1 ∧
      z.mem (cfg.argTblPtr + 2 * i.val + 1) = argTbl[i.val].2)
    (hGateMem : ∀ i : Fin gateTbl.length,
      z.mem (cfg.gateTblPtr + 2 * i.val) = gateTbl[i.val].1 ∧
      z.mem (cfg.gateTblPtr + 2 * i.val + 1) = gateTbl[i.val].2)
    (hPrefLen : cfg.winConstLen = prefBits.length)
    (hPrefMem : MemBits z.mem cfg.winConstPtr prefBits)
    (hBelowCfg : cfg0 + 20 ≤ out0)
    (hBelowArg : cfg.argTblPtr + 2 * argTbl.length ≤ out0)
    (hBelowGate : cfg.gateTblPtr + 2 * gateTbl.length ≤ out0)
    (hBelowPref : cfg.winConstPtr + prefBits.length ≤ out0)
    (hOutWin : out0 + 8 ≤ winBuf0)
    (hWinDst : winBuf0 + (eFreeWindowParamsBin win).length ≤ dCur)
    (hFitN : Fits w cfg.nVal)
    (hFitPref : Fits w (cfg.winConstPtr + prefBits.length))
    (hFitDst : Fits w (dCur + 2 + (Cslib.Encoding.delimit (eFreeWindowParamsBin win)).length))
    (hFit1 : Fits w 1)
    (hSpec : SeedSpec w cfg0 out0 inp0 winBuf0 cfg argTbl gateTbl prefBits sNum pref z.mem
      0 laneBase (some win)) :
    let outBits := [true, true] ++ Cslib.Encoding.delimit (eFreeWindowParamsBin win)
    ∃ y, ExecWithin w branchSome z y
        (WriteFreeWindow.ticks cfg.dSub1 prefBits.length win +
          CopyDelimitedBits.ticks (eFreeWindowParamsBin win).length + 14) ∧
      y.regs winCfgBase = cfg0 ∧ y.regs outFrame = out0 ∧ y.regs inputBase = inp0 ∧
      y.regs seedTblPtr = tNext ∧ y.regs seedRem = remN ∧ y.regs sVal = sNum ∧
      y.regs prefZeros = pref ∧ y.regs rVal = r ∧ y.regs winBuf = winBuf0 ∧
      y.regs dst = dCur + outBits.length ∧ y.regs zero = 0 ∧
      MemBits y.mem dCur outBits ∧
      (∀ a, a < out0 ∨ (out0 + 8 ≤ a ∧ a < winBuf0) ∨
        (winBuf0 + (eFreeWindowParamsBin win).length ≤ a ∧ a < dCur) ∨
        dCur + outBits.length ≤ a → y.mem a = z.mem a) := by
  cases hSpec with
  | mkSome _ _ hPrefEq hWinSpec hAddrsL hAddrsG hLenVL hLenVG hValsL hValsG hQuery
      hBelowVL hBelowVG hBelowQ hFitShift hFitEll hFitComp hFitBaseL hFitBaseG
      hFitValsL hFitValsG hFitQuery hFitArrL hFitArrG hFitArrQ hFitWinBuf =>
  dsimp only
  have hFitDel : Fits w (dCur + 2 + (2 * (eFreeWindowParamsBin win).length + 1)) := by
    simpa [length_delimit] using hFitDst
  -- The two tag writes are above the entire read-only prefix.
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
  · intro i
    wram_simp [Data.comap_mem, hCfgMem i]
  · intro i
    wram_simp [Data.comap_mem]
    exact hArgMem i
  · intro i
    wram_simp [Data.comap_mem]
    exact hGateMem i
  · intro i
    wram_simp [Data.comap_mem, hPrefMem i]
  · intro i
    wram_simp [Data.comap_mem, hValsL i]
  · intro i
    wram_simp [Data.comap_mem, hValsG i]
  · intro i
    wram_simp [Data.comap_mem, hQuery i]

private theorem body_exec {w cfg0 out0 inp0 tCur remN sNum pref r winBuf0 dCur cursor laneBase : ℕ}
    {cfg : WindowCfg} {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool}
    {ow : Option FreeWindowParams} (z : Data 34)
    (hCfg : z.regs winCfgBase = cfg0) (hOut : z.regs outFrame = out0)
    (hInp : z.regs inputBase = inp0) (hTbl : z.regs seedTblPtr = tCur)
    (hRem : z.regs seedRem = remN + 1) (hS : z.regs sVal = sNum)
    (hPref : z.regs prefZeros = pref) (hR : z.regs rVal = r)
    (hWBuf : z.regs winBuf = winBuf0) (hDst : z.regs dst = dCur) (hZ : z.regs zero = 0)
    (hCurMem : z.mem tCur = cursor) (hBaseMem : z.mem (tCur + 1) = laneBase)
    (hCfgMem : ∀ i : Fin 20, z.mem (cfg0 + i.val) = cfg.toList[i.val]!)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1) (hNPos : 0 < cfg.nVal)
    (hArgLen : argTbl.length = cfg.dSub1) (hGateLen : gateTbl.length = cfg.dSub1)
    (hArgMem : ∀ i : Fin argTbl.length,
      z.mem (cfg.argTblPtr + 2 * i.val) = argTbl[i.val].1 ∧
      z.mem (cfg.argTblPtr + 2 * i.val + 1) = argTbl[i.val].2)
    (hGateMem : ∀ i : Fin gateTbl.length,
      z.mem (cfg.gateTblPtr + 2 * i.val) = gateTbl[i.val].1 ∧
      z.mem (cfg.gateTblPtr + 2 * i.val + 1) = gateTbl[i.val].2)
    (hPrefLen : cfg.winConstLen = prefBits.length)
    (hPrefMem : MemBits z.mem cfg.winConstPtr prefBits)
    (hBelowCfg : cfg0 + 20 ≤ out0)
    (hBelowArg : cfg.argTblPtr + 2 * argTbl.length ≤ out0)
    (hBelowGate : cfg.gateTblPtr + 2 * gateTbl.length ≤ out0)
    (hBelowPref : cfg.winConstPtr + prefBits.length ≤ out0)
    (hOutWin : out0 + 8 ≤ winBuf0)
    (hWinCap : ∀ win, ow = some win → winBuf0 + (eFreeWindowParamsBin win).length ≤ dCur)
    (hOutDst : out0 + 8 ≤ dCur)
    (hFitT2 : Fits w (tCur + 2)) (hFitRem : Fits w remN)
    (hFitN : Fits w cfg.nVal) (hFitPref : Fits w (cfg.winConstPtr + prefBits.length))
    (hFitDst : Fits w (dCur + (match ow with
      | none => [false]
      | some win => [true, true] ++ Cslib.Encoding.delimit (eFreeWindowParamsBin win)).length))
    (hFit1 : Fits w 1)
    (hSpec : SeedSpec w cfg0 out0 inp0 winBuf0 cfg argTbl gateTbl prefBits sNum pref z.mem
      cursor laneBase ow) :
    let segBits := match ow with
      | none => [false]
      | some win => [true, true] ++ Cslib.Encoding.delimit (eFreeWindowParamsBin win)
    ∃ y, ExecWithin w loopBody z y (seedTicks cfg.dSub1 prefBits.length ow - 2) ∧
      y.regs winCfgBase = cfg0 ∧ y.regs outFrame = out0 ∧ y.regs inputBase = inp0 ∧
      y.regs seedTblPtr = tCur + 2 ∧ y.regs seedRem = remN ∧ y.regs sVal = sNum ∧
      y.regs prefZeros = pref ∧ y.regs rVal = r ∧ y.regs winBuf = winBuf0 ∧
      y.regs dst = dCur + segBits.length ∧ y.regs zero = 0 ∧
      MemBits y.mem dCur segBits ∧
      (∀ a, a < out0 → y.mem a = z.mem a) ∧
      (∀ a, dCur + segBits.length ≤ a → y.mem a = z.mem a) ∧
      (∀ a, winBuf0 ≤ a → a < dCur →
        (∀ win, ow = some win → winBuf0 + (eFreeWindowParamsBin win).length ≤ a) →
        y.mem a = z.mem a) := by
  cases ow with
  | none =>
    have hCur : 0 < cursor := by
      cases hSpec
      assumption
    simp only [List.length_singleton] at hFitDst
    wram_exec [loopBody, stepLoadSeed, branchNone, hTbl, hRem, hCurMem, hBaseMem,
      hZ, hDst, hCur, seedTicks]
    wram_simp * [List.length_singleton]
    refine ⟨memBits_singleton ?_, ?_, ?_, ?_⟩
    · wram_simp [Bool.toNat_false, Function.update_self]
    · intro a ha
      wram_simp
    · intro a ha
      wram_simp
    · intro a _ ha _
      wram_simp
  | some win =>
    have hCur : cursor = 0 := by
      cases hSpec
      assumption
    subst hCur
    rw [List.length_append, ← Nat.add_assoc] at hFitDst
    wram_exec [loopBody, stepLoadSeed, hTbl, hRem, hCurMem, hBaseMem, hZ]
    wram_call (branchSome_exec (cfg0 := cfg0) (out0 := out0) (inp0 := inp0)
      (tNext := tCur + 2) (remN := remN) (sNum := sNum) (pref := pref) (r := r)
      (winBuf0 := winBuf0) (dCur := dCur) (laneBase := laneBase) (cfg := cfg)
      (argTbl := argTbl) (gateTbl := gateTbl) (prefBits := prefBits) (win := win)
      (hWinDst := hWinCap win rfl)) with y ⟨_, _, _, _, _, _, _, _, _, _, _, bits, frame⟩
    refine ⟨by simp only [seedTicks]; omega, ?_⟩
    wram_simp *
    exact ⟨bits, fun a ha => frame a (Or.inl ha),
      fun a ha => frame a (Or.inr (Or.inr (Or.inr ha))),
      fun a _ ha cap => frame a (Or.inr (Or.inr (Or.inl ⟨cap win rfl, ha⟩)))⟩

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
  have h1 : Fits w 1 := hFit2.of_le (by decide)
  let encode : Option FreeWindowParams → List Bool := fun ow =>
    match ow with
    | none => [false]
    | some win => [true, true] ++ Cslib.Encoding.delimit (eFreeWindowParamsBin win)
  have hLaneEq : eLocalJobLane ⟨sh, wps⟩ =
      Cslib.Encoding.delimit sh ++ wps.flatMap encode := eLocalJobLane_eq ⟨sh, wps⟩
  have hLenSh : (Cslib.Encoding.delimit sh).length = 2 * (pref + r) + 1 := by
    rw [length_delimit, List.length_append, List.length_replicate, List.length_ofFn]
  have hFitShDst : Fits w (dst0 + (2 * (pref + r) + 1)) := by
    rw [← hLenSh]; exact hFitDst.of_le (by rw [hLaneEq, List.length_append]; omega)
  obtain ⟨z0, hR0, hC0, hO0, hI0, hT0, hRem0, hS0, hP0, hR0', hW0, hD0, hZ0, hBits0, hFr0⟩ :=
    stepShift_exec x hCfg hOut hInp hTbl hRem hS hPref hR hWBuf hDst hFitS hFitShDst hFit2
  set d0 := dst0 + (Cslib.Encoding.delimit sh).length
  -- Index seeds by the remaining windows. Tails then use the successor index directly.
  suffices hLoop : ∀ (ws : List (Option FreeWindowParams)) (sd : Fin ws.length → ℕ × ℕ)
      (tCur dCur : ℕ) (z : Data 34),
      z.regs winCfgBase = cfg0 → z.regs outFrame = out0 → z.regs inputBase = inp0 →
      z.regs seedTblPtr = tCur → z.regs seedRem = ws.length →
      z.regs sVal = (BitString.equivFin r s).val → z.regs prefZeros = pref →
      z.regs rVal = r → z.regs winBuf = winBuf0 → z.regs dst = dCur → z.regs zero = 0 →
      dst0 ≤ dCur →
      (∀ a < out0, z.mem a = x.mem a) →
      (∀ i, x.mem (tCur + 2 * i.val) = (sd i).1 ∧
        x.mem (tCur + 2 * i.val + 1) = (sd i).2) →
      (∀ i, SeedSpec w cfg0 out0 inp0 winBuf0 cfg argTbl gateTbl prefBits
        (BitString.equivFin r s).val pref x.mem (sd i).1 (sd i).2 ws[i.val]) →
      tCur + 2 * ws.length ≤ out0 →
      (∀ win, some win ∈ ws → winBuf0 + (eFreeWindowParamsBin win).length ≤ dst0) →
      Fits w (tCur + 2 * ws.length) →
      Fits w (dCur + (ws.flatMap encode).length) →
      ∃ y, ExecWithin w (.loop (.lt zero seedRem) loopBody) z y
          ((ws.map (seedTicks cfg.dSub1 prefBits.length)).sum + 2) ∧
        y.regs dst = dCur + (ws.flatMap encode).length ∧
        MemBits y.mem dCur (ws.flatMap encode) ∧
        (∀ a, a < out0 → y.mem a = z.mem a) ∧
        (∀ a, dCur + (ws.flatMap encode).length ≤ a → y.mem a = z.mem a) ∧
        (∀ a, dst0 ≤ a → a < dCur → y.mem a = z.mem a) by
    simp (disch := omega) only [getElem!_pos] at hSeedsMem hSeedsSpec
    obtain ⟨y, hRL, hDy, hBitsL, hFrLBelow, hFrLAbove, hFrLMid⟩ :=
      hLoop wps (fun i => seeds[i.val]'(i.isLt.trans_eq hSeedsLen.symm)) tbl0 d0 z0
        hC0 hO0 hI0 hT0 hRem0 hS0 hP0 hR0' hW0 hD0 hZ0
        (by dsimp [d0]; omega) (fun a ha => hFr0 a (Or.inl (by omega)))
        hSeedsMem hSeedsSpec hBelowTbl hWinCap hFitTbl
        (by
          rw [hLaneEq, List.length_append] at hFitDst
          dsimp [d0]; simpa [Nat.add_assoc] using hFitDst)
    refine ⟨y, (hR0.seq hRL).mono (by unfold ticks; omega),
      by rw [hDy, hLaneEq, List.length_append]; dsimp [d0]; omega, ?_, ?_⟩
    · rw [hLaneEq]
      exact memBits_append (memBits_congr hBits0 fun a ha1 ha2 => hFrLMid a ha1 ha2) hBitsL
    · intro a ha
      rcases ha with hlt | hge
      · exact (hFrLBelow a hlt).trans (hFr0 a (Or.inl (by omega)))
      · rw [hLaneEq, List.length_append, ← Nat.add_assoc] at hge
        exact (hFrLAbove a hge).trans (hFr0 a (Or.inr (by omega)))
  intro ws
  induction ws with
  | nil =>
    intro sd tCur dCur z _ _ _ _ hrz _ _ _ _ hdz hzz _ _ _ _ _ _ _ _
    refine ⟨z, (ExecWithin.loop_exit ?_).mono (by simp), by simpa using hdz,
      memBits_nil z.mem dCur, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    change ¬z.regs zero < z.regs seedRem; rw [hzz, hrz]; simp
  | cons ow rest ih =>
    intro sd tCur dCur z hCz hOz hIz hTz hRz hSz hPz hR'z hWz hDz hZz
      hdGe hBel hMemSd hSpecSd hTB hWCap hFT hFD
    have hgo : (Cond.lt zero seedRem).Holds z := by
      change z.regs zero < z.regs seedRem
      rw [hZz, hRz]
      simp
    have hRestLen : ((ow :: rest).flatMap encode).length =
        (encode ow).length + (rest.flatMap encode).length := by
      rw [List.flatMap_cons, List.length_append]
    let first : Fin (ow :: rest).length := ⟨0, Nat.zero_lt_succ _⟩
    have hSd0Mem : z.mem tCur = (sd first).1 ∧ z.mem (tCur + 1) = (sd first).2 := by
      have h := hMemSd first
      simp only [first, Nat.mul_zero, Nat.add_zero] at h
      simp only [List.length_cons] at hTB
      exact ⟨(hBel _ (by omega)).trans h.1, (hBel _ (by omega)).trans h.2⟩
    have hSpec0 : SeedSpec w cfg0 out0 inp0 winBuf0 cfg argTbl gateTbl prefBits
        (BitString.equivFin r s).val pref z.mem (sd first).1 (sd first).2 ow :=
      (hSpecSd first).of_agree hBel
    obtain ⟨z1, hRB, hC1, hO1, hI1, hT1, hRem1, hS1, hP1', hR1', hW1, hD1, hZ1,
      hBits1, hFr1Bel, hFr1Abv, hFr1Mid⟩ :=
      body_exec z hCz hOz hIz hTz hRz hSz hPz hR'z hWz hDz hZz hSd0Mem.1 hSd0Mem.2
        (readTable_of_agree hCfgMem hBelowCfg hBel)
        hTwoPow hNPos hArgLen hGateLen
        (fun i => ⟨(hBel _ (by have := i.isLt; omega)).trans (hArgMem i).1,
          (hBel _ (by have := i.isLt; omega)).trans (hArgMem i).2⟩)
        (fun i => ⟨(hBel _ (by have := i.isLt; omega)).trans (hGateMem i).1,
          (hBel _ (by have := i.isLt; omega)).trans (hGateMem i).2⟩)
        hPrefLen (memBits_congr hPrefMem (fun a _ ha => hBel a (by omega)))
        hBelowCfg hBelowArg hBelowGate hBelowPref hOutWin
        (fun win hw => by
          have := hWCap win (by rw [hw]; exact List.mem_cons_self ..); omega)
        (by omega)
        (hFT.of_le (by simp only [List.length_cons]; omega))
        (hFT.of_le (by simp only [List.length_cons]; omega))
        hFitN hFitPref (hFD.of_le (by
          rw [hRestLen]
          exact Nat.add_le_add_left (Nat.le_add_right ..) _)) h1 hSpec0
    have hMemRest (i : Fin rest.length) :
        x.mem (tCur + 2 + 2 * i.val) = (sd i.succ).1 ∧
        x.mem (tCur + 2 + 2 * i.val + 1) = (sd i.succ).2 := by
      rw [show tCur + 2 + 2 * i.val = tCur + 2 * i.succ.val by simp [Nat.mul_add]; omega]
      exact hMemSd i.succ
    obtain ⟨y, hRRest, hDy, hBitsRest, hFrRBel, hFrRAbv, hFrRMid⟩ :=
      ih (fun i => sd i.succ) (tCur + 2) (dCur + (encode ow).length) z1
        hC1 hO1 hI1 hT1 hRem1 hS1 hP1' hR1' hW1 hD1 hZ1
        (by omega) (fun a ha => (hFr1Bel a ha).trans (hBel a ha))
        hMemRest (fun i => hSpecSd i.succ)
        (by simp only [List.length_cons] at hTB; omega)
        (fun win hw => hWCap win (List.mem_cons_of_mem _ hw))
        (hFT.of_le (by simp only [List.length_cons]; omega))
        (hFD.of_le (by rw [hRestLen]; omega))
    refine ⟨y, (ExecWithin.loop_iter hgo hRB hRRest).mono (by
        simp only [List.map_cons, List.sum_cons]
        cases ow <;> simp [seedTicks] <;> omega),
      by rw [hDy, hRestLen]; omega, ?_, ?_, ?_, ?_⟩
    · rw [List.flatMap_cons]
      exact memBits_append (memBits_congr hBits1 fun a ha1 ha2 => hFrRMid a (by omega) ha2)
        hBitsRest
    · intro a ha; exact (hFrRBel a ha).trans (hFr1Bel a ha)
    · intro a ha; rw [hRestLen] at ha
      apply (hFrRAbv a (by omega)).trans
      apply hFr1Abv
      change dCur + (encode ow).length ≤ a
      omega
    · intro a ha1 ha2
      exact (hFrRMid a ha1 (by omega)).trans
        (hFr1Mid a (by omega) ha2 fun win hw => by
          have := hWCap win (by rw [hw]; exact List.mem_cons_self ..); omega)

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
  have lo := h.recLo
  have hi := h.recHi
  have inArena {start len : ℕ} (hl : arenaBase ≤ start) (hr : start + len ≤ arenaBound)
      (a : ℕ) (ha : start ≤ a) (hb : a < start + len) : mem₂ a = mem₁ a :=
    hAr a (hl.trans ha) (hb.trans_le hr)
  constructor
  · constructor
    all_goals simp (disch := omega) only [BitsAt, WordsAt, hRec]
    · exact ⟨h.stored.pre.1, h.stored.pre.2.1,
        memBits_congr h.stored.pre.2.2 (inArena h.preLo h.preHi)⟩
    · exact ⟨h.stored.claims.1, h.stored.claims.2.1,
        fun i => (hOut _ (h.claimsHi i)).trans (h.stored.claims.2.2.1 i),
        h.stored.claims.2.2.2⟩
    · exact ⟨h.stored.mid.1, h.stored.mid.2.1,
        memBits_congr h.stored.mid.2.2 fun _ _ ha => hOut _ (ha.trans_le h.midHi)⟩
    · exact ⟨h.stored.adm.1, h.stored.adm.2.1,
        fun i => (inArena h.admLo h.admHi _ (Nat.le_add_right ..) (by simp)).trans
          (h.stored.adm.2.2.1 i), h.stored.adm.2.2.2⟩
    · exact ⟨h.stored.post.1, h.stored.post.2.1,
        memBits_congr h.stored.post.2.2 fun _ _ ha => hOut _ (ha.trans_le h.postHi)⟩
    · exact ⟨h.stored.recv.1, h.stored.recv.2.1,
        memBits_congr h.stored.recv.2.2 (inArena h.recvLo h.recvHi)⟩
  · exact lo
  · exact hi.trans hRecLe
  all_goals simp (disch := omega) only [hRec]
  · exact h.preLo
  · exact h.preHi.trans hArLe
  · exact h.claimsHi
  · exact h.midHi
  · exact h.admLo
  · exact h.admHi.trans hArLe
  · exact h.postHi
  · exact h.recvLo
  · exact h.recvHi.trans hArLe

private theorem stepInit_exec {w hdr0 lamIdx baseTbl0 : ℕ} {gcfg : GatherCfg} (x : Data 48)
    (hHdr : x.regs hdrBase = hdr0) (hLam : x.regs basePtr = lamIdx)
    (hGcfg : ∀ i : Fin 23, x.mem (hdr0 + i.val) = gcfg.toList[i.val]!)
    (hLayout : x.mem (gcfg.layoutTblPtr + lamIdx) = baseTbl0)
    (hFitHdr : Fits w (hdr0 + 23)) (hFitLam : Fits w (gcfg.layoutTblPtr + lamIdx)) :
    ∃ z, ExecWithin w stepInit x z 20 ∧ z.mem = x.mem ∧
      z.regs hdrBase = hdr0 ∧ z.regs basePtr = baseTbl0 ∧ z.regs bRem = gcfg.outB ∧
      z.regs twoPowR = gcfg.twoPowR ∧ z.regs curRec = gcfg.recsBase ∧ z.regs idxCur = 0 ∧
      z.regs arenaPtr = gcfg.arenaBase ∧ z.regs zero = 0 ∧ z.regs one = 1 := by
  have hRec : x.mem (hdr0 + 13) = gcfg.recsBase := hGcfg 13
  have hAr : x.mem (hdr0 + 14) = gcfg.arenaBase := hGcfg 14
  have hTbl : x.mem (hdr0 + 15) = gcfg.layoutTblPtr := hGcfg 15
  have hCount : x.mem (hdr0 + 16) = gcfg.outB := hGcfg 16
  have hPow : x.mem (hdr0 + 17) = gcfg.twoPowR := hGcfg 17
  wram_exec [stepInit, stepInit1, stepInit2, hHdr, hLam, hRec, hAr, hTbl, hLayout, hCount, hPow]
  wram_simp [hHdr]

private theorem stepEmitHalo_exec {w hdr0 bPtr bRemV sNum twoPowV recCur idxV arCur : ℕ}
    {gcfg : GatherCfg} {be : BaseEntry} {haloEntries : List (ℕ × ℕ × ℕ)} (z : Data 48)
    (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = bPtr) (hBR : z.regs bRem = bRemV)
    (hS : z.regs sCur = sNum) (hTR : z.regs twoPowR = twoPowV) (hCR : z.regs curRec = recCur)
    (hI : z.regs idxCur = idxV) (hA : z.regs arenaPtr = arCur)
    (hZ : z.regs zero = 0) (hO : z.regs one = 1)
    (hGcfg1 : z.mem (hdr0 + 1) = gcfg.cBBase)
    (hBe4 : z.mem (bPtr + 4) = be.haloTblPtr) (hBe5 : z.mem (bPtr + 5) = be.haloLen)
    (hHaloLen : haloEntries.length = be.haloLen)
    (hHaloMem : ∀ i : Fin haloEntries.length,
      z.mem (be.haloTblPtr + 3 * i.val) = haloEntries[i.val].1 ∧
      z.mem (be.haloTblPtr + 3 * i.val + 1) = haloEntries[i.val].2.1 ∧
      z.mem (be.haloTblPtr + 3 * i.val + 2) = haloEntries[i.val].2.2)
    (hFitHdr : Fits w (hdr0 + 23)) (hFitBase : Fits w (bPtr + 7))
    (hFitRec : Fits w (recCur + 12))
    (hFitHaloTbl : Fits w (be.haloTblPtr + 3 * haloEntries.length))
    (hFitAr : Fits w (arCur + haloEntries.length))
    (hFitXor : ∀ e ∈ haloEntries, Fits w (e.2.1 ^^^ sNum))
    (hFitAddr : ∀ e ∈ haloEntries, Fits w (gcfg.cBBase + (e.1 + (e.2.1 ^^^ sNum) * e.2.2)))
    (hTblBelow : be.haloTblPtr + 3 * haloEntries.length ≤ arCur)
    (hCBBelow : ∀ e ∈ haloEntries, gcfg.cBBase + (e.1 + (e.2.1 ^^^ sNum) * e.2.2) < arCur)
    (hRecBelow : recCur + 12 ≤ arCur) :
    ∃ y, ExecWithin w stepEmitHalo z y (GatherHalo.ticks haloEntries.length + 17) ∧
      y.regs hdrBase = hdr0 ∧ y.regs basePtr = bPtr ∧ y.regs bRem = bRemV ∧
      y.regs sCur = sNum ∧ y.regs twoPowR = twoPowV ∧ y.regs curRec = recCur ∧
      y.regs idxCur = idxV ∧ y.regs arenaPtr = arCur + haloEntries.length ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧
      y.mem (recCur + 6) = arCur ∧ y.mem (recCur + 7) = arCur + haloEntries.length ∧
      (∀ i : Fin haloEntries.length,
        y.mem (arCur + i.val) =
          z.mem (gcfg.cBBase +
            (haloEntries[i.val].1 + (haloEntries[i.val].2.1 ^^^ sNum) * haloEntries[i.val].2.2))) ∧
      (∀ a, a ≠ recCur + 6 → a ≠ recCur + 7 →
        (a < arCur ∨ arCur + haloEntries.length ≤ a) → y.mem a = z.mem a) := by
  have hFit1 : Fits w 1 := hFitHdr.of_le (by omega)
  rw [← hHaloLen] at hBe5
  unfold stepEmitHalo
  wram_exec [prepHalo, hH, hB, hS, hA, hO, hGcfg1, hBe4, hBe5]
  wram_call (GatherHalo.exec be.haloTblPtr gcfg.cBBase sNum arCur haloEntries
    (hDisjTbl := Or.inl hTblBelow) (hDisjCB := fun e he => Or.inl (hCBBelow e he)))
    renamed with y ⟨⟨hd, out, frame⟩, regs⟩
  wram_exec * [storeHalo, hd]
  wram_simp *
  constructor
  · intro i
    wram_simp [out i]
  · intro a h6 h7 ha
    wram_simp [frame a ha]

private theorem stepEmitRecv_exec {w hdr0 bPtr bRemV sNum twoPowV recCur idxV arCur : ℕ}
    {gcfg : GatherCfg} {be : BaseEntry} {recvEntries : List (ℕ × ℕ)}
    {dirBits payBits : ℕ → List Bool} {wFn stFn : ℕ → ℕ} (z : Data 48)
    (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = bPtr) (hBR : z.regs bRem = bRemV)
    (hS : z.regs sCur = sNum) (hTR : z.regs twoPowR = twoPowV) (hCR : z.regs curRec = recCur)
    (hI : z.regs idxCur = idxV) (hA : z.regs arenaPtr = arCur)
    (hZ : z.regs zero = 0) (hO : z.regs one = 1)
    (hGcfg2 : z.mem (hdr0 + 2) = gcfg.dirBase) (hGcfg3 : z.mem (hdr0 + 3) = gcfg.payBase)
    (hGcfg4 : z.mem (hdr0 + 4) = gcfg.widthArr) (hGcfg5 : z.mem (hdr0 + 5) = gcfg.startArr)
    (hGcfg20 : z.mem (hdr0 + 20) = gcfg.qDir) (hGcfg21 : z.mem (hdr0 + 21) = gcfg.recvCount)
    (hBe6 : z.mem (bPtr + 6) = be.recvTblPtr)
    (hRecvLen : recvEntries.length = gcfg.recvCount)
    (hRecvMem : ∀ i : Fin recvEntries.length,
      z.mem (be.recvTblPtr + 2 * i.val) = recvEntries[i.val].1 ∧
      z.mem (be.recvTblPtr + 2 * i.val + 1) = recvEntries[i.val].2)
    (hDirLen : ∀ e ∈ recvEntries, (dirBits (e.1 + (e.2 ^^^ sNum))).length = gcfg.qDir)
    (hPayLen : ∀ e ∈ recvEntries,
      (payBits (e.1 + (e.2 ^^^ sNum))).length = wFn (e.1 + (e.2 ^^^ sNum)))
    (hDirMem : ∀ e ∈ recvEntries,
      MemBits z.mem (gcfg.dirBase + (e.1 + (e.2 ^^^ sNum)) * gcfg.qDir)
        (dirBits (e.1 + (e.2 ^^^ sNum))))
    (hPayMem : ∀ e ∈ recvEntries,
      MemBits z.mem (gcfg.payBase + stFn (e.1 + (e.2 ^^^ sNum)))
        (payBits (e.1 + (e.2 ^^^ sNum))))
    (hWMem : ∀ e ∈ recvEntries, z.mem (gcfg.widthArr + (e.1 + (e.2 ^^^ sNum))) =
      wFn (e.1 + (e.2 ^^^ sNum)))
    (hStMem : ∀ e ∈ recvEntries, z.mem (gcfg.startArr + (e.1 + (e.2 ^^^ sNum))) =
      stFn (e.1 + (e.2 ^^^ sNum)))
    (hFitHdr : Fits w (hdr0 + 23)) (hFitBase : Fits w (bPtr + 7))
    (hFitRec : Fits w (recCur + 12)) (hFitIdx : Fits w (idxV + 1)) (hFitS : Fits w (sNum + 1))
    (hFitRecvTbl : Fits w (be.recvTblPtr + 2 * recvEntries.length))
    (hFitDir : ∀ e ∈ recvEntries,
      Fits w (gcfg.dirBase + (e.1 + (e.2 ^^^ sNum)) * gcfg.qDir + gcfg.qDir))
    (hFitPay : ∀ e ∈ recvEntries,
      Fits w (gcfg.payBase + stFn (e.1 + (e.2 ^^^ sNum)) + wFn (e.1 + (e.2 ^^^ sNum))))
    (hFitArr : ∀ e ∈ recvEntries,
      Fits w (gcfg.widthArr + (e.1 + (e.2 ^^^ sNum))) ∧
      Fits w (gcfg.startArr + (e.1 + (e.2 ^^^ sNum))))
    (hFitArc : ∀ e ∈ recvEntries, Fits w (e.1 + (e.2 ^^^ sNum)))
    (hFitAr : Fits w (arCur + (recvEntries.flatMap fun e =>
      dirBits (e.1 + (e.2 ^^^ sNum)) ++ payBits (e.1 + (e.2 ^^^ sNum))).length))
    (hTblBelow : be.recvTblPtr + 2 * recvEntries.length ≤ arCur)
    (hDirBelow : ∀ e ∈ recvEntries,
      gcfg.dirBase + (e.1 + (e.2 ^^^ sNum)) * gcfg.qDir + gcfg.qDir ≤ arCur)
    (hPayBelow : ∀ e ∈ recvEntries,
      gcfg.payBase + stFn (e.1 + (e.2 ^^^ sNum)) + wFn (e.1 + (e.2 ^^^ sNum)) ≤ arCur)
    (hArrBelow : ∀ e ∈ recvEntries,
      gcfg.widthArr + (e.1 + (e.2 ^^^ sNum)) < arCur ∧
      gcfg.startArr + (e.1 + (e.2 ^^^ sNum)) < arCur)
    (hRecBelow : recCur + 12 ≤ arCur) :
    let outBits := recvEntries.flatMap fun e =>
      dirBits (e.1 + (e.2 ^^^ sNum)) ++ payBits (e.1 + (e.2 ^^^ sNum))
    let ws := recvEntries.map fun e => wFn (e.1 + (e.2 ^^^ sNum))
    ∃ y, ExecWithin w stepEmitRecv z y (GatherRecv.ticks gcfg.qDir ws + 34) ∧
      y.regs hdrBase = hdr0 ∧ y.regs basePtr = bPtr ∧ y.regs bRem = bRemV ∧
      y.regs sCur = sNum + 1 ∧ y.regs twoPowR = twoPowV ∧ y.regs curRec = recCur + 12 ∧
      y.regs idxCur = idxV + 1 ∧ y.regs arenaPtr = arCur + outBits.length ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧
      y.mem (recCur + 10) = arCur ∧ y.mem (recCur + 11) = arCur + outBits.length ∧
      MemBits y.mem arCur outBits ∧
      (∀ a, a ≠ recCur + 10 → a ≠ recCur + 11 →
        (a < arCur ∨ arCur + outBits.length ≤ a) → y.mem a = z.mem a) := by
  dsimp only
  have hFit1 : Fits w 1 := hFitHdr.of_le (by omega)
  rw [← hRecvLen] at hGcfg21
  unfold stepEmitRecv
  wram_exec [prepRecv1, prepRecv2, hH, hB, hS, hA, hGcfg2, hGcfg3, hGcfg4, hGcfg5,
    hGcfg20, hGcfg21, hBe6]
  wram_call (GatherRecv.exec be.recvTblPtr gcfg.dirBase gcfg.payBase gcfg.widthArr gcfg.startArr
    gcfg.qDir sNum arCur recvEntries dirBits payBits wFn stFn)
    renamed with y ⟨⟨hd, bits, frame⟩, regs⟩
  wram_exec * [storeRecvAdvance, hd]
  wram_simp *
  constructor
  · intro i
    simp only [Function.update_of_ne (by omega : arCur + i.val ≠ recCur + 11),
      Function.update_of_ne (by omega : arCur + i.val ≠ recCur + 10)]
    exact bits i
  · intro a h10 h11 ha
    wram_simp [frame a ha]

private theorem stepEmitLane_exec
    {w hdr0 bPtr bRemV twoPowV recCur idxV arCur : ℕ}
    {gcfg : GatherCfg} {be : BaseEntry} {wcfg : WindowCfg}
    {argTbl gateTbl seeds : List (ℕ × ℕ)} {prefBits : List Bool}
    {s : BitString gcfg.rVal} {wps : List (Option FreeWindowParams)} (z : Data 48)
    (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = bPtr) (hBR : z.regs bRem = bRemV)
    (hS : z.regs sCur = (BitString.equivFin gcfg.rVal s).val)
    (hTR : z.regs twoPowR = twoPowV) (hCR : z.regs curRec = recCur)
    (hI : z.regs idxCur = idxV) (hA : z.regs arenaPtr = arCur)
    (hZ : z.regs zero = 0) (hO : z.regs one = 1)
    (hGcfg6 : z.mem (hdr0 + 6) = gcfg.inputBase)
    (hGcfg7 : z.mem (hdr0 + 7) = gcfg.winCfgBase)
    (hGcfg8 : z.mem (hdr0 + 8) = gcfg.outFrame)
    (hGcfg9 : z.mem (hdr0 + 9) = gcfg.winBuf)
    (hGcfg10 : z.mem (hdr0 + 10) = gcfg.laneBuf)
    (hGcfg18 : z.mem (hdr0 + 18) = gcfg.rVal)
    (hGcfg19 : z.mem (hdr0 + 19) = gcfg.prefZeros)
    (hBe2 : z.mem (bPtr + 2) = be.seedTblPtr) (hBe3 : z.mem (bPtr + 3) = be.seedCount)
    (hSeedsLen : seeds.length = wps.length) (hSeedCnt : wps.length = be.seedCount)
    (hSeedsMem : ∀ i : Fin wps.length,
      z.mem (be.seedTblPtr + 2 * i.val) = seeds[i.val]!.1 ∧
      z.mem (be.seedTblPtr + 2 * i.val + 1) = seeds[i.val]!.2)
    (hSeedsSpec : ∀ i : Fin wps.length,
      WriteLocalJobLane.SeedSpec w gcfg.winCfgBase gcfg.outFrame gcfg.inputBase gcfg.winBuf
        wcfg argTbl gateTbl prefBits (BitString.equivFin gcfg.rVal s).val gcfg.prefZeros
        z.mem seeds[i.val]!.1 seeds[i.val]!.2 wps[i.val])
    (hWcfgMem : ∀ i : Fin 20, z.mem (gcfg.winCfgBase + i.val) = wcfg.toList[i.val]!)
    (hTwoPowD : wcfg.twoPowDSub1 = 2 ^ wcfg.dSub1) (hNPos : 0 < wcfg.nVal)
    (hArgLen : argTbl.length = wcfg.dSub1) (hGateLen : gateTbl.length = wcfg.dSub1)
    (hArgMem : ∀ i : Fin argTbl.length,
      z.mem (wcfg.argTblPtr + 2 * i.val) = argTbl[i.val].1 ∧
      z.mem (wcfg.argTblPtr + 2 * i.val + 1) = argTbl[i.val].2)
    (hGateMem : ∀ i : Fin gateTbl.length,
      z.mem (wcfg.gateTblPtr + 2 * i.val) = gateTbl[i.val].1 ∧
      z.mem (wcfg.gateTblPtr + 2 * i.val + 1) = gateTbl[i.val].2)
    (hPrefLen : wcfg.winConstLen = prefBits.length)
    (hPrefMem : MemBits z.mem wcfg.winConstPtr prefBits)
    (hBelowSeeds : be.seedTblPtr + 2 * wps.length ≤ gcfg.outFrame)
    (hBelowWcfg : gcfg.winCfgBase + 20 ≤ gcfg.outFrame)
    (hBelowArg : wcfg.argTblPtr + 2 * argTbl.length ≤ gcfg.outFrame)
    (hBelowGate : wcfg.gateTblPtr + 2 * gateTbl.length ≤ gcfg.outFrame)
    (hBelowPref : wcfg.winConstPtr + prefBits.length ≤ gcfg.outFrame)
    (hOutWin : gcfg.outFrame + 8 ≤ gcfg.winBuf)
    (hWinLane0 : gcfg.winBuf ≤ gcfg.laneBuf)
    (hWinCap : ∀ win, some win ∈ wps →
      gcfg.winBuf + (eFreeWindowParamsBin win).length ≤ gcfg.laneBuf)
    (hFitHdr : Fits w (hdr0 + 23)) (hFitBase : Fits w (bPtr + 7))
    (hFitS : Fits w (BitString.equivFin gcfg.rVal s).val)
    (hFitSeeds : Fits w (be.seedTblPtr + 2 * wps.length))
    (hFitN : Fits w wcfg.nVal)
    (hFitPref : Fits w (wcfg.winConstPtr + prefBits.length))
    (hFitLaneBuf :
      let lane : LocalJobLane := ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps⟩
      Fits w (gcfg.laneBuf + (eLocalJobLane lane).length)) :
    let lane : LocalJobLane := ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps⟩
    ∃ y, ExecWithin w stepEmitLane z y
        (WriteLocalJobLane.ticks gcfg.prefZeros gcfg.rVal wcfg.dSub1 prefBits.length wps + 28) ∧
      y.regs hdrBase = hdr0 ∧ y.regs basePtr = bPtr ∧ y.regs bRem = bRemV ∧
      y.regs sCur = (BitString.equivFin gcfg.rVal s).val ∧ y.regs twoPowR = twoPowV ∧
      y.regs curRec = recCur ∧ y.regs idxCur = idxV ∧ y.regs arenaPtr = arCur ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧
      y.regs c9 = gcfg.laneBuf + (eLocalJobLane lane).length ∧
      MemBits y.mem gcfg.laneBuf (eLocalJobLane lane) ∧
      (∀ a, a < gcfg.outFrame ∨ gcfg.laneBuf + (eLocalJobLane lane).length ≤ a →
        y.mem a = z.mem a) := by
  dsimp only
  have hFit2 : Fits w 2 := hFitHdr.of_le (by omega)
  rw [← hSeedCnt] at hBe3
  unfold stepEmitLane
  wram_exec [prepLane1, prepLane2, hH, hB, hS, hGcfg6, hGcfg7, hGcfg8, hGcfg9, hGcfg10,
    hGcfg18, hGcfg19, hBe2, hBe3]
  wram_call (WriteLocalJobLane.exec (cfg0 := gcfg.winCfgBase) (out0 := gcfg.outFrame)
    (inp0 := gcfg.inputBase) (tbl0 := be.seedTblPtr) (pref := gcfg.prefZeros)
    (winBuf0 := gcfg.winBuf) (dst0 := gcfg.laneBuf) (cfg := wcfg)
    (argTbl := argTbl) (gateTbl := gateTbl) (prefBits := prefBits) (s := s)
    (seeds := seeds) (wps := wps)) renamed with y ⟨⟨hd, bits, frame⟩, regs⟩
  wram_simp *
  exact ⟨le_rfl, bits, frame⟩

private theorem stepCopyPre_exec
    {w hdr0 bPtr bRemV sNum twoPowV recCur idxV arCur : ℕ}
    {gcfg : GatherCfg} {be : BaseEntry}
    {baseObj : LocalJobBase} {lane : LocalJobLane} (z3 : Data 48)
    (hH3 : z3.regs hdrBase = hdr0) (hB3 : z3.regs basePtr = bPtr) (hBR3 : z3.regs bRem = bRemV)
    (hS3 : z3.regs sCur = sNum) (hTR3 : z3.regs twoPowR = twoPowV)
    (hCR3 : z3.regs curRec = recCur) (hI3 : z3.regs idxCur = idxV)
    (hA3 : z3.regs arenaPtr = arCur) (hZ3 : z3.regs zero = 0) (hO3 : z3.regs one = 1)
    (hc9_3 : z3.regs c9 = gcfg.laneBuf + (eLocalJobLane lane).length)
    (hG10_3 : z3.mem (hdr0 + 10) = gcfg.laneBuf)
    (hBe0_3 : z3.mem bPtr = be.baseTagPtr) (hBe1_3 : z3.mem (bPtr + 1) = be.baseTagLen)
    (hBaseTagLen : be.baseTagLen =
      (tagged (Cslib.Encoding.delimit (eLocalJobBase baseObj))).length)
    (hBaseTagMem : MemBits z3.mem be.baseTagPtr
      (tagged (Cslib.Encoding.delimit (eLocalJobBase baseObj))))
    (hLaneMem : MemBits z3.mem gcfg.laneBuf (eLocalJobLane lane))
    (hBelowBaseTag : be.baseTagPtr + be.baseTagLen ≤ arCur)
    (hBelowHdr : hdr0 + 23 ≤ arCur)
    (hLaneAr : gcfg.laneBuf + (eLocalJobLane lane).length ≤ arCur)
    (hFitHdr : Fits w (hdr0 + 23)) (hFitBase : Fits w (bPtr + 7))
    (hFitBaseTag : Fits w (be.baseTagPtr + be.baseTagLen))
    (hFitLaneBuf : Fits w (gcfg.laneBuf + (eLocalJobLane lane).length))
    (hFitAr : Fits w (arCur + (Cslib.Encoding.delimit (eLocalJobStatic (baseObj, lane))).length)) :
    let preBits := Cslib.Encoding.delimit (eLocalJobStatic (baseObj, lane))
    ∃ y, ExecWithin w stepCopyPre z3 y
        (CopyBits.ticks be.baseTagLen + CopyDelimitedBits.ticks (eLocalJobLane lane).length + 13) ∧
      y.regs hdrBase = hdr0 ∧ y.regs basePtr = bPtr ∧ y.regs bRem = bRemV ∧
      y.regs sCur = sNum ∧ y.regs twoPowR = twoPowV ∧ y.regs curRec = recCur ∧
      y.regs idxCur = idxV ∧ y.regs arenaPtr = arCur ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
      y.regs t0 = arCur ∧ y.regs c1 = arCur + preBits.length ∧
      MemBits y.mem arCur preBits ∧
      (∀ a, a < arCur ∨ arCur + preBits.length ≤ a → y.mem a = z3.mem a) := by
  dsimp only
  rw [delimit_eLocalJobStatic, List.length_append, ← hBaseTagLen, ← Nat.add_assoc] at hFitAr ⊢
  rw [length_delimit] at hFitAr
  have hFit1 : Fits w 1 := hFitHdr.of_le (by omega)
  have hFitL : Fits w (eLocalJobLane lane).length := hFitLaneBuf.of_le (Nat.le_add_left ..)
  unfold stepCopyPre
  wram_exec [prepCopyBase, hH3, hB3, hA3, hO3, hc9_3, hG10_3, hBe0_3, hBe1_3]
  wram_call (CopyBits.exec_dst be.baseTagPtr arCur be.baseTagLen (hDisj := Or.inl hBelowBaseTag))
    renamed with y ⟨⟨hd, copied, hFr⟩, regs⟩
  have header : y.mem (hdr0 + 10) = gcfg.laneBuf :=
    (hFr _ (Or.inl (by omega))).trans hG10_3
  have laneBits : MemBits y.mem gcfg.laneBuf (eLocalJobLane lane) :=
    memBits_congr hLaneMem fun a _ ha => hFr a (Or.inl (by omega))
  wram_exec * [prepCopyLane, header]
  wram_call (CopyDelimitedBits.exec gcfg.laneBuf (arCur + be.baseTagLen) (eLocalJobLane lane)
    (hDisj := Or.inl (hLaneAr.trans (Nat.le_add_right ..))))
    renamed with z ⟨⟨hd', bits, frame⟩, regs'⟩
  refine ⟨by omega, ?_⟩
  wram_simp *
  constructor
  · refine memBits_append ?_ (by rw [← hBaseTagLen]; exact bits)
    intro i
    have hi : i.val < be.baseTagLen := by
      rw [hBaseTagLen]
      exact i.isLt
    exact (frame _ (Or.inl (by omega))).trans ((copied i.val hi).trans (hBaseTagMem i))
  · intro a ha
    exact (frame a (by omega)).trans (hFr a (by omega))

private theorem stepEmitPreRec_exec
    {w hdr0 bPtr bRemV sNum twoPowV recCur idxV arCur arEnd : ℕ}
    {gcfg : GatherCfg} (z : Data 48)
    (hH : z.regs hdrBase = hdr0) (hB : z.regs basePtr = bPtr) (hBR : z.regs bRem = bRemV)
    (hS : z.regs sCur = sNum) (hTR : z.regs twoPowR = twoPowV) (hCR : z.regs curRec = recCur)
    (hI : z.regs idxCur = idxV) (hZ : z.regs zero = 0) (hO : z.regs one = 1)
    (ht0 : z.regs t0 = arCur) (hc1 : z.regs c1 = arEnd)
    (hGcfg0 : z.mem hdr0 = gcfg.cABase)
    (hGcfg11 : z.mem (hdr0 + 11) = gcfg.midPtr)
    (hGcfg12 : z.mem (hdr0 + 12) = gcfg.postPtr)
    (hGcfg22 : z.mem (hdr0 + 22) = gcfg.claimsSpan)
    (hBelowHdr : hdr0 + 23 ≤ recCur)
    (hFitHdr : Fits w (hdr0 + 23)) (hFitRec : Fits w (recCur + 12))
    (hFitClaims : Fits w (gcfg.cABase + idxV + gcfg.claimsSpan))
    (hFitMid : Fits w (gcfg.midPtr + 2)) (hFitPost : Fits w (gcfg.postPtr + 3)) :
    ∃ y, ExecWithin w stepEmitPreRec z y 34 ∧
      y.regs hdrBase = hdr0 ∧ y.regs basePtr = bPtr ∧ y.regs bRem = bRemV ∧
      y.regs sCur = sNum ∧ y.regs twoPowR = twoPowV ∧ y.regs curRec = recCur ∧
      y.regs idxCur = idxV ∧ y.regs arenaPtr = arEnd ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
      y.mem recCur = arCur ∧ y.mem (recCur + 1) = arEnd ∧
      y.mem (recCur + 2) = gcfg.cABase + idxV ∧
      y.mem (recCur + 3) = gcfg.cABase + idxV + gcfg.claimsSpan ∧
      y.mem (recCur + 4) = gcfg.midPtr ∧ y.mem (recCur + 5) = gcfg.midPtr + 2 ∧
      y.mem (recCur + 8) = gcfg.postPtr ∧ y.mem (recCur + 9) = gcfg.postPtr + 3 ∧
      ∀ a, a < recCur ∨ a = recCur + 6 ∨ a = recCur + 7 ∨ recCur + 10 ≤ a →
        y.mem a = z.mem a := by
  wram_exec [stepEmitPreRec, storePreClaims, storeMid, storePost, hH, hCR, hI, hO,
    ht0, hc1, hGcfg0, hGcfg11, hGcfg12, hGcfg22]
  wram_simp *
  intro a ha
  wram_simp

/-- The `SegmentIssuer.Segments` record assembled by `LocalDirectoryGather` for `(b, s)`. -/
def jobSeg (gcfg : GatherCfg) (baseObj : LocalJobBase)
    (haloEntries : List (ℕ × ℕ × ℕ)) (recvEntries : List (ℕ × ℕ))
    (wps : List (Option FreeWindowParams)) (claims : List ℕ)
    (dirBits payBits : ℕ → List Bool) (mem : ℕ → ℕ) (s : BitString gcfg.rVal) : Segments :=
  let sNum := (BitString.equivFin gcfg.rVal s).val
  let lane : LocalJobLane := ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps⟩
  let haloWords := haloEntries.map fun e => mem (gcfg.cBBase + (e.1 + (e.2.1 ^^^ sNum) * e.2.2))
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
    mem ((baseEntries b).haloTblPtr + 3 * i.val) = (haloEntries b)[i.val].1 ∧
    mem ((baseEntries b).haloTblPtr + 3 * i.val + 1) = (haloEntries b)[i.val].2.1 ∧
    mem ((baseEntries b).haloTblPtr + 3 * i.val + 2) = (haloEntries b)[i.val].2.2
  haloValFit : ∀ b s, ∀ e ∈ haloEntries b,
    Fits w (mem (gcfg.cBBase + (e.1 + (e.2.1 ^^^ (BitString.equivFin gcfg.rVal s).val) * e.2.2)))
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
    gcfg.cBBase + (e.1 + (e.2.1 ^^^ (BitString.equivFin gcfg.rVal s).val) * e.2.2) < gcfg.outFrame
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
    Fits w (e.2.1 ^^^ (BitString.equivFin gcfg.rVal s).val)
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
  have hk : k < c.twoPowR := by
    rw [twoPow]
    exact (BitString.equivFin c.rVal s).isLt
  have hi : i < c.outB * c.twoPowR := by
    have h := Nat.mul_le_mul_right c.twoPowR b.isLt
    rw [Nat.succ_mul] at h
    omega
  exact ⟨hk, hi, by omega⟩

private theorem stepEmitPre_exec
    {w hdr0 baseTbl0 bRemV arCur : ℕ}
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
    {mem0 : ℕ → ℕ}
    (spec : GatherSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
      seeds haloEntries recvEntries wps claims dirBits payBits wFn stFn mem0)
    (b : Fin gcfg.outB) (s : BitString gcfg.rVal) (z : Data 48)
    (hH : z.regs hdrBase = hdr0)
    (hB : z.regs basePtr = baseTbl0 + 7 * b.val)
    (hBR : z.regs bRem = bRemV)
    (hS : z.regs sCur = (BitString.equivFin gcfg.rVal s).val)
    (hTR : z.regs twoPowR = gcfg.twoPowR)
    (hCR : z.regs curRec =
      gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val))
    (hI : z.regs idxCur = b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val)
    (hA : z.regs arenaPtr = arCur)
    (hZ : z.regs zero = 0) (hO : z.regs one = 1)
    (hArGe : gcfg.arenaBase ≤ arCur)
    (hBel : ∀ a, a < gcfg.outFrame → z.mem a = mem0 a)
    (hFitArPre :
      let lane : LocalJobLane := ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩
      Fits w (arCur + (Cslib.Encoding.delimit (eLocalJobStatic (baseObjs b, lane))).length)) :
    let sNum := (BitString.equivFin gcfg.rVal s).val
    let idx := b.val * gcfg.twoPowR + sNum
    let recCur := gcfg.recsBase + 12 * idx
    let lane : LocalJobLane := ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩
    let preBits := Cslib.Encoding.delimit (eLocalJobStatic (baseObjs b, lane))
    ∃ z3, ExecWithin w stepEmitPre z z3
        (WriteLocalJobLane.ticks gcfg.prefZeros gcfg.rVal wcfg.dSub1 prefBits.length (wps b s) +
          CopyBits.ticks (baseEntries b).baseTagLen +
          CopyDelimitedBits.ticks (eLocalJobLane lane).length + 75) ∧
      z3.regs hdrBase = hdr0 ∧ z3.regs basePtr = baseTbl0 + 7 * b.val ∧ z3.regs bRem = bRemV ∧
      z3.regs sCur = sNum ∧ z3.regs twoPowR = gcfg.twoPowR ∧ z3.regs curRec = recCur ∧
      z3.regs idxCur = idx ∧ z3.regs arenaPtr = arCur + preBits.length ∧
      z3.regs zero = 0 ∧ z3.regs one = 1 ∧
      z3.mem recCur = arCur ∧ z3.mem (recCur + 1) = arCur + preBits.length ∧
      z3.mem (recCur + 2) = gcfg.cABase + idx ∧
      z3.mem (recCur + 3) = gcfg.cABase + idx + gcfg.claimsSpan ∧
      z3.mem (recCur + 4) = gcfg.midPtr ∧ z3.mem (recCur + 5) = gcfg.midPtr + 2 ∧
      z3.mem (recCur + 8) = gcfg.postPtr ∧ z3.mem (recCur + 9) = gcfg.postPtr + 3 ∧
      MemBits z3.mem arCur preBits ∧
      (∀ a, a < gcfg.outFrame → z3.mem a = z.mem a) ∧
      (∀ a, gcfg.recsBase ≤ a → a < recCur → z3.mem a = z.mem a) ∧
      (∀ a, gcfg.arenaBase ≤ a → a < arCur → z3.mem a = z.mem a) ∧
      (∀ a, arCur + preBits.length ≤ a → z3.mem a = z.mem a) := by
  dsimp only
  set sNum := (BitString.equivFin gcfg.rVal s).val
  set idx := b.val * gcfg.twoPowR + sNum
  set recCur := gcfg.recsBase + 12 * idx
  set lane : LocalJobLane := ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩
  set preBits := Cslib.Encoding.delimit (eLocalJobStatic (baseObjs b, lane))
  obtain ⟨hsLt, _, hRecAr⟩ : sNum < gcfg.twoPowR ∧ idx < gcfg.outB * gcfg.twoPowR ∧
      recCur + 12 ≤ gcfg.arenaBase := record_bounds spec.twoPow spec.recsAr b s
  have hOutLane := spec.outWin.trans spec.winLane0
  have hLaneRec : gcfg.laneBuf + (eLocalJobLane lane).length ≤ gcfg.recsBase := spec.laneRecs b s
  have hBelowRec : gcfg.outFrame ≤ recCur := by dsimp only [recCur]; omega
  have hBelowHdr := spec.belowHdr
  have hBelowBaseTbl := spec.belowBaseTbl
  have hBelowBaseTag := spec.belowBaseTag b
  have hBelowSeeds : (baseEntries b).seedTblPtr + 2 * (wps b s).length ≤ gcfg.outFrame := by
    have := spec.belowSeeds b; rw [spec.seedsLen b s] at this; exact this
  have hBelowWcfg := spec.belowWcfg
  have hBelowArg := spec.belowArg
  have hBelowGate := spec.belowGate
  have hBelowPref := spec.belowPref
  have hBelowMid := spec.belowMid
  have hBelowPost := spec.belowPost
  have hFitHdr : Fits w (hdr0 + 23) := hFitArPre.of_le (by omega)
  have hFitBase : Fits w (baseTbl0 + 7 * b.val + 7) :=
    hFitArPre.of_le (by have := b.isLt; omega)
  have hFitRec : Fits w (recCur + 12) := hFitArPre.of_le (by omega)
  have hFitLaneBuf : Fits w (gcfg.laneBuf + (eLocalJobLane lane).length) :=
    hFitArPre.of_le (by omega)
  have belowBase : baseTbl0 + 7 * b.val + 7 ≤ gcfg.outFrame := by omega
  have hdr := readTable_of_agree spec.gcfgMem hBelowHdr hBel
  have base := readTable_of_agree (spec.baseMem b) belowBase hBel
  obtain ⟨z1, hRLane, hH1, hB1, hBR1, hS1, hTR1, hCR1, hI1, hA1, hZ1, hO1, hc9_1,
    hLaneBits1, hFr1⟩ :=
    stepEmitLane_exec (w := w) (gcfg := gcfg) (be := baseEntries b) (wcfg := wcfg)
      (argTbl := argTbl) (gateTbl := gateTbl) (seeds := seeds b) (prefBits := prefBits)
      (s := s) (wps := wps b s) z hH hB hBR hS hTR hCR hI hA hZ hO
      (hdr 6) (hdr 7) (hdr 8) (hdr 9) (hdr 10) (hdr 18) (hdr 19) (base 2) (base 3)
      (spec.seedsLen b s) (spec.seedCnt b s)
      (fun i => by
        have hi : i.val < (seeds b).length := by rw [spec.seedsLen b s]; exact i.isLt
        have hm := spec.seedsMem b ⟨i.val, hi⟩
        exact ⟨(hBel _ (by omega)).trans hm.1, (hBel _ (by omega)).trans hm.2⟩)
      (fun i => (spec.seedsSpec b s i).of_agree hBel)
      (readTable_of_agree spec.wcfgMem hBelowWcfg hBel)
      spec.twoPowD spec.nPos spec.argLen spec.gateLen
      (fun i => ⟨(hBel _ (by have := i.isLt; omega)).trans (spec.argMem i).1,
        (hBel _ (by have := i.isLt; omega)).trans (spec.argMem i).2⟩)
      (fun i => ⟨(hBel _ (by have := i.isLt; omega)).trans (spec.gateMem i).1,
        (hBel _ (by have := i.isLt; omega)).trans (spec.gateMem i).2⟩)
      spec.prefLen
      (memBits_congr spec.prefMem fun a _ ha => hBel a (by omega))
      hBelowSeeds hBelowWcfg hBelowArg hBelowGate hBelowPref
      spec.outWin spec.winLane0 (spec.winCap b s)
      hFitHdr hFitBase (spec.fitTwoPow.of_le hsLt.le)
      (hFitArPre.of_le (by omega)) spec.fitN (hFitArPre.of_le (by omega)) hFitLaneBuf
  have hBel1 : ∀ a, a < gcfg.outFrame → z1.mem a = mem0 a := fun a ha =>
    (hFr1 a (Or.inl ha)).trans (hBel a ha)
  have base1 := readTable_of_agree (spec.baseMem b) belowBase hBel1
  obtain ⟨z2, hRCopy, hH2, hB2, hBR2, hS2, hTR2, hCR2, hI2, hA2, hZ2, hO2, ht0_2, hc1_2,
    hPreBits2, hFr2⟩ :=
    stepCopyPre_exec (w := w) (gcfg := gcfg) (be := baseEntries b) (baseObj := baseObjs b)
      (lane := lane) z1 hH1 hB1 hBR1 hS1 hTR1 hCR1 hI1 hA1 hZ1 hO1 hc9_1
      (readTable_of_agree spec.gcfgMem hBelowHdr hBel1 10) (base1 0) (base1 1)
      (spec.baseTagLen b)
      (memBits_congr (spec.baseTagMem b) fun a _ ha => by
        rw [← spec.baseTagLen b] at ha; exact hBel1 a (by omega))
      hLaneBits1 (by omega) (by omega) (by omega)
      hFitHdr hFitBase (hFitArPre.of_le (by omega)) hFitLaneBuf hFitArPre
  have hBel2 : ∀ a, a < gcfg.outFrame → z2.mem a = mem0 a := fun a ha =>
    (hFr2 a (Or.inl (by omega))).trans (hBel1 a ha)
  have hdr2 := readTable_of_agree spec.gcfgMem hBelowHdr hBel2
  obtain ⟨z3, hRPreRec, hH3, hB3, hBR3, hS3, hTR3, hCR3, hI3, hA3, hZ3, hO3,
    hm3_0, hm3_1, hm3_2, hm3_3, hm3_4, hm3_5, hm3_8, hm3_9, hFr3⟩ :=
    stepEmitPreRec_exec (w := w) (gcfg := gcfg) z2
      hH2 hB2 hBR2 hS2 hTR2 hCR2 hI2 hZ2 hO2 ht0_2 hc1_2
      (hdr2 0) (hdr2 11) (hdr2 12) (hdr2 22)
      (by omega) hFitHdr hFitRec (spec.fitClaimsEnd b s)
      (hFitArPre.of_le (by omega)) (hFitArPre.of_le (by omega))
  have hFr1' : ∀ a, a < gcfg.outFrame ∨ gcfg.laneBuf + (eLocalJobLane lane).length ≤ a →
      z1.mem a = z.mem a := hFr1
  have hRecsAr : gcfg.recsBase + 12 * (gcfg.outB * gcfg.twoPowR) ≤ gcfg.arenaBase := spec.recsAr
  refine ⟨z3, (hRLane.seq (hRCopy.seq hRPreRec)).mono (by omega),
    hH3, hB3, hBR3, hS3, hTR3, hCR3, hI3, hA3, hZ3, hO3,
    hm3_0, hm3_1, hm3_2, hm3_3, hm3_4, hm3_5, hm3_8, hm3_9, ?_, ?_, ?_, ?_, ?_⟩
  · exact memBits_congr hPreBits2 fun a ha1 _ => hFr3 a (Or.inr (Or.inr (Or.inr (by omega))))
  · intro a ha
    exact (hFr3 a (Or.inl (by omega))).trans
      ((hFr2 a (Or.inl (by omega))).trans (hFr1' a (Or.inl ha)))
  · intro a ha1 ha2
    exact (hFr3 a (Or.inl ha2)).trans
      ((hFr2 a (Or.inl (by omega))).trans (hFr1' a (Or.inr (by omega))))
  · intro a ha1 ha2
    exact (hFr3 a (Or.inr (Or.inr (Or.inr (by omega))))).trans
      ((hFr2 a (Or.inl ha2)).trans (hFr1' a (Or.inr (by omega))))
  · intro a ha
    exact (hFr3 a (Or.inr (Or.inr (Or.inr (by omega))))).trans
      ((hFr2 a (Or.inr ha)).trans (hFr1' a (Or.inr (by omega))))

private theorem mkStoredBounded {w out0 recsBase arenaBase stride idx arCur cA0 mid0 post0 : ℕ}
    {mem : ℕ → ℕ} {preBits recvBits : List Bool} {claims haloWords : List ℕ}
    (hArGe : arenaBase ≤ arCur) (hMidBelow : mid0 + 2 ≤ out0) (hPostBelow : post0 + 3 ≤ out0)
    (hFitEnd : Fits w (arCur + (preBits.length + haloWords.length + recvBits.length)))
    (hFitMid : Fits w (mid0 + 2)) (hFitPost : Fits w (post0 + 3))
    (hFitClaims : Fits w (cA0 + idx + claims.length * stride))
    (hy0 : mem (recsBase + 12 * idx) = arCur)
    (hy1 : mem (recsBase + 12 * idx + 1) = arCur + preBits.length)
    (hy2 : mem (recsBase + 12 * idx + 2) = cA0 + idx)
    (hy3 : mem (recsBase + 12 * idx + 3) = cA0 + idx + claims.length * stride)
    (hy4 : mem (recsBase + 12 * idx + 4) = mid0)
    (hy5 : mem (recsBase + 12 * idx + 5) = mid0 + 2)
    (hy6 : mem (recsBase + 12 * idx + 6) = arCur + preBits.length)
    (hy7 : mem (recsBase + 12 * idx + 7) = arCur + preBits.length + haloWords.length)
    (hy8 : mem (recsBase + 12 * idx + 8) = post0)
    (hy9 : mem (recsBase + 12 * idx + 9) = post0 + 3)
    (hy10 : mem (recsBase + 12 * idx + 10) = arCur + preBits.length + haloWords.length)
    (hy11 : mem (recsBase + 12 * idx + 11) =
      arCur + preBits.length + haloWords.length + recvBits.length)
    (hPreBits : MemBits mem arCur preBits)
    (hClaimsBelow : ∀ i : Fin claims.length, cA0 + idx + i.val * stride < out0)
    (hClaimsMem : ∀ i : Fin claims.length, mem (cA0 + idx + i.val * stride) = claims[i.val])
    (hClaimsFit : ∀ i : Fin claims.length, Fits w claims[i.val])
    (hMidMem : MemBits mem mid0 [true, false])
    (hAdmMem : ∀ i : Fin haloWords.length, mem (arCur + preBits.length + i.val) = haloWords[i.val])
    (hAdmFit : ∀ i : Fin haloWords.length, Fits w haloWords[i.val])
    (hPostMem : MemBits mem post0 [true, false, false])
    (hRecvBits : MemBits mem (arCur + preBits.length + haloWords.length) recvBits) :
    let seg : Segments :=
      ⟨preBits, claims, [true, false], haloWords, [true, false, false], recvBits⟩
    StoredBounded w out0 recsBase (recsBase + 12 * (idx + 1)) arenaBase
      (arCur + jobArena seg) stride (recsBase + 12 * idx) mem seg := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by omega, by omega,
    by rw [hy0]; exact hArGe, by dsimp [jobArena]; rw [hy0]; omega,
    fun i => by rw [hy2]; exact hClaimsBelow i,
    by rw [hy4]; exact hMidBelow,
    by rw [hy6]; omega, by dsimp [jobArena]; rw [hy6]; omega,
    by rw [hy8]; exact hPostBelow,
    by rw [hy10]; omega, by dsimp [jobArena]; rw [hy10]; omega⟩
  · exact ⟨by dsimp; rw [hy1, hy0], by dsimp; rw [hy0]; exact hFitEnd.of_le (by omega),
      fun i => by dsimp; rw [hy0]; exact hPreBits i⟩
  · exact ⟨by dsimp; rw [hy3, hy2], by dsimp; rw [hy2]; exact hFitClaims,
      fun i => by dsimp; rw [hy2]; exact hClaimsMem i, hClaimsFit⟩
  · exact ⟨by dsimp; rw [hy5, hy4], by dsimp; rw [hy4]; exact hFitMid,
      fun i => by dsimp; rw [hy4]; exact hMidMem i⟩
  · exact ⟨by dsimp; rw [hy7, hy6, Nat.mul_one],
      by dsimp; rw [hy6, Nat.mul_one]; exact hFitEnd.of_le (by omega),
      fun i => by dsimp; rw [hy6, Nat.mul_one]; exact hAdmMem i, hAdmFit⟩
  · exact ⟨by dsimp; rw [hy9, hy8], by dsimp; rw [hy8]; exact hFitPost,
      fun i => by dsimp; rw [hy8]; exact hPostMem i⟩
  · exact ⟨by dsimp; rw [hy11, hy10], by dsimp; rw [hy10]; exact hFitEnd.of_le (by omega),
      fun i => by dsimp; rw [hy10]; exact hRecvBits i⟩

private theorem stepEmitHaloRecv_exec
    {w hdr0 baseTbl0 bRemV arPre : ℕ}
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
    {mem0 : ℕ → ℕ}
    (spec : GatherSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
      seeds haloEntries recvEntries wps claims dirBits payBits wFn stFn mem0)
    (b : Fin gcfg.outB) (s : BitString gcfg.rVal) (z3 : Data 48)
    (hH3 : z3.regs hdrBase = hdr0)
    (hB3 : z3.regs basePtr = baseTbl0 + 7 * b.val)
    (hBR3 : z3.regs bRem = bRemV)
    (hS3 : z3.regs sCur = (BitString.equivFin gcfg.rVal s).val)
    (hTR3 : z3.regs twoPowR = gcfg.twoPowR)
    (hCR3 : z3.regs curRec =
      gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val))
    (hI3 : z3.regs idxCur = b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val)
    (hA3 : z3.regs arenaPtr = arPre)
    (hZ3 : z3.regs zero = 0) (hO3 : z3.regs one = 1)
    (hArGe : gcfg.arenaBase ≤ arPre)
    (hBel3 : ∀ a, a < gcfg.outFrame → z3.mem a = mem0 a)
    (hFitEnd :
      let sNum := (BitString.equivFin gcfg.rVal s).val
      let recvBits := (recvEntries b).flatMap fun e =>
        dirBits (e.1 + (e.2 ^^^ sNum)) ++ payBits (e.1 + (e.2 ^^^ sNum))
      Fits w (arPre + (haloEntries b).length + recvBits.length)) :
    let sNum := (BitString.equivFin gcfg.rVal s).val
    let idx := b.val * gcfg.twoPowR + sNum
    let recCur := gcfg.recsBase + 12 * idx
    let recvBits := (recvEntries b).flatMap fun e =>
      dirBits (e.1 + (e.2 ^^^ sNum)) ++ payBits (e.1 + (e.2 ^^^ sNum))
    let recvWs := (recvEntries b).map fun e => wFn (e.1 + (e.2 ^^^ sNum))
    ∃ y, ExecWithin w (.seq stepEmitHalo stepEmitRecv) z3 y
        (GatherHalo.ticks (haloEntries b).length + GatherRecv.ticks gcfg.qDir recvWs + 51) ∧
      y.regs hdrBase = hdr0 ∧ y.regs basePtr = baseTbl0 + 7 * b.val ∧ y.regs bRem = bRemV ∧
      y.regs sCur = sNum + 1 ∧ y.regs twoPowR = gcfg.twoPowR ∧
      y.regs curRec = gcfg.recsBase + 12 * (idx + 1) ∧ y.regs idxCur = idx + 1 ∧
      y.regs arenaPtr = arPre + (haloEntries b).length + recvBits.length ∧
      y.regs zero = 0 ∧ y.regs one = 1 ∧
      y.mem (recCur + 6) = arPre ∧
      y.mem (recCur + 7) = arPre + (haloEntries b).length ∧
      y.mem (recCur + 10) = arPre + (haloEntries b).length ∧
      y.mem (recCur + 11) = arPre + (haloEntries b).length + recvBits.length ∧
      (∀ i : Fin (haloEntries b).length,
        y.mem (arPre + i.val) =
          mem0 (gcfg.cBBase +
            ((haloEntries b)[i.val].1 + ((haloEntries b)[i.val].2.1 ^^^ sNum) *
              (haloEntries b)[i.val].2.2))) ∧
      MemBits y.mem (arPre + (haloEntries b).length) recvBits ∧
      (∀ a, a ≠ recCur + 6 → a ≠ recCur + 7 → a ≠ recCur + 10 → a ≠ recCur + 11 →
        (a < arPre ∨ arPre + (haloEntries b).length + recvBits.length ≤ a) →
        y.mem a = z3.mem a) := by
  dsimp only
  set sNum := (BitString.equivFin gcfg.rVal s).val
  set idx := b.val * gcfg.twoPowR + sNum
  set recCur := gcfg.recsBase + 12 * idx
  set recvBits := (recvEntries b).flatMap fun e =>
    dirBits (e.1 + (e.2 ^^^ sNum)) ++ payBits (e.1 + (e.2 ^^^ sNum))
  obtain ⟨hsLt, hIdxLt, hRecAr⟩ : sNum < gcfg.twoPowR ∧ idx < gcfg.outB * gcfg.twoPowR ∧
      recCur + 12 ≤ gcfg.arenaBase := record_bounds spec.twoPow spec.recsAr b s
  have hRecBelowAr := hRecAr.trans hArGe
  have hBelowRec : gcfg.outFrame ≤ recCur := by
    have := spec.outWin.trans (spec.winLane0.trans spec.laneRecs0)
    dsimp only [recCur]
    omega
  have hBelowHdr := spec.belowHdr
  have hBelowBaseTbl := spec.belowBaseTbl
  have hBelowHalo := spec.belowHalo b
  have hBelowRecv := spec.belowRecv b
  have hFitHdr : Fits w (hdr0 + 23) := hFitEnd.of_le (by omega)
  have hFitBase : Fits w (baseTbl0 + 7 * b.val + 7) :=
    hFitEnd.of_le (by have := b.isLt; omega)
  have hFitRec : Fits w (recCur + 12) := hFitEnd.of_le (by omega)
  have belowBase : baseTbl0 + 7 * b.val + 7 ≤ gcfg.outFrame := by omega
  have base3 := readTable_of_agree (spec.baseMem b) belowBase hBel3
  have fitOut : Fits w gcfg.outFrame := hFitEnd.of_le (by omega)
  have outLe : gcfg.outFrame ≤ arPre := by omega
  obtain ⟨z4, hRHalo, hH4, hB4, hBR4, hS4, hTR4, hCR4, hI4, hA4, hZ4, hO4,
    hm4_6, hm4_7, hHaloOut4, hFr4⟩ :=
    stepEmitHalo_exec (w := w) (gcfg := gcfg) (be := baseEntries b) (haloEntries := haloEntries b)
      z3 hH3 hB3 hBR3 hS3 hTR3 hCR3 hI3 hA3 hZ3 hO3
      (readTable_of_agree spec.gcfgMem hBelowHdr hBel3 1) (base3 4) (base3 5)
      (spec.haloLen b)
      (fun i => by
        have hm := spec.haloMem b i; have hi := i.isLt
        exact ⟨(hBel3 _ (by omega)).trans hm.1, (hBel3 _ (by omega)).trans hm.2.1,
          (hBel3 _ (by omega)).trans hm.2.2⟩)
      hFitHdr hFitBase hFitRec (hFitEnd.of_le (by omega)) (hFitEnd.of_le (by omega))
      (spec.fitXor b s)
      (fun e he => fitOut.of_le (spec.belowCB b s e he).le) (hBelowHalo.trans outLe)
      (fun e he => (spec.belowCB b s e he).trans_le outLe) hRecBelowAr
  have hBel4 : ∀ a, a < gcfg.outFrame → z4.mem a = mem0 a := fun a ha =>
    (hFr4 a (by omega) (by omega) (Or.inl (by omega))).trans (hBel3 a ha)
  have hdr4 := readTable_of_agree spec.gcfgMem hBelowHdr hBel4
  have outLe' := outLe.trans (Nat.le_add_right arPre (haloEntries b).length)
  obtain ⟨y, hRRecv, hHy, hBy, hBRy, hSy, hTRy, hCRy, hIy, hAy, hZy, hOy,
    hm5_10, hm5_11, hRecvBits5, hFr5⟩ :=
    stepEmitRecv_exec (w := w) (gcfg := gcfg) (be := baseEntries b) (recvEntries := recvEntries b)
      (dirBits := dirBits) (payBits := payBits) (wFn := wFn) (stFn := stFn)
      z4 hH4 hB4 hBR4 hS4 hTR4 hCR4 hI4 hA4 hZ4 hO4
      (hdr4 2) (hdr4 3) (hdr4 4) (hdr4 5) (hdr4 20) (hdr4 21)
      (readTable_of_agree (spec.baseMem b) belowBase hBel4 6)
      (spec.recvLen b)
      (fun i => by
        have hm := spec.recvMem b i; have hi := i.isLt
        exact ⟨(hBel4 _ (by omega)).trans hm.1, (hBel4 _ (by omega)).trans hm.2⟩)
      (spec.dirLen b s) (spec.payLen b s)
      (fun e he => memBits_congr (spec.dirMem b s e he) fun a _ ha => by
        rw [spec.dirLen b s e he] at ha
        exact hBel4 a (ha.trans_le (spec.belowDir b s e he)))
      (fun e he => memBits_congr (spec.payMem b s e he) fun a _ ha => by
        rw [spec.payLen b s e he] at ha
        exact hBel4 a (ha.trans_le (spec.belowPay b s e he)))
      (fun e he => (hBel4 _ (spec.belowArr b s e he).1).trans (spec.wMem b s e he))
      (fun e he => (hBel4 _ (spec.belowArr b s e he).2).trans (spec.stMem b s e he))
      hFitHdr hFitBase hFitRec (spec.fitJ.of_le hIdxLt) (spec.fitTwoPow.of_le hsLt)
      (hFitEnd.of_le (by omega))
      (fun e he => fitOut.of_le (spec.belowDir b s e he))
      (fun e he => fitOut.of_le (spec.belowPay b s e he))
      (fun e he => ⟨fitOut.of_le (spec.belowArr b s e he).1.le,
        fitOut.of_le (spec.belowArr b s e he).2.le⟩)
      (spec.fitArc b s) hFitEnd (hBelowRecv.trans outLe')
      (fun e he => (spec.belowDir b s e he).trans outLe')
      (fun e he => (spec.belowPay b s e he).trans outLe')
      (fun e he => ⟨(spec.belowArr b s e he).1.trans_le outLe',
        (spec.belowArr b s e he).2.trans_le outLe'⟩)
      (by omega)
  have hFr5' : ∀ a, a ≠ recCur + 10 → a ≠ recCur + 11 →
      (a < arPre + (haloEntries b).length ∨
        arPre + (haloEntries b).length + recvBits.length ≤ a) → y.mem a = z4.mem a := hFr5
  have hCRy' : y.regs curRec = gcfg.recsBase + 12 * (idx + 1) := by
    rw [hCRy]; change gcfg.recsBase + 12 * idx + 12 = gcfg.recsBase + 12 * (idx + 1); omega
  refine ⟨y, (hRHalo.seq hRRecv).mono (by omega),
    hHy, hBy, hBRy, hSy, hTRy, hCRy', hIy, hAy, hZy, hOy,
    (hFr5' _ (by omega) (by omega) (Or.inl (by omega))).trans hm4_6,
    (hFr5' _ (by omega) (by omega) (Or.inl (by omega))).trans hm4_7,
    hm5_10, hm5_11, ?_, hRecvBits5, ?_⟩
  · intro i
    rw [hFr5' _ (by omega) (by omega) (Or.inl (by have := i.isLt; omega)),
      hHaloOut4 i, hBel3 _ (spec.belowCB b s _ (List.getElem_mem i.isLt))]
  · intro a h6 h7 h10 h11 ha
    exact (hFr5' a h10 h11 (by omega)).trans (hFr4 a h6 h7 (by omega))

private theorem innerBody_exec
    {w hdr0 baseTbl0 bRemV arCur : ℕ}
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
    {mem0 : ℕ → ℕ}
    (spec : GatherSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
      seeds haloEntries recvEntries wps claims dirBits payBits wFn stFn mem0)
    (b : Fin gcfg.outB) (s : BitString gcfg.rVal) (z : Data 48)
    (hH : z.regs hdrBase = hdr0)
    (hB : z.regs basePtr = baseTbl0 + 7 * b.val)
    (hBR : z.regs bRem = bRemV)
    (hS : z.regs sCur = (BitString.equivFin gcfg.rVal s).val)
    (hTR : z.regs twoPowR = gcfg.twoPowR)
    (hCR : z.regs curRec =
      gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val))
    (hI : z.regs idxCur = b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val)
    (hA : z.regs arenaPtr = arCur)
    (hZ : z.regs zero = 0) (hO : z.regs one = 1)
    (hArGe : gcfg.arenaBase ≤ arCur)
    (hBel : ∀ a, a < gcfg.outFrame → z.mem a = mem0 a)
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
      y.regs hdrBase = hdr0 ∧ y.regs basePtr = baseTbl0 + 7 * b.val ∧ y.regs bRem = bRemV ∧
      y.regs sCur = sNum + 1 ∧ y.regs twoPowR = gcfg.twoPowR ∧
      y.regs curRec = gcfg.recsBase + 12 * (idx + 1) ∧ y.regs idxCur = idx + 1 ∧
      y.regs arenaPtr = arCur + jobArena seg ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
      StoredBounded w gcfg.outFrame gcfg.recsBase (gcfg.recsBase + 12 * (idx + 1))
        gcfg.arenaBase (arCur + jobArena seg) (gcfg.outB * gcfg.twoPowR)
        (gcfg.recsBase + 12 * idx) y.mem seg ∧
      (∀ a, a < gcfg.outFrame → y.mem a = z.mem a) ∧
      (∀ a, gcfg.recsBase ≤ a → a < gcfg.recsBase + 12 * idx → y.mem a = z.mem a) ∧
      (∀ a, gcfg.arenaBase ≤ a → a < arCur → y.mem a = z.mem a) ∧
      (∀ a, arCur + jobArena seg ≤ a → y.mem a = z.mem a) := by
  dsimp only
  set sNum := (BitString.equivFin gcfg.rVal s).val
  set idx := b.val * gcfg.twoPowR + sNum
  set recCur := gcfg.recsBase + 12 * idx
  set lane : LocalJobLane := ⟨List.replicate gcfg.prefZeros false ++ List.ofFn s, wps b s⟩
  set preBits := Cslib.Encoding.delimit (eLocalJobStatic (baseObjs b, lane))
  set haloWords := (haloEntries b).map fun e =>
    mem0 (gcfg.cBBase + (e.1 + (e.2.1 ^^^ sNum) * e.2.2))
  set recvBits := (recvEntries b).flatMap fun e =>
    dirBits (e.1 + (e.2 ^^^ sNum)) ++ payBits (e.1 + (e.2 ^^^ sNum))
  set seg : Segments :=
    ⟨preBits, claims b s, [true, false], haloWords, [true, false, false], recvBits⟩
  have hSegEq : jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s)
      (claims b s) dirBits payBits mem0 s = seg := rfl
  rw [hSegEq] at hFitArEnd ⊢
  have hArLen : jobArena seg = preBits.length + (haloEntries b).length + recvBits.length := by
    simp only [jobArena, seg, haloWords, List.length_map]
  have hRecAr : recCur + 12 ≤ gcfg.arenaBase :=
    (record_bounds spec.twoPow spec.recsAr b s).2.2
  have hBelowRec : gcfg.outFrame ≤ recCur := by
    have := spec.outWin.trans (spec.winLane0.trans spec.laneRecs0)
    dsimp only [recCur]
    omega
  have hFitArPre : Fits w (arCur + preBits.length) :=
    hFitArEnd.of_le (by rw [hArLen]; omega)
  obtain ⟨z3, hRPre, hH3, hB3, hBR3, hS3, hTR3, hCR3, hI3, hA3, hZ3, hO3,
    hm3_0, hm3_1, hm3_2, hm3_3, hm3_4, hm3_5, hm3_8, hm3_9,
    hPreBits3, hFr3Bel, hFr3Rec, hFr3Ar, hFr3Abv⟩ :=
    stepEmitPre_exec spec b s z hH hB hBR hS hTR hCR hI hA hZ hO hArGe hBel hFitArPre
  have hBel3 : ∀ a, a < gcfg.outFrame → z3.mem a = mem0 a := fun a ha =>
    (hFr3Bel a ha).trans (hBel a ha)
  have hFitHR : Fits w (arCur + preBits.length + (haloEntries b).length + recvBits.length) :=
    hFitArEnd.of_le (by rw [hArLen]; omega)
  obtain ⟨y, hRHR, hHy, hBy, hBRy, hSy, hTRy, hCRy, hIy, hAy, hZy, hOy,
    hy6, hy7, hy10, hy11, hHaloOut, hRecvBits, hFrHR⟩ :=
    stepEmitHaloRecv_exec spec b s z3 hH3 hB3 hBR3 hS3 hTR3 hCR3 hI3 hA3 hZ3 hO3
      (by omega) hBel3 hFitHR
  have hFrHR' : ∀ a, a ≠ recCur + 6 → a ≠ recCur + 7 → a ≠ recCur + 10 → a ≠ recCur + 11 →
      (a < arCur + preBits.length ∨
        arCur + preBits.length + (haloEntries b).length + recvBits.length ≤ a) →
      y.mem a = z3.mem a := hFrHR
  -- The halo and receive stages only fill the two gaps in the record built by the prefix.
  have keep (i : ℕ) (hi : i < 6 ∨ i = 8 ∨ i = 9) :
      y.mem (recCur + i) = z3.mem (recCur + i) :=
    hFrHR' _ (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
  have hBely : ∀ a, a < gcfg.outFrame → y.mem a = mem0 a := fun a ha =>
    (hFrHR' a (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))).trans (hBel3 a ha)
  have hHaloLen : haloWords.length = (haloEntries b).length := List.length_map ..
  have hStored : StoredBounded w gcfg.outFrame gcfg.recsBase (gcfg.recsBase + 12 * (idx + 1))
      gcfg.arenaBase (arCur + jobArena seg) (gcfg.outB * gcfg.twoPowR) recCur y.mem seg :=
    mkStoredBounded (w := w) (out0 := gcfg.outFrame) (recsBase := gcfg.recsBase)
      (arenaBase := gcfg.arenaBase) (stride := gcfg.outB * gcfg.twoPowR) (idx := idx)
      (arCur := arCur) (cA0 := gcfg.cABase) (mid0 := gcfg.midPtr) (post0 := gcfg.postPtr)
      (mem := y.mem) (preBits := preBits) (recvBits := recvBits) (claims := claims b s)
      (haloWords := haloWords) hArGe spec.belowMid spec.belowPost
      (by rw [hHaloLen]; exact hFitHR.of_le (by omega))
      (hFitArEnd.of_le (by have := spec.belowMid; omega))
      (hFitArEnd.of_le (by have := spec.belowPost; omega))
      (by rw [spec.claimsSpan b s]; exact spec.fitClaimsEnd b s)
      ((keep 0 (by decide)).trans hm3_0) ((keep 1 (by decide)).trans hm3_1)
      ((keep 2 (by decide)).trans hm3_2)
      (by rw [spec.claimsSpan b s]; exact (keep 3 (by decide)).trans hm3_3)
      ((keep 4 (by decide)).trans hm3_4) ((keep 5 (by decide)).trans hm3_5)
      hy6 (by rw [hHaloLen]; exact hy7)
      ((keep 8 (by decide)).trans hm3_8) ((keep 9 (by decide)).trans hm3_9)
      (by rw [hHaloLen]; exact hy10) (by rw [hHaloLen]; exact hy11)
      (memBits_congr hPreBits3 fun a ha1 ha2 =>
        hFrHR' a (by omega) (by omega) (by omega) (by omega) (Or.inl ha2))
      (spec.belowClaims b s)
      (fun i => (hBely _ (spec.belowClaims b s i)).trans (spec.claimsMem b s i))
      (spec.claimsFit b s)
      (memBits_congr spec.midMem fun a _ ha => hBely a (by
        have := spec.belowMid; simp only [List.length_cons, List.length_nil] at ha; omega))
      (fun i => by
        have hi : i.val < (haloEntries b).length := by rw [← hHaloLen]; exact i.isLt
        simpa only [haloWords, List.getElem_map] using hHaloOut ⟨i.val, hi⟩)
      (fun i => by
        have hi : i.val < (haloEntries b).length := by rw [← hHaloLen]; exact i.isLt
        simpa only [haloWords, List.getElem_map] using
          spec.haloValFit b s _ (List.getElem_mem hi))
      (memBits_congr spec.postMem fun a _ ha => hBely a (by
        have := spec.belowPost; simp only [List.length_cons, List.length_nil] at ha; omega))
      (by rw [hHaloLen]; exact hRecvBits)
  refine ⟨y, (hRPre.seq hRHR).mono (by
      dsimp only [jobTicks, lane, sNum]
      omega),
    hHy, hBy, hBRy, hSy, hTRy, hCRy, hIy, ?_, hZy, hOy, hStored, ?_, ?_, ?_, ?_⟩
  · rw [hArLen, ← Nat.add_assoc, ← Nat.add_assoc]
    exact hAy
  · intro a ha; rw [hBely a ha, hBel a ha]
  · intro a ha1 ha2
    exact (hFrHR' a (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))).trans
      (hFr3Rec a ha1 ha2)
  · intro a ha1 ha2
    exact (hFrHR' a (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))).trans
      (hFr3Ar a ha1 ha2)
  · intro a ha
    rw [hArLen] at ha
    exact (hFrHR' a (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))).trans
      (hFr3Abv a (by
        change arCur + preBits.length ≤ a
        omega))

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

private theorem innerLoop_exec
    {w hdr0 baseTbl0 bRemV : ℕ}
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
    {mem0 : ℕ → ℕ}
    (spec : GatherSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
      seeds haloEntries recvEntries wps claims dirBits payBits wFn stFn mem0)
    (b : Fin gcfg.outB) :
    ∀ d k, k + d = gcfg.twoPowR → ∀ (arCur : ℕ) (z : Data 48),
      let arRem := ((List.range' k d).map
        (slotArena gcfg spec.twoPow baseObjs haloEntries recvEntries wps claims
          dirBits payBits mem0 b)).sum
      let tkRem := ((List.range' k d).map
        (slotTicks gcfg wcfg prefBits.length spec.twoPow baseEntries haloEntries recvEntries
          wps wFn b)).sum
      z.regs hdrBase = hdr0 → z.regs basePtr = baseTbl0 + 7 * b.val → z.regs bRem = bRemV →
      z.regs sCur = k → z.regs twoPowR = gcfg.twoPowR →
      z.regs curRec = gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + k) →
      z.regs idxCur = b.val * gcfg.twoPowR + k →
      z.regs arenaPtr = arCur → z.regs zero = 0 → z.regs one = 1 →
      gcfg.arenaBase ≤ arCur →
      (∀ a, a < gcfg.outFrame → z.mem a = mem0 a) →
      Fits w (arCur + arRem) →
      ∃ y, ExecWithin w (.loop (.lt sCur twoPowR) innerBody) z y (tkRem + 2) ∧
        y.regs hdrBase = hdr0 ∧ y.regs basePtr = baseTbl0 + 7 * b.val ∧ y.regs bRem = bRemV ∧
        y.regs sCur = gcfg.twoPowR ∧ y.regs twoPowR = gcfg.twoPowR ∧
        y.regs curRec = gcfg.recsBase + 12 * ((b.val + 1) * gcfg.twoPowR) ∧
        y.regs idxCur = (b.val + 1) * gcfg.twoPowR ∧
        y.regs arenaPtr = arCur + arRem ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
        (∀ s : BitString gcfg.rVal, k ≤ (BitString.equivFin gcfg.rVal s).val →
          StoredBounded w gcfg.outFrame gcfg.recsBase
            (gcfg.recsBase + 12 * ((b.val + 1) * gcfg.twoPowR))
            gcfg.arenaBase (arCur + arRem) (gcfg.outB * gcfg.twoPowR)
            (gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val))
            y.mem (jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s)
              (claims b s) dirBits payBits mem0 s)) ∧
        (∀ a, a < gcfg.outFrame → y.mem a = z.mem a) ∧
        (∀ a, gcfg.recsBase ≤ a → a < gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + k) →
          y.mem a = z.mem a) ∧
        (∀ a, gcfg.arenaBase ≤ a → a < arCur → y.mem a = z.mem a) ∧
        (∀ a, arCur + arRem ≤ a → y.mem a = z.mem a) := by
  intro d
  induction d with
  | zero =>
    intro k hk arCur z arRem tkRem hH hB hBR hS hTR hCR hI hA hZ hO _ _ _
    have hkEq : k = gcfg.twoPowR := by omega
    have hMul : b.val * gcfg.twoPowR + k = (b.val + 1) * gcfg.twoPowR := by
      rw [hkEq, Nat.add_mul, Nat.one_mul]
    refine ⟨z, (ExecWithin.loop_exit ?_).mono (by simp [tkRem]), hH, hB, hBR,
      by rw [hS, hkEq], hTR, by rw [hCR, hMul], by rw [hI, hMul],
      by simpa [arRem] using hA, hZ, hO,
      fun s hs => by
        have hlt : (BitString.equivFin gcfg.rVal s).val < 2 ^ gcfg.rVal :=
          (BitString.equivFin gcfg.rVal s).isLt
        have htp := spec.twoPow; omega,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
    change ¬z.regs sCur < z.regs twoPowR; rw [hS, hTR, hkEq]; simp
  | succ d ih =>
    intro k hk arCur z arRem tkRem hH hB hBR hS hTR hCR hI hA hZ hO hArGe hBel hFitAr
    have hkLt : k < gcfg.twoPowR := by omega
    -- Expose the current slot in both sums before running the body and the suffix.
    simp only [arRem, tkRem, List.range', List.map_cons, List.sum_cons, slotArena, slotTicks,
      dite_eq_left hkLt] at hFitAr ⊢
    set s0 : BitString gcfg.rVal :=
      (BitString.equivFin gcfg.rVal).symm ⟨k, by rw [← spec.twoPow]; exact hkLt⟩
    have hs0Val : (BitString.equivFin gcfg.rVal s0).val = k := by
      simp [s0]
    set ar0 := jobArena (jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s0)
      (claims b s0) dirBits payBits mem0 s0)
    have hgo : (Cond.lt sCur twoPowR).Holds z := by
      change z.regs sCur < z.regs twoPowR; rw [hS, hTR]; exact hkLt
    obtain ⟨z1, hRB, hH1, hB1, hBR1, hS1, hTR1, hCR1, hI1, hA1, hZ1, hO1, hSt0,
      hFr1Bel, hFr1Rec, hFr1Ar, hFr1Abv⟩ :=
      innerBody_exec spec b s0 z hH hB hBR (hS.trans hs0Val.symm) hTR
        (by rw [hCR, hs0Val]) (by rw [hI, hs0Val]) hA hZ hO hArGe hBel
        (hFitAr.of_le (by omega))
    obtain ⟨y, hRRest, hHy, hBy, hBRy, hSy, hTRy, hCRy, hIy, hAy, hZy, hOy, hStRest,
      hFrRBel, hFrRRec, hFrRAr, hFrRAbv⟩ :=
      ih (k + 1) (by omega) (arCur + ar0) z1 hH1 hB1 hBR1 (by rw [hS1, hs0Val]) hTR1
        (by rw [hCR1, hs0Val]; omega) (by rw [hI1, hs0Val]; omega)
        hA1 hZ1 hO1 (by omega) (fun a ha => (hFr1Bel a ha).trans (hBel a ha))
        (by rw [Nat.add_assoc]; exact hFitAr)
    rw [hs0Val] at hRB
    refine ⟨y, (ExecWithin.loop_iter hgo hRB hRRest).mono (by unfold jobTicks; omega),
      hHy, hBy, hBRy, hSy, hTRy, hCRy, hIy, by rw [hAy, Nat.add_assoc],
      hZy, hOy, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      by_cases heq : (BitString.equivFin gcfg.rVal s).val = k
      · have hsEq : s = s0 := by
          apply (BitString.equivFin gcfg.rVal).injective
          apply Fin.ext; exact heq.trans hs0Val.symm
        subst hsEq
        have hIdxLe : b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s0).val + 1 ≤
            (b.val + 1) * gcfg.twoPowR := by
          rw [hs0Val, Nat.add_mul, Nat.one_mul]; omega
        exact hSt0.mono (by omega) (by omega)
          hFrRBel (fun a ha1 ha2 => hFrRRec a ha1 (by rw [hs0Val] at ha2; omega)) hFrRAr
      · have hgt : k + 1 ≤ (BitString.equivFin gcfg.rVal s).val := by omega
        simpa only [Nat.add_assoc] using hStRest s hgt
    · intro a ha; exact (hFrRBel a ha).trans (hFr1Bel a ha)
    · intro a ha1 ha2
      exact (hFrRRec a ha1 (by omega)).trans (hFr1Rec a ha1 (by rw [hs0Val]; exact ha2))
    · intro a ha1 ha2
      exact (hFrRAr a ha1 (by omega)).trans (hFr1Ar a ha1 ha2)
    · intro a ha
      exact (hFrRAbv a (by rw [Nat.add_assoc]; exact ha)).trans (hFr1Abv a (by omega))

private theorem outerBody_exec
    {w hdr0 baseTbl0 : ℕ}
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
    {mem0 : ℕ → ℕ}
    (spec : GatherSpec w hdr0 baseTbl0 gcfg wcfg argTbl gateTbl prefBits baseEntries baseObjs
      seeds haloEntries recvEntries wps claims dirBits payBits wFn stFn mem0)
    (b : Fin gcfg.outB) (arCur : ℕ) (z : Data 48)
    (hH : z.regs hdrBase = hdr0)
    (hB : z.regs basePtr = baseTbl0 + 7 * b.val)
    (hBR : z.regs bRem = gcfg.outB - b.val)
    (hTR : z.regs twoPowR = gcfg.twoPowR)
    (hCR : z.regs curRec = gcfg.recsBase + 12 * (b.val * gcfg.twoPowR))
    (hI : z.regs idxCur = b.val * gcfg.twoPowR)
    (hA : z.regs arenaPtr = arCur)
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
      y.regs hdrBase = hdr0 ∧ y.regs basePtr = baseTbl0 + 7 * (b.val + 1) ∧
      y.regs bRem = gcfg.outB - (b.val + 1) ∧ y.regs twoPowR = gcfg.twoPowR ∧
      y.regs curRec = gcfg.recsBase + 12 * ((b.val + 1) * gcfg.twoPowR) ∧
      y.regs idxCur = (b.val + 1) * gcfg.twoPowR ∧
      y.regs arenaPtr = arCur + arRow ∧ y.regs zero = 0 ∧ y.regs one = 1 ∧
      (∀ s : BitString gcfg.rVal,
        StoredBounded w gcfg.outFrame gcfg.recsBase
          (gcfg.recsBase + 12 * ((b.val + 1) * gcfg.twoPowR))
          gcfg.arenaBase (arCur + arRow) (gcfg.outB * gcfg.twoPowR)
          (gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val))
          y.mem (jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s)
            (claims b s) dirBits payBits mem0 s)) ∧
      (∀ a, a < gcfg.outFrame → y.mem a = z.mem a) ∧
      (∀ a, gcfg.recsBase ≤ a → a < gcfg.recsBase + 12 * (b.val * gcfg.twoPowR) →
        y.mem a = z.mem a) ∧
      (∀ a, gcfg.arenaBase ≤ a → a < arCur → y.mem a = z.mem a) ∧
      (∀ a, arCur + arRow ≤ a → y.mem a = z.mem a) := by
  dsimp only
  have hRange : List.range' 0 gcfg.twoPowR = List.range gcfg.twoPowR := by
    simp [List.range'_eq_map_range]
  rw [← hRange] at hFitAr ⊢
  have tableFits : Fits w (baseTbl0 + 7 * gcfg.outB) := hFitAr.of_le (by
    have := spec.belowBaseTbl
    have := spec.outWin
    have := spec.winLane0
    have := spec.laneRecs0
    have := spec.recsAr
    omega)
  have hb := b.isLt
  have row := innerLoop_exec (bRemV := gcfg.outB - b.val) spec b gcfg.twoPowR 0
    (Nat.zero_add _) arCur (z.set sCur 0)
  dsimp only at row
  wram_exec [outerBody, resetS, hZ]
  wram_call row [hFitAr] with y ⟨_, _, _, _, _, _, _, _, _, _, stored, low, recs, arena, high⟩
  wram_exec * [stepNextBase]
  wram_simp *
  exact ⟨by omega, by omega, fun s => stored s (Nat.zero_le _), low, recs, arena, high⟩

/-- Full specification of `LocalDirectoryGather.code`: given only `hdrBase` (reg 0) and `lamIdx`
(reg 1) with `mem[gcfg.layoutTblPtr + lamIdx] = baseTbl0` and `GatherSpec`, running
`LocalDirectoryGather.code` populates `SegmentIssuer.Stored` for all `J = gcfg.outB * gcfg.twoPowR`
jobs at `[gcfg.recsBase, gcfg.recsBase + 12 * J)`, leaving `< gcfg.outFrame` and
`[gcfg.arenaBase + totalArena, ∞)` untouched. -/
theorem exec {w hdr0 lamIdx baseTbl0 : ℕ}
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
    hFitEnd.of_le (by
      have := spec.belowHdr; have := spec.outWin; have := spec.winLane0
      have := spec.laneRecs0; have := spec.recsAr; omega)
  obtain ⟨z0, hR0, hm0, hH0, hB0, hBR0, hTR0, hCR0, hI0, hA0, hZ0, hO0⟩ :=
    stepInit_exec (w := w) (hdr0 := hdr0) (lamIdx := lamIdx) (baseTbl0 := baseTbl0)
      (gcfg := gcfg) x hHdr hLam spec.gcfgMem hLayout hFitHdr hFitLam
  set rowAr : ℕ → ℕ := fun bIdx =>
    if hb : bIdx < gcfg.outB then
      ((List.range gcfg.twoPowR).map
        (slotArena gcfg spec.twoPow baseObjs haloEntries recvEntries wps claims
          dirBits payBits x.mem ⟨bIdx, hb⟩)).sum
    else 0
  set rowTk : ℕ → ℕ := fun bIdx =>
    if hb : bIdx < gcfg.outB then
      8 + ((List.range gcfg.twoPowR).map
        (slotTicks gcfg wcfg prefBits.length spec.twoPow baseEntries haloEntries recvEntries
          wps wFn ⟨bIdx, hb⟩)).sum
    else 0
  suffices hOuter : ∀ d bIdx, bIdx + d = gcfg.outB → ∀ (arCur : ℕ) (z : Data 48),
      let arRem := ((List.range' bIdx d).map rowAr).sum
      let tkRem := ((List.range' bIdx d).map rowTk).sum
      z.regs hdrBase = hdr0 → z.regs basePtr = baseTbl0 + 7 * bIdx → z.regs bRem = d →
      z.regs twoPowR = gcfg.twoPowR →
      z.regs curRec = gcfg.recsBase + 12 * (bIdx * gcfg.twoPowR) →
      z.regs idxCur = bIdx * gcfg.twoPowR →
      z.regs arenaPtr = arCur → z.regs zero = 0 → z.regs one = 1 →
      gcfg.arenaBase ≤ arCur →
      (∀ a, a < gcfg.outFrame → z.mem a = x.mem a) →
      Fits w (arCur + arRem) →
      ∃ y, ExecWithin w (.loop (.lt zero bRem) outerBody) z y (tkRem + 2) ∧
        (∀ (b : Fin gcfg.outB) (s : BitString gcfg.rVal), bIdx ≤ b.val →
          StoredBounded w gcfg.outFrame gcfg.recsBase
            (gcfg.recsBase + 12 * (gcfg.outB * gcfg.twoPowR))
            gcfg.arenaBase (arCur + arRem) (gcfg.outB * gcfg.twoPowR)
            (gcfg.recsBase + 12 * (b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val))
            y.mem (jobSeg gcfg (baseObjs b) (haloEntries b) (recvEntries b) (wps b s)
              (claims b s) dirBits payBits x.mem s)) ∧
        (∀ a, a < gcfg.outFrame → y.mem a = z.mem a) ∧
        (∀ a, gcfg.recsBase ≤ a → a < gcfg.recsBase + 12 * (bIdx * gcfg.twoPowR) →
          y.mem a = z.mem a) ∧
        (∀ a, gcfg.arenaBase ≤ a → a < arCur → y.mem a = z.mem a) ∧
        (∀ a, arCur + arRem ≤ a → y.mem a = z.mem a) by
    have hRangeB : List.range' 0 gcfg.outB = List.range gcfg.outB := by
      simp [List.range'_eq_map_range]
    have hArTotEq : ((List.range' 0 gcfg.outB).map rowAr).sum =
        totalArena gcfg spec.twoPow baseObjs haloEntries recvEntries wps claims
          dirBits payBits x.mem := by
      rw [hRangeB]; rfl
    have hTkTotEq : ((List.range' 0 gcfg.outB).map rowTk).sum + 22 =
        totalTicks gcfg wcfg prefBits.length spec.twoPow baseEntries haloEntries
          recvEntries wps wFn := by
      rw [hRangeB]; dsimp only [totalTicks, rowTk]; omega
    obtain ⟨y, hRL, hStAll, hFrBel, _, _, hFrAbv⟩ :=
      hOuter gcfg.outB 0 (Nat.zero_add _) gcfg.arenaBase z0 hH0
        (by simpa using hB0) hBR0 hTR0 (by simpa using hCR0) (by simpa using hI0)
        hA0 hZ0 hO0 (le_refl _) (fun a _ => congrFun hm0 a) (by rw [hArTotEq]; exact hFitEnd)
    refine ⟨y, (hR0.seq hRL).mono (by rw [← hTkTotEq]; omega), ?_, ?_, ?_⟩
    · intro b s
      have hPos : (positionNumber gcfg.outB gcfg.rVal (b, s)).val =
          b.val * gcfg.twoPowR + (BitString.equivFin gcfg.rVal s).val := by
        simp only [positionNumber, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
          Prod.map_apply, finProdFinEquiv_apply_val, spec.twoPow]
        ring
      rw [hPos]
      exact (hStAll b s (Nat.zero_le _)).stored
    · intro a ha; exact (hFrBel a ha).trans (congrFun hm0 a)
    · intro a ha; exact (hFrAbv a (by rw [hArTotEq]; exact ha)).trans (congrFun hm0 a)
  intro d
  induction d with
  | zero =>
    intro bIdx hb arCur z arRem tkRem _ _ hBR _ _ _ _ hZ _ _ _ _
    refine ⟨z, (ExecWithin.loop_exit ?_).mono (by simp [tkRem]),
      fun b _ hle => by have := b.isLt; omega,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
    change ¬z.regs zero < z.regs bRem; rw [hZ, hBR]; simp
  | succ d ih =>
    intro bIdx hb arCur z arRem tkRem hH hB hBR hTR hCR hI hA hZ hO hArGe hBel hFitAr
    have hbLt : bIdx < gcfg.outB := by omega
    -- Expose the current row in both sums before running the body and the suffix.
    simp only [arRem, tkRem, List.range', List.map_cons, List.sum_cons, rowAr, rowTk,
      dite_eq_left hbLt] at hFitAr ⊢
    set b0 : Fin gcfg.outB := ⟨bIdx, hbLt⟩
    set ar0 := ((List.range gcfg.twoPowR).map
      (slotArena gcfg spec.twoPow baseObjs haloEntries recvEntries wps claims
        dirBits payBits x.mem b0)).sum
    have hgo : (Cond.lt zero bRem).Holds z := by
      change z.regs zero < z.regs bRem; rw [hZ, hBR]; exact Nat.succ_pos d
    obtain ⟨z1, hRO, hH1, hB1, hBR1, hTR1, hCR1, hI1, hA1, hZ1, hO1, hStRow,
      hFr1Bel, hFr1Rec, hFr1Ar, hFr1Abv⟩ :=
      outerBody_exec spec b0 arCur z hH hB (by rw [hBR]; change d + 1 = gcfg.outB - bIdx; omega)
        hTR hCR hI hA hZ hO hArGe hBel (hFitAr.of_le (by omega))
    obtain ⟨y, hRRest, hStRest, hFrRBel, hFrRRec, hFrRAr, hFrRAbv⟩ :=
      ih (bIdx + 1) (by omega) (arCur + ar0) z1 hH1 hB1
        (by rw [hBR1]; change gcfg.outB - (bIdx + 1) = d; omega) hTR1 hCR1 hI1 hA1 hZ1 hO1
        (by omega) (fun a ha => (hFr1Bel a ha).trans (hBel a ha))
        (by rw [Nat.add_assoc]; exact hFitAr)
    dsimp only [rowTk] at hRRest
    refine ⟨y, (ExecWithin.loop_iter hgo hRO hRRest).mono (by omega),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro b s hle
      by_cases heq : b.val = bIdx
      · have hbEq : b = b0 := Fin.ext heq
        subst hbEq
        have hMulLe : (b0.val + 1) * gcfg.twoPowR ≤ gcfg.outB * gcfg.twoPowR :=
          Nat.mul_le_mul_right gcfg.twoPowR b0.isLt
        exact (hStRow s).mono (by omega) (by omega) hFrRBel hFrRRec hFrRAr
      · have hgt : bIdx + 1 ≤ b.val := by omega
        simpa only [Nat.add_assoc] using hStRest b s hgt
    · intro a ha; exact (hFrRBel a ha).trans (hFr1Bel a ha)
    · intro a ha1 ha2
      have hMulLe : bIdx * gcfg.twoPowR ≤ (bIdx + 1) * gcfg.twoPowR :=
        Nat.mul_le_mul_right gcfg.twoPowR (Nat.le_succ bIdx)
      exact (hFrRRec a ha1 (by omega)).trans (hFr1Rec a ha1 ha2)
    · intro a ha1 ha2; exact (hFrRAr a ha1 (by omega)).trans (hFr1Ar a ha1 ha2)
    · intro a ha
      exact (hFrRAbv a (by rw [Nat.add_assoc]; exact ha)).trans (hFr1Abv a (by omega))

end LocalDirectoryGather

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
