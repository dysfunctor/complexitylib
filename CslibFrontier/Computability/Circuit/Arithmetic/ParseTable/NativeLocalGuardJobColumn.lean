/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalGuardColumn
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalPublicAdmission
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalDirectoryGather
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeFixedTallyCartier
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeJobColumnSingleton
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords
import CslibFrontier.Computability.WordRAM.Trace.NativeJobTerminal
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Fixed-before-`n` native local guard job column (`D5b`)

This module assembles the single constant-size, fixed-before-`n` job-column tail `localGuardTail`
for `NativeJobColumnSingleton.program` from the seven stages:

1. `PackedWords.code` (`PackedWords.exec_rename`) drawing `cA : Fin (K * J) → BitString digits`,
2. `PackedWords.code` (`PackedWords.exec_rename`) drawing `cB : Fin guardBits → BitString 1`,
3. `AdmissionAndDirectory.code` (`D2b`) + branch to a rejecting halt when `¬(admit c ∧ PubOK dir)`,
4. `LocalDirectoryGather.code` (`D4b`) populating all `J` `SegmentIssuer.Stored` records,
5. `SegmentIssuer.code` emitting all `J` jobs,
6. a fixed `TallyCode` whose `TallySpec` evaluates the row sums of `cA`,
7. `FixedCartierEntry` (`D5a`) + halting with its Cartier acceptance bit.

It proves `SuffixWeight` for `localGuardTail` and plugs it into
`NativeJobColumnSingleton.completed_job_column_with_singleton`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.SignedReplay.PrivateBatch
open Cslib.WordRAM Cslib.WordRAM.GuessFrame
open Cslib.WordRAM.RegisterTrace Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.RegisterTrace.Jobs Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
open Cslib.Probability Turing.MultiTapeTM Universal CartierRow
open Cslib.Circuits.Arithmetic.ParseTable
open Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims
open Cslib.Circuits.Arithmetic.ParseTable.NativeBoundary
open Cslib.Circuits.Arithmetic.ParseTable.NativeJobColumnGuess
open Cslib.Circuits.Arithmetic.ParseTable.NativeJobColumnSingleton
open Cslib.Circuits.Arithmetic.ParseTable.NativeFixedTallyCartier

/-! ### Static headers read by the fixed-before-`n` tail -/

namespace LocalGuardTail

/-- 12-word top-level static header pointed to by caller register `0`. -/
structure TailCfg where
  /-- Base of the row-major `K × J` claim array `cA`. -/
  cABase : ℕ
  /-- Total number of words `K * J` in `cA`. -/
  kTimesJ : ℕ
  /-- Bit-width `digits ≤ w` of each claim word in `cA`. -/
  digits : ℕ
  /-- Base of the flat guard bit array `cB`. -/
  cBBase : ℕ
  /-- Total number of guard bits `guardBits = G + E * qDir + Rc`. -/
  guardBits : ℕ
  /-- Pointer to the 13-word `AdmCfg` header. -/
  admCfgPtr : ℕ
  /-- Pointer to the 23-word `LocalDirectoryGather.GatherCfg` header. -/
  gatherHdr : ℕ
  /-- Start `gcfg.recsBase` of the `12 * J` `SegmentIssuer` records. -/
  recsBase : ℕ
  /-- End `gcfg.recsBase + 12 * J` of the `SegmentIssuer` records. -/
  recsEnd : ℕ
  /-- Number of issued jobs `J = outB * 2 ^ r` (also the `SegmentIssuer` claim stride). -/
  J : ℕ
  /-- Pointer to the 9-word `FixedClaimFieldTally.TallyCfg` header. -/
  tallyCfgPtr : ℕ
  /-- Pointer to the 7-word `FixedCartierEntry.CartierCfg` header. -/
  cartierCfgPtr : ℕ

/-- The 12 words of `TailCfg` in memory order. -/
@[expose] def TailCfg.words (cfg : TailCfg) : List ℕ :=
  [cfg.cABase, cfg.kTimesJ, cfg.digits, cfg.cBBase, cfg.guardBits, cfg.admCfgPtr,
    cfg.gatherHdr, cfg.recsBase, cfg.recsEnd, cfg.J, cfg.tallyCfgPtr, cfg.cartierCfgPtr]

/-- Memory holds `cfg` at `[ptr, ptr + 12)`. -/
@[expose] def TailCfg.Stored (mem : ℕ → ℕ) (ptr : ℕ) (cfg : TailCfg) : Prop :=
  mem ptr = cfg.cABase ∧
  mem (ptr + 1) = cfg.kTimesJ ∧
  mem (ptr + 2) = cfg.digits ∧
  mem (ptr + 3) = cfg.cBBase ∧
  mem (ptr + 4) = cfg.guardBits ∧
  mem (ptr + 5) = cfg.admCfgPtr ∧
  mem (ptr + 6) = cfg.gatherHdr ∧
  mem (ptr + 7) = cfg.recsBase ∧
  mem (ptr + 8) = cfg.recsEnd ∧
  mem (ptr + 9) = cfg.J ∧
  mem (ptr + 10) = cfg.tallyCfgPtr ∧
  mem (ptr + 11) = cfg.cartierCfgPtr

theorem TailCfg.Stored.of_read {mem : ℕ → ℕ} {ptr : ℕ} {cfg : TailCfg}
    (h : ∀ k < 12, mem (ptr + k) = cfg.words.getD k 0) : cfg.Stored mem ptr := by
  exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide),
    h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide)⟩

theorem TailCfg.Stored.of_agree {mem mem' : ℕ → ℕ} {ptr : ℕ} {cfg : TailCfg}
    (h : cfg.Stored mem ptr) (hAg : ∀ j, ptr ≤ j → j < ptr + 12 → mem' j = mem j) :
    cfg.Stored mem' ptr := by
  simpa (disch := omega) only [TailCfg.Stored, hAg] using h

/-- 13-word static header supplying the 13 input registers of `AdmissionAndDirectory.code`. -/
structure AdmCfg where
  /-- Base of `cB` (`pCBBase`). -/
  cBBase : ℕ
  /-- Shifted decision-root literal source (`pSrcAddr`). -/
  srcAddr : ℕ
  /-- Number of admission bits `G` (`pGLen`). -/
  gLen : ℕ
  /-- Pointer to initial register image for `DecisionRoot` (`pInitTab`). -/
  initTab : ℕ
  /-- Pointer to 2-word stage-row descriptor table (`pStageTab`). -/
  stageTab : ℕ
  /-- Number of layout stages `(k + 1) * T.degrees.length` (`pStageCnt`). -/
  stageCnt : ℕ
  /-- Base of directory width bits `cBBase + G` (`pDirBase`). -/
  dirBase : ℕ
  /-- Base of directory payload bits `cBBase + G + E * qDir` (`pPayBase`). -/
  payBase : ℕ
  /-- Output base of `widthArr` (`pWidthBase`). -/
  widthBase : ℕ
  /-- Output base of `startArr` (`pStartBase`). -/
  startBase : ℕ
  /-- Number of directory arcs `E = outB * deg * 2 ^ r` (`pECnt`). -/
  eCnt : ℕ
  /-- Directory width bit-width `qDir` (`pQReg`). -/
  qDir : ℕ
  /-- Directory payload length `Rc` (`pRcReg`). -/
  Rc : ℕ

/-- The 13 words of `AdmCfg` indexed by `Fin 13`. -/
@[expose] def AdmCfg.valAt (cfg : AdmCfg) : Fin 13 → ℕ
  | 0 => cfg.cBBase
  | 1 => cfg.srcAddr
  | 2 => cfg.gLen
  | 3 => cfg.initTab
  | 4 => cfg.stageTab
  | 5 => cfg.stageCnt
  | 6 => cfg.dirBase
  | 7 => cfg.payBase
  | 8 => cfg.widthBase
  | 9 => cfg.startBase
  | 10 => cfg.eCnt
  | 11 => cfg.qDir
  | 12 => cfg.Rc

/-- The 13 words of `AdmCfg` as a list. -/
@[expose] def AdmCfg.words (cfg : AdmCfg) : List ℕ := List.ofFn cfg.valAt

/-- Memory holds `cfg` at `[ptr, ptr + 13)`. -/
@[expose] def AdmCfg.Stored (mem : ℕ → ℕ) (ptr : ℕ) (cfg : AdmCfg) : Prop :=
  ∀ i : Fin 13, mem (ptr + i.val) = cfg.valAt i

theorem AdmCfg.Stored.of_agree {mem mem' : ℕ → ℕ} {ptr : ℕ} {cfg : AdmCfg}
    (h : cfg.Stored mem ptr) (hAg : ∀ j, ptr ≤ j → j < ptr + 13 → mem' j = mem j) :
    cfg.Stored mem' ptr := fun i => by
  rw [hAg (ptr + i.val) (by omega) (by have := i.isLt; omega)]
  exact h i

/-! ### Disjoint register banks inside `61 + (q + 9)` -/

/-- Caller register count `q` (depends only on fixed `rAdm` and `rCartier`). -/
abbrev qRegs (rAdm rCartier : ℕ) : ℕ := 86 + rAdm + rCartier

/-- Total register count `61 + (q + 9)` of `NativeJobColumnSingleton.program`. -/
abbrev totalRegs (rAdm rCartier : ℕ) : ℕ := 61 + (qRegs rAdm rCartier + 9)

/-- Embed a caller register into the preserved high bank of `NativeJobColumnSingleton`. -/
abbrev callerReg (rAdm rCartier : ℕ) (j : Fin (qRegs rAdm rCartier)) :
    Fin (totalRegs rAdm rCartier) :=
  Fin.natAdd 61 (Fin.castAdd 9 j)

/-- Persistent caller register `0` holding `topHdrPtr`. -/
abbrev rTopHdr (rAdm rCartier : ℕ) : Fin (totalRegs rAdm rCartier) :=
  callerReg rAdm rCartier ⟨0, by dsimp only [qRegs]; omega⟩

/-- Scratch register for address calculation. -/
abbrev rTmp (rAdm rCartier : ℕ) : Fin (totalRegs rAdm rCartier) :=
  callerReg rAdm rCartier ⟨1, by dsimp only [qRegs]; omega⟩

/-- Constant zero register for guard branch and rejecting halt. -/
abbrev rZero (rAdm rCartier : ℕ) : Fin (totalRegs rAdm rCartier) :=
  callerReg rAdm rCartier ⟨2, by dsimp only [qRegs]; omega⟩

/-- Temporary register holding `admCfgPtr` during Stage 3 setup. -/
abbrev rPtr (rAdm rCartier : ℕ) : Fin (totalRegs rAdm rCartier) :=
  callerReg rAdm rCartier ⟨3, by dsimp only [qRegs]; omega⟩

/-- Fair-coin draw register for Stage 6 (`FixedClaimFieldTally.branchCode`). -/
abbrev rDraw (rAdm rCartier : ℕ) : Fin (totalRegs rAdm rCartier) :=
  callerReg rAdm rCartier ⟨4, by dsimp only [qRegs]; omega⟩

/-- 8-register bank for Stages 1 and 2 (`PackedWords.code`). -/
@[expose] def bankGuess (rAdm rCartier : ℕ) : Fin 8 ↪ Fin (totalRegs rAdm rCartier) :=
  ⟨fun j => callerReg rAdm rCartier ⟨5 + j.val, by have := j.isLt; dsimp only [qRegs]; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [callerReg] at this; omega)⟩

/-- 9-register bank for Stage 5 (`SegmentIssuer.code`). -/
@[expose] def bankIssue (rAdm rCartier : ℕ) : Fin 9 ↪ Fin (totalRegs rAdm rCartier) :=
  ⟨fun j => callerReg rAdm rCartier ⟨13 + j.val, by have := j.isLt; dsimp only [qRegs]; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [callerReg] at this; omega)⟩

/-- 16-register bank for Stage 6 (`FixedClaimFieldTally.code`). -/
@[expose] def bankTally (rAdm rCartier : ℕ) : Fin 16 ↪ Fin (totalRegs rAdm rCartier) :=
  ⟨fun j => callerReg rAdm rCartier ⟨22 + j.val, by have := j.isLt; dsimp only [qRegs]; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [callerReg] at this; omega)⟩

/-- 48-register bank for Stage 4 (`LocalDirectoryGather.code`). -/
@[expose] def bankGather (rAdm rCartier : ℕ) : Fin 48 ↪ Fin (totalRegs rAdm rCartier) :=
  ⟨fun j => callerReg rAdm rCartier ⟨38 + j.val, by have := j.isLt; dsimp only [qRegs]; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [callerReg] at this; omega)⟩

/-- `rAdm`-register bank for Stage 3 (`AdmissionAndDirectory.code`). -/
@[expose] def bankAdm (rAdm rCartier : ℕ) : Fin rAdm ↪ Fin (totalRegs rAdm rCartier) :=
  ⟨fun j => callerReg rAdm rCartier ⟨86 + j.val, by have := j.isLt; dsimp only [qRegs]; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [callerReg] at this; omega)⟩

/-- `rCartier`-register bank for Stage 7 (`FixedCartierEntry`). -/
@[expose] def bankEntry (rAdm rCartier : ℕ) : Fin rCartier ↪ Fin (totalRegs rAdm rCartier) :=
  ⟨fun j => callerReg rAdm rCartier
      ⟨86 + rAdm + j.val, by have := j.isLt; dsimp only [qRegs]; omega⟩,
   fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [callerReg] at this; omega)⟩

private theorem rTopHdr_val (rAdm rCartier : ℕ) : (rTopHdr rAdm rCartier).val = 61 := rfl
private theorem rTmp_val (rAdm rCartier : ℕ) : (rTmp rAdm rCartier).val = 62 := rfl
private theorem rZero_val (rAdm rCartier : ℕ) : (rZero rAdm rCartier).val = 63 := rfl
private theorem rPtr_val (rAdm rCartier : ℕ) : (rPtr rAdm rCartier).val = 64 := rfl
private theorem rDraw_val (rAdm rCartier : ℕ) : (rDraw rAdm rCartier).val = 65 := rfl
private theorem bankGuess_val (rAdm rCartier : ℕ) (j : Fin 8) :
    (bankGuess rAdm rCartier j).val = 66 + j.val := by
  simp [bankGuess, callerReg]; omega
private theorem bankIssue_val (rAdm rCartier : ℕ) (j : Fin 9) :
    (bankIssue rAdm rCartier j).val = 74 + j.val := by
  simp [bankIssue, callerReg]; omega
private theorem bankTally_val (rAdm rCartier : ℕ) (j : Fin 16) :
    (bankTally rAdm rCartier j).val = 83 + j.val := by
  simp [bankTally, callerReg]; omega
private theorem bankGather_val (rAdm rCartier : ℕ) (j : Fin 48) :
    (bankGather rAdm rCartier j).val = 99 + j.val := by
  simp [bankGather, callerReg]; omega
private theorem bankAdm_val (rAdm rCartier : ℕ) (j : Fin rAdm) :
    (bankAdm rAdm rCartier j).val = 147 + j.val := by
  simp [bankAdm, callerReg]; omega
private theorem bankEntry_val (rAdm rCartier : ℕ) (j : Fin rCartier) :
    (bankEntry rAdm rCartier j).val = 147 + rAdm + j.val := by
  simp [bankEntry, callerReg]; omega

/-- Initial caller data with only register `0` set to `topHdrPtr` and all others `0`. -/
@[expose] def initialCaller (rAdm rCartier topHdrPtr : ℕ) (mem : ℕ → ℕ) :
    Data (qRegs rAdm rCartier) :=
  ⟨fun j => if j.val = 0 then topHdrPtr else 0, mem⟩

theorem initialCaller_bounded {w rAdm rCartier topHdrPtr : ℕ} {mem : ℕ → ℕ}
    (hPtr : Fits w topHdrPtr) (hMem : ∀ j, Fits w (mem j)) :
    (initialCaller rAdm rCartier topHdrPtr mem).Bounded w := by
  refine ⟨fun j => ?_, hMem⟩
  dsimp only [initialCaller]
  split_ifs
  · exact hPtr
  · exact hPtr.of_le (Nat.zero_le _)

/-! ### Straight-line header loader helpers -/

private def loadOff {r : ℕ} (baseReg tmp dst : Fin r) (off : ℕ) : Code .exact r :=
  .seq (.op (.const tmp off))
    (.seq (.op (.exactBin .add tmp baseReg tmp)) (.op (.load dst tmp)))

private theorem exec_loadOff {r w : ℕ} (x : Data r) (baseReg tmp dst : Fin r) (off : ℕ)
    (hne : baseReg ≠ tmp) (hof : Fits w off) (hsum : Fits w (x.regs baseReg + off)) :
    ∃ y, ExecWithin w (loadOff baseReg tmp dst off) x y 3 ∧
      y.regs dst = x.mem (x.regs baseReg + off) ∧
      (∀ i, i ≠ tmp → i ≠ dst → y.regs i = x.regs i) ∧
      y.mem = x.mem := by
  wram_exec [loadOff, hne]
  wram_simp
  intro i hit hid
  wram_simp

/-- Set `dst_k ← mem[baseReg + k]` for `k = 0 .. m - 1`. -/
private def loadArray {r : ℕ} (baseReg tmp : Fin r) : (m : ℕ) → (Fin m → Fin r) → Code .exact r
  | 0, _ => .op (.copy baseReg baseReg)
  | m + 1, dsts =>
    (loadArray baseReg tmp m (fun i => dsts i.castSucc)).seq
      (loadOff baseReg tmp (dsts (Fin.last m)) m)

private theorem exec_loadArray {r w : ℕ} (baseReg tmp : Fin r) (hbt : baseReg ≠ tmp)
    (m : ℕ) (dsts : Fin m → Fin r)
    (hdB : ∀ i, dsts i ≠ baseReg) (hdT : ∀ i, dsts i ≠ tmp) (hdInj : Function.Injective dsts)
    (x : Data r) (hFitM : Fits w m) (hFitSum : Fits w (x.regs baseReg + m)) :
    ∃ y, ExecWithin w (loadArray baseReg tmp m dsts) x y (3 * m + 1) ∧
      y.mem = x.mem ∧
      (∀ i : Fin m, y.regs (dsts i) = x.mem (x.regs baseReg + i.val)) ∧
      (∀ q : Fin r, q ≠ tmp → (∀ i, q ≠ dsts i) → y.regs q = x.regs q) := by
  induction m generalizing x with
  | zero =>
    exact ⟨x, ExecWithin.copy_self, rfl, fun i => i.elim0, fun _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨y1, hy1, hy1Mem, hy1Arr, hy1Pres⟩ :=
      ih (fun i => dsts i.castSucc) (fun i => hdB _) (fun i => hdT _)
        (fun _ _ h => Fin.castSucc_injective m (hdInj h)) x
        (hFitM.of_le (by omega)) (hFitSum.of_le (by omega))
    have hy1Base : y1.regs baseReg = x.regs baseReg :=
      hy1Pres baseReg hbt (fun i => (hdB _).symm)
    obtain ⟨y2, eLast, hLastDst, hLastPres, hLastMem⟩ :=
      exec_loadOff y1 baseReg tmp (dsts (Fin.last m)) m hbt
        (hFitM.of_le (by omega)) (hy1Base ▸ hFitSum.of_le (by omega))
    refine ⟨y2, (hy1.seq eLast).mono (by omega), hLastMem.trans hy1Mem, fun i => ?_,
      fun q hqt hqd => ?_⟩
    · refine Fin.lastCases ?_ ?_ i
      · rw [Fin.val_last, hLastDst, hy1Base, hy1Mem]
      · intro j
        have hne : dsts j.castSucc ≠ dsts (Fin.last m) :=
          fun h => (Fin.castSucc_ne_last j) (hdInj h)
        rw [Fin.val_castSucc, hLastPres _ (hdT _) hne, hy1Arr j]
    · exact (hLastPres q hqt (hqd (Fin.last m))).trans
        (hy1Pres q hqt (fun j => hqd j.castSucc))

/-! ### Stage preparation blocks -/

/-- A bank above the address scratch register is disjoint from both header registers. -/
private theorem load_disjoint {rAdm rCartier n : ℕ}
    (bank : Fin n ↪ Fin (totalRegs rAdm rCartier))
    (high : ∀ i, rTmp rAdm rCartier < bank i) :
    rTopHdr rAdm rCartier ≠ rTmp rAdm rCartier ∧
    (∀ i, rTopHdr rAdm rCartier ≠ bank i) ∧ (∀ i, bank i ≠ rTmp rAdm rCartier) := by
  have lt : rTopHdr rAdm rCartier < rTmp rAdm rCartier := by
    rw [Fin.lt_def, rTopHdr_val, rTmp_val]
    decide
  exact ⟨lt.ne, fun i => (lt.trans (high i)).ne, fun i => (high i).ne'⟩

private theorem gather_ne_adm {rAdm rCartier : ℕ} (i : Fin 48) (j : Fin rAdm) :
    bankGather rAdm rCartier i ≠ bankAdm rAdm rCartier j := by
  simp only [Ne, Fin.ext_iff, bankGather_val, bankAdm_val]
  omega

private def prepA (rAdm rCartier : ℕ) : Code .exact (totalRegs rAdm rCartier) :=
  let top := rTopHdr rAdm rCartier
  let tmp := rTmp rAdm rCartier
  let bg := bankGuess rAdm rCartier
  ((loadOff top tmp (bg 0) 0).seq (loadOff top tmp (bg 1) 1)).seq
    ((loadOff top tmp (bg 2) 2).seq
      ((Code.op (.const (bg 3) 0)).seq
        ((Code.op (.const (bg 4) 1)).seq
          ((Code.op (.const (bg 5) 0)).seq
            ((Code.op (.const (bg 6) 0)).seq (Code.op (.const (bg 7) 0)))))))

private theorem exec_prepA {w rAdm rCartier topPtr : ℕ} (tcfg : TailCfg)
    (x : Data (totalRegs rAdm rCartier))
    (hTop : x.regs (rTopHdr rAdm rCartier) = topPtr)
    (hStored : tcfg.Stored x.mem topPtr)
    (hFit12 : Fits w 12) (hFitTop : Fits w (topPtr + 11)) :
    ∃ y, ExecWithin w (prepA rAdm rCartier) x y 14 ∧
      y.mem = x.mem ∧
      y.regs (rTopHdr rAdm rCartier) = topPtr ∧
      y.comap (bankGuess rAdm rCartier) =
        PackedWords.initial tcfg.digits tcfg.cABase tcfg.kTimesJ x.mem := by
  obtain ⟨base, count, digits, _⟩ := hStored
  obtain ⟨ht, hb, htmp⟩ := load_disjoint (bankGuess rAdm rCartier)
    (fun i => by rw [Fin.lt_def, rTmp_val, bankGuess_val]; omega)
  have inj := (bankGuess rAdm rCartier).injective
  wram_exec [prepA, loadOff, hTop, base, count, digits]
  wram_simp [hTop]
  apply Data.ext
  · funext i
    fin_cases i <;> wram_simp [Data.comap_regs, PackedWords.initial] <;> rfl
  · rfl

private def prepB (rAdm rCartier : ℕ) : Code .exact (totalRegs rAdm rCartier) :=
  let top := rTopHdr rAdm rCartier
  let tmp := rTmp rAdm rCartier
  let bg := bankGuess rAdm rCartier
  ((loadOff top tmp (bg 0) 3).seq (loadOff top tmp (bg 1) 4)).seq
    ((Code.op (.const (bg 2) 1)).seq
      ((Code.op (.const (bg 3) 0)).seq
        ((Code.op (.const (bg 4) 1)).seq
          ((Code.op (.const (bg 5) 0)).seq
            ((Code.op (.const (bg 6) 0)).seq (Code.op (.const (bg 7) 0)))))))

private theorem exec_prepB {w rAdm rCartier topPtr : ℕ} (tcfg : TailCfg)
    (x : Data (totalRegs rAdm rCartier))
    (hTop : x.regs (rTopHdr rAdm rCartier) = topPtr)
    (hStored : tcfg.Stored x.mem topPtr)
    (hFit12 : Fits w 12) (hFitTop : Fits w (topPtr + 11)) :
    ∃ y, ExecWithin w (prepB rAdm rCartier) x y 12 ∧
      y.mem = x.mem ∧
      y.regs (rTopHdr rAdm rCartier) = topPtr ∧
      y.comap (bankGuess rAdm rCartier) =
        PackedWords.initial 1 tcfg.cBBase tcfg.guardBits x.mem := by
  obtain ⟨_, _, _, base, count, _⟩ := hStored
  obtain ⟨ht, hb, htmp⟩ := load_disjoint (bankGuess rAdm rCartier)
    (fun i => by rw [Fin.lt_def, rTmp_val, bankGuess_val]; omega)
  have inj := (bankGuess rAdm rCartier).injective
  wram_exec [prepB, loadOff, hTop, base, count]
  wram_simp [hTop]
  apply Data.ext
  · funext i
    fin_cases i <;> wram_simp [Data.comap_regs, PackedWords.initial] <;> rfl
  · rfl

private def prepAdm {rAdm rCartier : ℕ} (admIn : Fin 13 → Fin rAdm) :
    Code .exact (totalRegs rAdm rCartier) :=
  ((loadOff (rTopHdr rAdm rCartier) (rTmp rAdm rCartier) (rPtr rAdm rCartier) 5).seq
    (loadArray (rPtr rAdm rCartier) (rTmp rAdm rCartier) 13
      (fun i => bankAdm rAdm rCartier (admIn i)))).seq
    (.op (.const (rZero rAdm rCartier) 0))

private theorem exec_prepAdm {w rAdm rCartier topPtr : ℕ} (admIn : Fin 13 → Fin rAdm)
    (hAdmInInj : Function.Injective admIn) (tcfg : TailCfg) (acfg : AdmCfg)
    (x : Data (totalRegs rAdm rCartier))
    (hTop : x.regs (rTopHdr rAdm rCartier) = topPtr)
    (hStored : tcfg.Stored x.mem topPtr)
    (hAdmStored : acfg.Stored x.mem tcfg.admCfgPtr)
    (hFit13 : Fits w 13) (hFitTop : Fits w (topPtr + 11))
    (hFitAdm : Fits w (tcfg.admCfgPtr + 13)) :
    ∃ y, ExecWithin w (prepAdm (rCartier := rCartier) admIn) x y 44 ∧
      y.mem = x.mem ∧
      y.regs (rTopHdr rAdm rCartier) = topPtr ∧
      y.regs (rZero rAdm rCartier) = 0 ∧
      ∀ i : Fin 13, y.regs (bankAdm rAdm rCartier (admIn i)) = acfg.valAt i := by
  obtain ⟨_, _, _, _, _, ptr, _⟩ := hStored
  have ne : rPtr rAdm rCartier ≠ rTmp rAdm rCartier := by simp [Ne, Fin.ext_iff]
  obtain ⟨diff, topAdm, admTmp⟩ := load_disjoint (bankAdm rAdm rCartier)
    (fun i => by rw [Fin.lt_def, rTmp_val, bankAdm_val]; omega)
  wram_exec [prepAdm, loadOff, hTop, ptr]
  wram_call (exec_loadArray _ _ ne 13 (fun i => bankAdm rAdm rCartier (admIn i))
    (hdInj := (bankAdm rAdm rCartier).injective.comp hAdmInInj)) with y ⟨hm, regs, frame⟩
  · wram_exec
    refine ⟨hm, ?_, by wram_simp, fun i => ?_⟩
    · have htop (i : Fin 13) := topAdm (admIn i)
      have htz : rTopHdr rAdm rCartier ≠ rZero rAdm rCartier := by
        simp [Ne, Fin.ext_iff]
      have htp : rTopHdr rAdm rCartier ≠ rPtr rAdm rCartier := by
        simp [Ne, Fin.ext_iff]
      wram_simp [frame _ diff htop, hTop]
    · have hne : bankAdm rAdm rCartier (admIn i) ≠ rZero rAdm rCartier := by
        simp only [Ne, Fin.ext_iff, bankAdm_val, rZero_val]
        omega
      wram_simp [regs i, hAdmStored i]
  · intro i
    simp only [Ne, Fin.ext_iff, bankAdm_val, rPtr_val]
    omega

private def prepGather {rAdm rCartier : ℕ} (admLam : Fin rAdm) :
    Code .exact (totalRegs rAdm rCartier) :=
  (loadOff (rTopHdr rAdm rCartier) (rTmp rAdm rCartier)
    (bankGather rAdm rCartier LocalDirectoryGather.hdrBase) 6).seq
    (.op (.copy (bankGather rAdm rCartier LocalDirectoryGather.basePtr)
      (bankAdm rAdm rCartier admLam)))

private theorem exec_prepGather {w rAdm rCartier topPtr lamIdx : ℕ} (admLam : Fin rAdm)
    (tcfg : TailCfg) (x : Data (totalRegs rAdm rCartier))
    (hTop : x.regs (rTopHdr rAdm rCartier) = topPtr)
    (hLam : x.regs (bankAdm rAdm rCartier admLam) = lamIdx)
    (hStored : tcfg.Stored x.mem topPtr)
    (hFit12 : Fits w 12) (hFitTop : Fits w (topPtr + 11)) :
    ∃ y, ExecWithin w (prepGather (rCartier := rCartier) admLam) x y 4 ∧
      y.mem = x.mem ∧
      y.regs (rTopHdr rAdm rCartier) = topPtr ∧
      y.regs (bankGather rAdm rCartier LocalDirectoryGather.hdrBase) = tcfg.gatherHdr ∧
      y.regs (bankGather rAdm rCartier LocalDirectoryGather.basePtr) = lamIdx := by
  obtain ⟨_, _, _, _, _, _, ptr, _⟩ := hStored
  obtain ⟨ht, hb, _⟩ := load_disjoint (bankGather rAdm rCartier)
    (fun i => by rw [Fin.lt_def, rTmp_val, bankGather_val]; omega)
  have htmp : bankAdm rAdm rCartier admLam ≠ rTmp rAdm rCartier := by
    simp only [Ne, Fin.ext_iff, rTmp_val, bankAdm_val]
    omega
  have hsep (i : Fin 48) := (gather_ne_adm (rCartier := rCartier) i admLam).symm
  have inj := (bankGather rAdm rCartier).injective
  wram_exec [prepGather, loadOff, hTop, hLam, ptr]
  wram_simp [hTop]

private def prepIssue (rAdm rCartier : ℕ) : Code .exact (totalRegs rAdm rCartier) :=
  let top := rTopHdr rAdm rCartier
  let tmp := rTmp rAdm rCartier
  let bi := bankIssue rAdm rCartier
  ((loadOff top tmp (bi 7) 7).seq (loadOff top tmp (bi 8) 8)).seq
    ((loadOff top tmp (bi 6) 9).seq
      ((Code.op (.const (bi 1) 1)).seq (Code.op (.const (bi 4) 0))))

private theorem exec_prepIssue {w rAdm rCartier topPtr : ℕ} (tcfg : TailCfg)
    (x : Data (totalRegs rAdm rCartier))
    (hTop : x.regs (rTopHdr rAdm rCartier) = topPtr)
    (hStored : tcfg.Stored x.mem topPtr)
    (hRecsEnd : tcfg.recsEnd = tcfg.recsBase + 12 * tcfg.J)
    (hFit12 : Fits w 12) (hFitTop : Fits w (topPtr + 11)) :
    ∃ y, ExecWithin w (prepIssue rAdm rCartier) x y 11 ∧
      y.mem = x.mem ∧
      y.regs (rTopHdr rAdm rCartier) = topPtr ∧
      SegmentIssuer.Inv x.mem tcfg.J (tcfg.recsBase + 12 * tcfg.J)
        (y.comap (bankIssue rAdm rCartier)) tcfg.recsBase := by
  obtain ⟨_, _, _, _, _, _, _, first, last, stride, _⟩ := hStored
  obtain ⟨ht, hb, htmp⟩ := load_disjoint (bankIssue rAdm rCartier)
    (fun i => by rw [Fin.lt_def, rTmp_val, bankIssue_val]; omega)
  have inj := (bankIssue rAdm rCartier).injective
  wram_exec [prepIssue, loadOff, hTop, first, last, stride, hRecsEnd]
  wram_simp [hTop]
  constructor <;> wram_simp [Data.comap_regs, Data.comap_mem]

private def prepTC {rAdm rCartier : ℕ} (cartierCfgReg : Fin rCartier) :
    Code .exact (totalRegs rAdm rCartier) :=
  (loadOff (rTopHdr rAdm rCartier) (rTmp rAdm rCartier)
    (bankTally rAdm rCartier FixedClaimFieldTally.cfgReg) 10).seq
    (loadOff (rTopHdr rAdm rCartier) (rTmp rAdm rCartier)
      (bankEntry rAdm rCartier cartierCfgReg) 11)

private theorem exec_prepTC {w rAdm rCartier topPtr : ℕ} (cartierCfgReg : Fin rCartier)
    (tcfg : TailCfg) (x : Data (totalRegs rAdm rCartier))
    (hTop : x.regs (rTopHdr rAdm rCartier) = topPtr)
    (hStored : tcfg.Stored x.mem topPtr)
    (hFit12 : Fits w 12) (hFitTop : Fits w (topPtr + 11)) :
    ∃ y, ExecWithin w (prepTC (rAdm := rAdm) cartierCfgReg) x y 6 ∧
      y.mem = x.mem ∧
      y.regs (bankTally rAdm rCartier FixedClaimFieldTally.cfgReg) = tcfg.tallyCfgPtr ∧
      y.regs (bankEntry rAdm rCartier cartierCfgReg) = tcfg.cartierCfgPtr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, tally, entry⟩ := hStored
  obtain ⟨ht, hb, htmp⟩ := load_disjoint (bankTally rAdm rCartier)
    (fun i => by rw [Fin.lt_def, rTmp_val, bankTally_val]; omega)
  have hsep (i : Fin 16) : bankTally rAdm rCartier i ≠ bankEntry rAdm rCartier cartierCfgReg := by
    simp only [Ne, Fin.ext_iff, bankTally_val, bankEntry_val]
    omega
  wram_exec [prepTC, loadOff, hTop, tally, entry]
  wram_simp

/-! ### The fixed-before-`n` 7-stage tail program -/

/-- Only these instructions determine the choice of tally in the fixed program.
The table, exponents, prime and time allowance are supplied separately. -/
structure TallyCode (rAdm rCartier : ℕ) where
  branch : ℕ → ℕ → List (Jobs.Instruction .exact (totalRegs rAdm rCartier))
  size : ℕ
  length : ∀ pc entry, (branch pc entry).length = size

/-- The finite field implementation. -/
@[expose] def fieldCode (rAdm rCartier : ℕ) : TallyCode rAdm rCartier where
  branch := FixedClaimFieldTally.branchCode (bankTally rAdm rCartier) (rDraw rAdm rCartier)
  size := (FixedClaimFieldTally.code.rename (bankTally rAdm rCartier)).size + 7
  length := FixedClaimFieldTally.branchCode_length (bankTally rAdm rCartier) (rDraw rAdm rCartier)

/-- Correctness at one input of a previously fixed tally. The same evaluation
function must work for every vector of word-sized claim sums. The continuation
can be any weighted computation that sees the unchanged entry bank and memory.
The Cartier law and the issued jobs enter only when the two stages are composed. -/
structure TallySpec {rAdm rCartier : ℕ} (code : TallyCode rAdm rCartier)
    (w Kcard J : ℕ) (tcfg : TailCfg) where
  eval : (Fin Kcard → ℕ) → ℕ
  extra : ℕ
  Ready : (ℕ → ℕ) → Prop
  weight : ∀ {pc entryPc fuel budget : ℕ}
    (program : List (Jobs.Instruction .exact (totalRegs rAdm rCartier)))
    (x : Data (totalRegs rAdm rCartier)) (t : Fin Kcard → ℕ)
    (f : Option (JobPath (totalRegs rAdm rCartier)) → ℤ) (value : ℤ),
    Cslib.Program.Contains program pc (code.branch pc entryPc) →
    x.regs (bankTally rAdm rCartier 0) = tcfg.tallyCfgPtr →
    Ready x.mem → 0 < J → (∀ i, Fits w (t i)) →
    (∀ i : Fin Kcard, (∑ k : Fin J, x.mem (tcfg.cABase + i.val * J + k.val)) = t i) →
    FixedClaimFieldTally.ticks Kcard J + 5 * Kcard + 3 + extra + budget ≤ fuel →
    f (some ⟨.halt 0, []⟩) = 0 →
    (∀ (z : Data (totalRegs rAdm rCartier)) (l : ℕ), budget ≤ l →
      z.comap (bankEntry rAdm rCartier) = x.comap (bankEntry rAdm rCartier) →
      jobMass w program f l entryPc z = value) →
    jobMass w program f fuel pc x = (eval t : ℤ) * value

/-- The original field product followed by its additive coordinate. -/
@[expose] def fieldSpec {p : ℕ} {K : Type*} [Field K] [Fintype K]
    {w rAdm rCartier Kcard J : ℕ} (tcfg : TailCfg) (cfg : FixedClaimFieldTally.TallyCfg)
    (enc : K ≃ Fin (Fintype.card K)) (φ : K → ZMod p) (s : Fin Kcard → K)
    (hφ : ∀ x, (φ x).val < Kcard)
    (hK : cfg.K = Kcard) (hJ : cfg.J = J) (hCA : cfg.cABase = tcfg.cABase) :
    TallySpec (fieldCode rAdm rCartier) w Kcard J tcfg where
  eval t := (φ (∏ i, s i ^ t i)).val
  extra := 0
  Ready mem :=
    cfg.Stored mem tcfg.tallyCfgPtr ∧
    cfg.q = Fintype.card K ∧ cfg.oneCode = (enc 1).val ∧
    (∀ i : Fin Kcard, mem (cfg.scalarsPtr + i.val) = (enc (s i)).val) ∧
    CompressorFieldTally.Tables enc φ mem cfg.powPtr cfg.mulPtr cfg.phiPtr ∧
    Fits w (tcfg.tallyCfgPtr + 8) ∧
    Fits w (Fintype.card K * Fintype.card K + cfg.powPtr) ∧
    Fits w (Fintype.card K * Fintype.card K + cfg.mulPtr) ∧
    Fits w (Fintype.card K + cfg.phiPtr) ∧
    Fits w (cfg.cABase + Kcard * J) ∧ Fits w (cfg.scalarsPtr + Kcard)
  weight := by
    intro pc entryPc fuel budget program x t f value hPlaced hcfg hReady _ hFit ht hClock hr next
    subst hK hJ
    obtain ⟨hs, hq, hone, hsc, htab, hcf, hpf, hmf, hφf, hcaf, hsf⟩ := hReady
    rw [← hCA] at ht
    have hRes := FixedClaimFieldTally.branchCode_weight program x f value
      (bankTally rAdm rCartier) (rDraw rAdm rCartier) cfg tcfg.tallyCfgPtr enc φ s
      (bankEntry rAdm rCartier) hPlaced hcfg hs hq hone hsc
      htab hcf hpf hmf hφf hcaf hsf (fun i => by rw [ht i]; exact hFit i) hφ
      (fun i h => by have := congrArg Fin.val h; rw [bankTally_val, rDraw_val] at this; omega)
      (fun i h => by have := congrArg Fin.val h; rw [bankEntry_val, rDraw_val] at this; omega)
      (fun i j h => by
        have := congrArg Fin.val h; rw [bankTally_val, bankEntry_val] at this; omega)
      hClock hr next
    simpa only [ht] using hRes

private def tailSuffix {rAdm rCartier : ℕ} (code : TallyCode rAdm rCartier)
    (admCode : Code .exact rAdm) (admIn : Fin 13 → Fin rAdm) (admOk admLam : Fin rAdm)
    (cartierCode : Code .exact rCartier) (cartierCfgReg cartierOut : Fin rCartier)
    (pc3a : ℕ) :
    List (Jobs.Instruction .exact (totalRegs rAdm rCartier)) :=
  let admStage := (prepAdm (rCartier := rCartier) admIn).seq
    (admCode.rename (bankAdm rAdm rCartier))
  let s3a := (admStage.assemble pc3a).map Jobs.Instruction.native
  let pc3b := pc3a + s3a.length
  let gatherStage := (prepGather (rCartier := rCartier) admLam).seq
    (LocalDirectoryGather.code.rename (bankGather rAdm rCartier))
  let pc4 := pc3b + 1
  let s4 := (gatherStage.assemble pc4).map Jobs.Instruction.native
  let pc5a := pc4 + s4.length
  let s5a := ((prepIssue rAdm rCartier).assemble pc5a).map Jobs.Instruction.native
  let pc5b := pc5a + s5a.length
  let s5b := (SegmentIssuer.code pc5b).map (Jobs.Instruction.rename (bankIssue rAdm rCartier))
  let pc6a := pc5b + s5b.length
  let s6a := ((prepTC (rAdm := rAdm) cartierCfgReg).assemble pc6a).map Jobs.Instruction.native
  let pc6b := pc6a + s6a.length
  let entryPc := pc6b + code.size
  let s6b := code.branch pc6b entryPc
  let s7a := ((cartierCode.rename (bankEntry rAdm rCartier)).assemble entryPc).map
    Jobs.Instruction.native
  let rejectPc := entryPc + s7a.length + 1
  let s3b : List (Jobs.Instruction .exact (totalRegs rAdm rCartier)) :=
    [.native (.branch (.eq (bankAdm rAdm rCartier admOk) (rZero rAdm rCartier)) rejectPc)]
  let s7b : List (Jobs.Instruction .exact (totalRegs rAdm rCartier)) :=
    [.native (.halt (bankEntry rAdm rCartier cartierOut)),
     .native (.halt (rZero rAdm rCartier))]
  s3a ++ (s3b ++ (s4 ++ (s5a ++ (s5b ++ (s6a ++ (s6b ++ (s7a ++ s7b)))))))

/-- The single fixed-before-`n` 7-stage tail for `NativeJobColumnSingleton.program`. -/
def tailCodeWith {rAdm rCartier : ℕ} (code : TallyCode rAdm rCartier)
    (admCode : Code .exact rAdm) (admIn : Fin 13 → Fin rAdm) (admOk admLam : Fin rAdm)
    (cartierCode : Code .exact rCartier) (cartierCfgReg cartierOut : Fin rCartier) :
    List (Jobs.Instruction .exact (totalRegs rAdm rCartier)) :=
  let pc0 := entryAt (qRegs rAdm rCartier + 9) (prologue (qRegs rAdm rCartier)).length
  let s1a := ((prepA rAdm rCartier).assemble pc0).map Jobs.Instruction.native
  let pc1 := pc0 + s1a.length
  let s1b := ((PackedWords.code.rename (bankGuess rAdm rCartier)).assemble pc1).map
    Jobs.Instruction.native
  let pc2a := pc1 + s1b.length
  let s2a := ((prepB rAdm rCartier).assemble pc2a).map Jobs.Instruction.native
  let pc2b := pc2a + s2a.length
  let s2b := ((PackedWords.code.rename (bankGuess rAdm rCartier)).assemble pc2b).map
    Jobs.Instruction.native
  let pc3a := pc2b + s2b.length
  s1a ++ (s1b ++ (s2a ++ (s2b ++
    tailSuffix code admCode admIn admOk admLam cartierCode cartierCfgReg cartierOut pc3a)))

/-- Worst-case clock of Stages 3–7 (after drawing `cA` and `cB`). -/
@[expose] def branchClock (K J admT gatherT issueBound entryT : ℕ) : ℕ :=
  44 + admT + 2 + 4 + gatherT + 11 + issueBound + 6 +
    FixedClaimFieldTally.ticks K J + 5 * K + entryT + 4

/-- Worst-case clock of all 7 stages of `tailCodeWith`. -/
@[expose] def tailClock (digits K J guardBits admT gatherT issueBound entryT : ℕ) : ℕ :=
  14 + PackedWords.ticks digits (K * J) + 12 + PackedWords.ticks 1 guardBits +
    branchClock K J admT gatherT issueBound entryT

private theorem loadOff_preserves {r : ℕ} {baseReg tmp dst q : Fin r} {off : ℕ}
    (h1 : q ≠ tmp) (h2 : q ≠ dst) : (loadOff baseReg tmp dst off).Preserves q := by
  simp [loadOff, Code.Preserves, Op.dest, Op.exactBin, h1.symm, h2.symm]

private theorem loadArray_preserves {r : ℕ} {baseReg tmp : Fin r} :
    ∀ {m : ℕ} {dst : Fin m → Fin r} {q : Fin r},
      q ≠ baseReg → q ≠ tmp → (∀ i, q ≠ dst i) → (loadArray baseReg tmp m dst).Preserves q
  | 0, _, _, hbase, _, _ => fun h => hbase (Option.some.inj h).symm
  | m + 1, dst, q, hbase, htmp, hdst => by
    unfold loadArray
    refine ⟨loadArray_preserves hbase htmp (fun i => hdst i.castSucc),
      loadOff_preserves htmp (hdst (Fin.last m))⟩

private theorem prepAdm_preserves {rAdm rCartier : ℕ} (admIn : Fin 13 → Fin rAdm)
    {q : Fin (totalRegs rAdm rCartier)}
    (high : rPtr rAdm rCartier < q) (hin : ∀ i, q ≠ bankAdm rAdm rCartier (admIn i)) :
    (prepAdm (rCartier := rCartier) admIn).Preserves q := by
  have tmp : q ≠ rTmp rAdm rCartier :=
    (lt_trans (show rTmp rAdm rCartier < rPtr rAdm rCartier by simp [Fin.lt_def]) high).ne'
  have zero : rZero rAdm rCartier ≠ q :=
    (lt_trans (show rZero rAdm rCartier < rPtr rAdm rCartier by simp [Fin.lt_def]) high).ne
  exact ⟨⟨loadOff_preserves tmp high.ne', loadArray_preserves high.ne' tmp hin⟩,
    fun h => zero (Option.some.inj h)⟩

private theorem prepGather_preserves {rAdm rCartier : ℕ} (admLam : Fin rAdm)
    {q : Fin (totalRegs rAdm rCartier)}
    (htmp : q ≠ rTmp rAdm rCartier)
    (hg0 : q ≠ bankGather rAdm rCartier LocalDirectoryGather.hdrBase)
    (hg1 : q ≠ bankGather rAdm rCartier LocalDirectoryGather.basePtr) :
    (prepGather (rCartier := rCartier) admLam).Preserves q := by
  unfold prepGather
  exact ⟨loadOff_preserves htmp hg0, fun h => hg1 (Option.some.inj h).symm⟩

/-- A deterministic stage ends at the next assembled block and emits no jobs. -/
private theorem emitStage {r w pc t : ℕ} {p : List (Jobs.Instruction .exact r)}
    {c : Code .exact r} {x y : Data r} (he : Exec w c x y t)
    (placed : Cslib.Program.Contains p pc ((c.assemble pc).map Jobs.Instruction.native)) :
    Emission w p ⟨pc, x⟩ ⟨pc + ((c.assemble pc).map Jobs.Instruction.native).length, y⟩ t [] := by
  rw [List.length_map, Code.length_assemble]
  exact Emission.assemble he placed

-- Peel one assembled block and advance the placement witness for the remaining stages.
private theorem splitPlaced {α : Type*} {p block rest : List α} {pc : ℕ}
    (h : Cslib.Program.Contains p pc (block ++ rest)) :
    Cslib.Program.Contains p pc block ∧ Cslib.Program.Contains p (pc + block.length) rest :=
  ⟨h.append_left, h.append_right⟩

/-- Stages 3–7 weight for a fixed `(cA, cB)` already installed in `y2.mem`. -/
private theorem localGuard_branch_weight
    {w rAdm rCartier topPtr n Kcard J digits
      admT gatherT issueBound entryT R card fuel pc3a : ℕ}
    (admCode : Code .exact rAdm) (admIn : Fin 13 → Fin rAdm) (admOk admLam : Fin rAdm)
    (hAdmInInj : Function.Injective admIn)
    (cartierCode : Code .exact rCartier) (cartierCfgReg cartierOut : Fin rCartier)
    (program : List (Jobs.Instruction .exact (totalRegs rAdm rCartier)))
    (d : Desc) (tcfg : TailCfg) (acfg : AdmCfg)
    {code : TallyCode rAdm rCartier} (spec : TallySpec code w Kcard J tcfg)
    (cA : Fin (Kcard * J) → BitString digits)
    (admit : Prop) [Decidable admit] (lamIdx : ℕ) (segs : List Segments)
    (P : Data rCartier → Prop) (law : PMF Bool)
    (y2 : Data (totalRegs rAdm rCartier))
    (hPlaced3 : Cslib.Program.Contains program pc3a
      (tailSuffix code admCode admIn admOk admLam cartierCode cartierCfgReg cartierOut pc3a))
    (hTop : y2.regs (rTopHdr rAdm rCartier) = topPtr)
    (hTailStored : tcfg.Stored y2.mem topPtr)
    (hAdmStored : acfg.Stored y2.mem tcfg.admCfgPtr)
    (hRecsEnd : tcfg.recsEnd = tcfg.recsBase + 12 * tcfg.J)
    (hJEq : tcfg.J = J) (hJPos : 0 < J)
    (hFit13 : Fits w 13) (hFitTop : Fits w (topPtr + 11))
    (hFitAdmCfg : Fits w (tcfg.admCfgPtr + 13))
    (hFitRecsEnd : Fits w (tcfg.recsBase + 12 * J))
    (hAdmFit2 : ∀ q, Fits w (y2.regs (bankAdm rAdm rCartier q)))
    (hGathFit2 : ∀ q, Fits w (y2.regs (bankGather rAdm rCartier q)))
    (hMemFit2 : ∀ t, Fits w (y2.mem t))
    (hCARead : ∀ (i : Fin Kcard) (j : Fin J),
      y2.mem (tcfg.cABase + i.val * J + j.val) = (guessedClaims cA j i).val)
    -- Stage 3: AdmissionAndDirectory
    (hAdmExec : ∀ z : Data rAdm, z.mem = y2.mem →
      (∀ i : Fin 13, z.regs (admIn i) = acfg.valAt i) →
      ∃ y3, ExecWithin w admCode z y3 admT ∧
        y3.regs admOk = (decide admit).toNat ∧
        (admit → y3.regs admLam = lamIdx) ∧
        (admit → tcfg.Stored y3.mem topPtr))
    -- Stage 4: LocalDirectoryGather (only needed when `admit` holds)
    (hGatherExec : ∀ (y3 : Data (totalRegs rAdm rCartier)), admit →
      (∃ z : Data rAdm, z.mem = y2.mem ∧ (∀ i : Fin 13, z.regs (admIn i) = acfg.valAt i) ∧
        ExecWithin w admCode z (y3.comap (bankAdm rAdm rCartier)) admT) →
      y3.regs (bankGather rAdm rCartier LocalDirectoryGather.hdrBase) = tcfg.gatherHdr →
      y3.regs (bankGather rAdm rCartier LocalDirectoryGather.basePtr) = lamIdx →
      ∃ y4, ExecWithin w LocalDirectoryGather.code
          (y3.comap (bankGather rAdm rCartier)) y4 gatherT ∧
        segs.length = J ∧
        (∀ i : Fin segs.length, Stored w y4.mem J (tcfg.recsBase + 12 * i.val) segs[i.val]) ∧
        (segs.map fun sg => sg.ticks + 1).sum + 2 ≤ issueBound ∧
        (∀ sg ∈ segs, sg.bits.length ≤ n.sqrt) ∧
        tcfg.Stored y4.mem topPtr ∧
        spec.Ready y4.mem ∧
        (∀ i : Fin Kcard, Fits w (totals (guessedClaims cA) i)) ∧
        (∀ (i : Fin Kcard) (j : Fin J),
          y4.mem (tcfg.cABase + i.val * J + j.val) = y2.mem (tcfg.cABase + i.val * J + j.val)) ∧
        (∀ u : Data rCartier, u.mem = y4.mem → u.regs cartierCfgReg = tcfg.cartierCfgPtr →
          (∀ t, Fits w (u.mem t)) →
          ExecRandLaw w cartierCode u P entryT R (fun v => decide (v.regs cartierOut = 1)) law ∧
          AtDepth R (codeComp w cartierCode u) ∧
          law true = (card : ENNReal) / 2 ^ R))
    (hFuel : branchClock Kcard J admT gatherT issueBound (entryT + spec.extra) ≤ fuel) :
    ((OracleComp.interpret (spec := unifSpec) answers
      (nativeJobs w program fuel (.running ⟨pc3a, y2⟩))).map
        (fun o => o.elim 0 (fun z => (z.accepted n.sqrt).elim 0 (privateWeight n d)))).sum =
      if admit then
        (spec.eval (totals (guessedClaims cA)) : ℤ) *
          ((card : ℤ) * privateWeight n d (segs.map Segments.bits))
      else 0 := by
  -- Read the blocks and their program counters directly from the assembled suffix.
  unfold tailSuffix at hPlaced3
  extract_lets admStage s3a pc3b gatherStage pc4 s4 pc5a s5a pc5b s5b pc6a s6a pc6b
    entryPc s6b s7a rejectPc s3b s7b at hPlaced3
  obtain ⟨hS3a, hRest3b⟩ := splitPlaced hPlaced3
  obtain ⟨hS3b, hRest4⟩ := splitPlaced hRest3b
  have hBranchInstr := hS3b.head
  obtain ⟨hS4, hRest5a⟩ := splitPlaced hRest4
  obtain ⟨hS5a, hRest5b⟩ := splitPlaced hRest5a
  obtain ⟨hS5b, hRest6a⟩ := splitPlaced hRest5b
  obtain ⟨hS6a, hRest6b⟩ := splitPlaced hRest6a
  obtain ⟨hS6b, hRest7a⟩ := splitPlaced hRest6b
  have hS6bLen : s6b.length = code.size := code.length pc6b entryPc
  rw [hS6bLen] at hRest7a
  change Cslib.Program.Contains program entryPc (s7a ++ s7b) at hRest7a
  obtain ⟨hS7a, hS7b⟩ := splitPlaced hRest7a
  have hHaltEntry : program[entryPc + (cartierCode.rename (bankEntry rAdm rCartier)).size]? =
      some (.native (.halt (bankEntry rAdm rCartier cartierOut))) := by
    have h := hS7b.head
    simpa only [s7a, List.length_map, Code.length_assemble] using h
  have hHaltReject : program[rejectPc]? = some (.native (.halt (rZero rAdm rCartier))) :=
    hS7b.cons_tail.head
  -- Stage 3: prepAdm + admCode
  obtain ⟨y2a, hPrepAdm, hm2a, hTop2a, hZ2a, hIn2a⟩ :=
    exec_prepAdm admIn hAdmInInj tcfg acfg y2 hTop hTailStored hAdmStored hFit13 hFitTop hFitAdmCfg
  obtain ⟨y3Low, hAdmLow, hOk3Low, hLam3Low, hTail3Low⟩ :=
    hAdmExec (y2a.comap (bankAdm rAdm rCartier)) hm2a hIn2a
  let y3 := y3Low.extend (bankAdm rAdm rCartier) y2a
  have hAdmStage : ExecWithin w admStage y2 y3 (44 + admT) :=
    hPrepAdm.seq (hAdmLow.rename (bankAdm rAdm rCartier).injective)
  obtain ⟨t3, ht3Le, hExec3⟩ := hAdmStage
  have hTop3 : y3.regs (rTopHdr rAdm rCartier) = topPtr := by
    rw [Data.extend_regs_of_forall_ne y3Low y2a (rTopHdr rAdm rCartier) (fun q h => by
      have := congrArg Fin.val h; rw [bankAdm_val, rTopHdr_val] at this; omega), hTop2a]
  have hZ3 : y3.regs (rZero rAdm rCartier) = 0 := by
    rw [Data.extend_regs_of_forall_ne y3Low y2a (rZero rAdm rCartier) (fun q h => by
      have := congrArg Fin.val h; rw [bankAdm_val, rZero_val] at this; omega), hZ2a]
  have hOk3 : y3.regs (bankAdm rAdm rCartier admOk) = (decide admit).toNat :=
    (Data.extend_regs_of_eq (bankAdm rAdm rCartier).injective y3Low y2a _ _ rfl).trans hOk3Low
  have hAdmEm := emitStage hExec3 hS3a
  -- Split on admit
  by_cases hAd : admit
  · rw [ite_eq_left hAd]
    -- Guard branch falls through from pc3b to pc4
    have hOk1 : y3.regs (bankAdm rAdm rCartier admOk) = 1 := by simp [hOk3, hAd]
    have hNoJump : ¬ (Cond.eq (bankAdm rAdm rCartier admOk) (rZero rAdm rCartier)).Holds y3 := by
      change ¬ y3.regs (bankAdm rAdm rCartier admOk) = y3.regs (rZero rAdm rCartier)
      omega
    have hBrEm : Emission w program ⟨pc3b, y3⟩ ⟨pc4, y3⟩ 1 [] := by
      have h := Emission.branch (w := w) y3
        (.eq (bankAdm rAdm rCartier admOk) (rZero rAdm rCartier)) hBranchInstr
      simpa only [ite_eq_right hNoJump, pc4] using h
    -- Stage 4: prepGather + LocalDirectoryGather
    have hLam3 : y3.regs (bankAdm rAdm rCartier admLam) = lamIdx :=
      (Data.extend_regs_of_eq (bankAdm rAdm rCartier).injective y3Low y2a _ _ rfl).trans
        (hLam3Low hAd)
    obtain ⟨y3a, hPrepG, hm3a, hTop3a, hG0, hG1⟩ :=
      exec_prepGather admLam tcfg y3 hTop3 hLam3 (hTail3Low hAd) (hFit13.of_le (by decide)) hFitTop
    have hY3aAdm : y3a.comap (bankAdm rAdm rCartier) = y3Low := by
      have hPres : ∀ j : Fin rAdm, y3a.regs (bankAdm rAdm rCartier j) =
          y3.regs (bankAdm rAdm rCartier j) := by
        intro j
        have ⟨tG, _, hEG⟩ := hPrepG
        exact hEG.regs_eq (prepGather_preserves admLam
          (by simp only [Ne, Fin.ext_iff, rTmp_val, bankAdm_val]; omega)
          (gather_ne_adm _ j).symm (gather_ne_adm _ j).symm)
      apply Data.ext
      · funext j
        change y3a.regs (bankAdm rAdm rCartier j) = y3Low.regs j
        rw [hPres j]
        exact Data.extend_regs_of_eq (bankAdm rAdm rCartier).injective y3Low y2a _ _ rfl
      · exact hm3a
    obtain ⟨y4Low, hGathLow, hSegLen, hStoredSegs, hIssTicks, hSegCap, hTail4, hReady,
      hFitSum, hCAKeep4, hEntrySpec⟩ :=
      hGatherExec y3a hAd ⟨y2a.comap (bankAdm rAdm rCartier), hm2a, hIn2a, hY3aAdm.symm ▸ hAdmLow⟩
        hG0 hG1
    let y4 := y4Low.extend (bankGather rAdm rCartier) y3a
    have hGatherStage : ExecWithin w gatherStage y3 y4 (4 + gatherT) :=
      hPrepG.seq (hGathLow.rename (bankGather rAdm rCartier).injective)
    obtain ⟨t4, ht4Le, hExec4⟩ := hGatherStage
    have hTop4 : y4.regs (rTopHdr rAdm rCartier) = topPtr := by
      rw [Data.extend_regs_of_forall_ne y4Low y3a (rTopHdr rAdm rCartier) (fun q h => by
        have := congrArg Fin.val h; rw [bankGather_val, rTopHdr_val] at this; omega), hTop3a]
    have hGathEm := emitStage hExec4 hS4
    -- Stage 5: prepIssue + SegmentIssuer
    obtain ⟨y4a, hPrepI, hm4a, hTop4a, hInv4a⟩ :=
      exec_prepIssue tcfg y4 hTop4 hTail4 hRecsEnd (hFit13.of_le (by decide)) hFitTop
    obtain ⟨t5a, ht5aLe, hExec5a⟩ := hPrepI
    have hPrepIEm := emitStage hExec5a hS5a
    obtain ⟨y5, hIssEm0, hm5, hPres5⟩ :=
      SegmentIssuer.emit_jobs_at (w := w) (pc := pc5b) (bank := bankIssue rAdm rCartier) hS5b segs
        hJPos y4a (by rw [hJEq] at hInv4a; rw [hSegLen]; exact hInv4a)
        (by rw [hSegLen]; exact hFitRecsEnd) (hFit13.of_le (by decide)) hStoredSegs
    have hS5bLen : s5b.length = 99 := by simp only [s5b, List.length_map, SegmentIssuer.length_code]
    have hIssEm : Emission w program ⟨pc5b, y4a⟩ ⟨pc6a, y5⟩
        ((segs.map fun sg => sg.ticks + 1).sum + 2) (Jobs.encode (segs.map Segments.bits)) := by
      simpa only [pc6a, hS5bLen] using hIssEm0
    have hTop5 : y5.regs (rTopHdr rAdm rCartier) = topPtr :=
      (hPres5 (rTopHdr rAdm rCartier) fun q h => by
        have := congrArg Fin.val h; rw [bankIssue_val, rTopHdr_val] at this; omega).trans hTop4a
    have hm5Eq : y5.mem = y4.mem := hm5
    -- Stage 6a: prepTC
    obtain ⟨y6, hPrepTC, hm6, hTallyReg6, hEntryReg6⟩ :=
      exec_prepTC cartierCfgReg tcfg y5 hTop5 (hm5Eq.symm ▸ hTail4)
        (hFit13.of_le (by decide)) hFitTop
    obtain ⟨t6a, ht6aLe, hExec6a⟩ := hPrepTC
    have hPrepTCEm : Emission w program ⟨pc6a, y5⟩ ⟨pc6b, y6⟩ t6a [] := emitStage hExec6a hS6a
    have hm6Eq : y6.mem = y4.mem := hm6.trans hm5Eq
    -- Combine all emissions from pc3a to pc6b
    let issued := t3 + 1 + t4 + t5a + ((segs.map fun sg => sg.ticks + 1).sum + 2) + t6a
    have hAllIssue : Emission w program ⟨pc3a, y2⟩ ⟨pc6b, y6⟩ issued
        (Jobs.encode (segs.map Segments.bits)) := by
      have h1 := (((hAdmEm.seq hBrEm).seq hGathEm).seq hPrepIEm).seq hIssEm
      have h2 := h1.seq hPrepTCEm
      simpa only [issued, List.nil_append, List.append_nil, Nat.add_assoc] using h2
    have hY2aAdmBound : (y2a.comap (bankAdm rAdm rCartier)).Bounded w := by
      refine ⟨fun q => ?_, fun t => by rw [Data.comap_mem, hm2a]; exact hMemFit2 t⟩
      change Fits w (y2a.regs (bankAdm rAdm rCartier q))
      by_cases hq : ∃ i : Fin 13, admIn i = q
      · obtain ⟨i, rfl⟩ := hq
        rw [hIn2a i, ← hAdmStored i]
        exact hMemFit2 _
      · have ⟨_, _, hEPA⟩ := hPrepAdm
        have hPres : (prepAdm (rCartier := rCartier) admIn).Preserves
            (bankAdm rAdm rCartier q) :=
          prepAdm_preserves admIn (by rw [Fin.lt_def, rPtr_val, bankAdm_val]; omega)
            (fun i h => hq ⟨i, ((bankAdm rAdm rCartier).injective h).symm⟩)
        rw [hEPA.regs_eq hPres]
        exact hAdmFit2 q
    have hY3LowBound : y3Low.Bounded w := hAdmLow.bounded hY2aAdmBound
    have hY3aGathBound : (y3a.comap (bankGather rAdm rCartier)).Bounded w := by
      refine ⟨fun q => ?_, fun t => by rw [Data.comap_mem, hm3a]; exact hY3LowBound.2 t⟩
      change Fits w (y3a.regs (bankGather rAdm rCartier q))
      by_cases h0 : q = LocalDirectoryGather.hdrBase
      · subst h0
        rw [hG0, ← (hTail3Low hAd).2.2.2.2.2.2.1]
        exact hY3LowBound.2 _
      · by_cases h1 : q = LocalDirectoryGather.basePtr
        · subst h1
          rw [hG1, ← hLam3Low hAd]
          exact hY3LowBound.1 admLam
        · have ⟨_, _, hEG⟩ := hPrepG
          have hPG : (prepGather (rCartier := rCartier) admLam).Preserves
              (bankGather rAdm rCartier q) :=
            prepGather_preserves admLam
              (fun h => by
                have := congrArg Fin.val h; rw [bankGather_val, rTmp_val] at this; omega)
              (fun h => h0 ((bankGather rAdm rCartier).injective h))
              (fun h => h1 ((bankGather rAdm rCartier).injective h))
          rw [hEG.regs_eq hPG]
          have hY3Eq : y3.regs (bankGather rAdm rCartier q) =
              y2a.regs (bankGather rAdm rCartier q) :=
            Data.extend_regs_of_forall_ne y3Low y2a _ fun j => (gather_ne_adm q j).symm
          rw [hY3Eq]
          have ⟨_, _, hEPA⟩ := hPrepAdm
          have hPA : (prepAdm (rCartier := rCartier) admIn).Preserves
              (bankGather rAdm rCartier q) :=
            prepAdm_preserves admIn (by rw [Fin.lt_def, rPtr_val, bankGather_val]; omega)
              (fun i => gather_ne_adm q (admIn i))
          rw [hEPA.regs_eq hPA]
          exact hGathFit2 q
    have hY4LowBound : y4Low.Bounded w := hGathLow.bounded hY3aGathBound
    -- Stage 6b + Stage 7 via the fixed tally specification
    obtain ⟨hEntryLaw, hEntryDepth, hEntryMass⟩ :=
      hEntrySpec (y6.comap (bankEntry rAdm rCartier)) hm6Eq hEntryReg6
        (fun t => by rw [Data.comap_mem, hm6Eq]; exact hY4LowBound.2 t)
    have hSumEq (i : Fin Kcard) :
        ∑ j : Fin J, y6.mem (tcfg.cABase + i.val * J + j.val) =
          totals (guessedClaims cA) i := by
      rw [hm6Eq]
      unfold totals
      refine Finset.sum_congr rfl fun j _ => ?_
      change y4Low.mem _ = _
      rw [hCAKeep4 i j, hCARead i j]
    -- Count the already-issued jobs once. Both implementations of stage 6b
    -- leave the input to stage 7 unchanged, so the same entry law applies.
    unfold branchClock at hFuel
    obtain ⟨rest, rfl⟩ := Nat.exists_eq_add_of_le (show issued ≤ fuel by unfold issued; omega)
    rw [hAllIssue.nativeJobs_eq, OracleComp.interpret_map, List.map_eq_map, List.map_map]
    refine spec.weight (budget := entryT + 1) program y6 (totals (guessedClaims cA)) _ _
      hS6b hTallyReg6 (by rw [hm6Eq]; exact hReady) hJPos hFitSum hSumEq
      (by unfold issued at *; omega) (pathWeight_halt_zero _ _ _) ?_
    refine jobMass_entry_with_issued (bankEntry rAdm rCartier) (segs.map Segments.bits)
      (privateWeight n d) ?_ hS7a hHaltEntry hEntryLaw hEntryDepth hEntryMass
    intro job hjob
    obtain ⟨sg, hsg, rfl⟩ := List.mem_map.mp hjob
    exact hSegCap sg hsg
  · rw [ite_eq_right hAd]
    -- Guard branch jumps to rejectPc and halts with 0
    have hOk0 : y3.regs (bankAdm rAdm rCartier admOk) = 0 := by simp [hOk3, hAd]
    have hJumpCond : (Cond.eq (bankAdm rAdm rCartier admOk) (rZero rAdm rCartier)).Holds y3 := by
      change y3.regs (bankAdm rAdm rCartier admOk) = y3.regs (rZero rAdm rCartier)
      omega
    have hBrEm : Emission w program ⟨pc3b, y3⟩ ⟨rejectPc, y3⟩ 1 [] := by
      have h := Emission.branch (w := w) y3
        (.eq (bankAdm rAdm rCartier admOk) (rZero rAdm rCartier)) hBranchInstr
      simpa only [ite_eq_left hJumpCond] using h
    have hPrefixEm : Emission w program ⟨pc3a, y2⟩ ⟨rejectPc, y3⟩ (t3 + 1) [] := by
      simpa only [List.nil_append] using hAdmEm.seq hBrEm
    have hFuelSplit : fuel = (t3 + 1) + ((fuel - (t3 + 1) - 1) + 1) := by
      unfold branchClock at hFuel; omega
    rw [hFuelSplit, hPrefixEm.nativeJobs_eq_of_nil]
    exact jobMass.halt (pathWeight n.sqrt (privateWeight n d)) y3 _ hHaltReject hZ3
      (pathWeight_halt_zero _ _ _)

/-- All 7 stages of `tailCodeWith` starting at `pc0`, summing over all `(cA, cB)`. -/
theorem localGuard_tail_sum
    {w rAdm rCartier topPtr n Kcard J digits guardBits
      admT gatherT issueBound entryT R card fuel : ℕ}
    (admCode : Code .exact rAdm) (admIn : Fin 13 → Fin rAdm) (admOk admLam : Fin rAdm)
    (hAdmInInj : Function.Injective admIn)
    (cartierCode : Code .exact rCartier) (cartierCfgReg cartierOut : Fin rCartier)
    (program : List (Jobs.Instruction .exact (totalRegs rAdm rCartier)))
    (d : Desc) (tcfg : TailCfg) (acfg : AdmCfg)
    {code : TallyCode rAdm rCartier} (spec : TallySpec code w Kcard J tcfg)
    (admit : (Fin guardBits → BitString 1) → Prop) [DecidablePred admit]
    (lamIdx : (Fin guardBits → BitString 1) → ℕ)
    (segs : (Fin (Kcard * J) → BitString digits) → (Fin guardBits → BitString 1) → List Segments)
    (P : Data rCartier → Prop) (law : PMF Bool)
    (y0 : Data (totalRegs rAdm rCartier))
    (hPlaced : Cslib.Program.Contains program
      (entryAt (qRegs rAdm rCartier + 9) (prologue (qRegs rAdm rCartier)).length)
      (tailCodeWith code admCode admIn admOk admLam cartierCode cartierCfgReg cartierOut))
    (hTop : y0.regs (rTopHdr rAdm rCartier) = topPtr)
    (hTailStored : tcfg.Stored y0.mem topPtr)
    (hAdmStored : acfg.Stored y0.mem tcfg.admCfgPtr)
    (hKJ : tcfg.kTimesJ = Kcard * J) (hDig : tcfg.digits = digits) (hDigW : digits ≤ w)
    (hGB : tcfg.guardBits = guardBits) (h1W : 1 ≤ w)
    (hRecsEnd : tcfg.recsEnd = tcfg.recsBase + 12 * tcfg.J)
    (hJEq : tcfg.J = J) (hJPos : 0 < J)
    (hTopBelowA : topPtr + 12 ≤ tcfg.cABase)
    (hAdmBelowA : tcfg.admCfgPtr + 13 ≤ tcfg.cABase)
    (hABelowB : tcfg.cABase + Kcard * J ≤ tcfg.cBBase)
    (hFit13 : Fits w 13) (hFitTop : Fits w (topPtr + 11))
    (hFitAdmCfg : Fits w (tcfg.admCfgPtr + 13))
    (hFitCAEnd : Fits w (tcfg.cABase + Kcard * J))
    (hFitCBEnd : Fits w (tcfg.cBBase + guardBits))
    (hFitRecsEnd : Fits w (tcfg.recsBase + 12 * J))
    (hAdmFit0 : ∀ q, Fits w (y0.regs (bankAdm rAdm rCartier q)))
    (hGathFit0 : ∀ q, Fits w (y0.regs (bankGather rAdm rCartier q)))
    (hMemFit0 : ∀ t, Fits w (y0.mem t))
    (hBranch : ∀ (cA : Fin (Kcard * J) → BitString digits) (cB : Fin guardBits → BitString 1),
      let memAB := PackedWords.install (PackedWords.install y0.mem tcfg.cABase cA) tcfg.cBBase cB
      (∀ z : Data rAdm, z.mem = memAB →
        (∀ i : Fin 13, z.regs (admIn i) = acfg.valAt i) →
        ∃ y3, ExecWithin w admCode z y3 admT ∧
          y3.regs admOk = (decide (admit cB)).toNat ∧
          (admit cB → y3.regs admLam = lamIdx cB) ∧
          (admit cB → tcfg.Stored y3.mem topPtr)) ∧
      (∀ (y3 : Data (totalRegs rAdm rCartier)), admit cB →
        (∃ z : Data rAdm, z.mem = memAB ∧ (∀ i : Fin 13, z.regs (admIn i) = acfg.valAt i) ∧
          ExecWithin w admCode z (y3.comap (bankAdm rAdm rCartier)) admT) →
        y3.regs (bankGather rAdm rCartier LocalDirectoryGather.hdrBase) = tcfg.gatherHdr →
        y3.regs (bankGather rAdm rCartier LocalDirectoryGather.basePtr) = lamIdx cB →
        ∃ y4, ExecWithin w LocalDirectoryGather.code
            (y3.comap (bankGather rAdm rCartier)) y4 gatherT ∧
          (segs cA cB).length = J ∧
          (∀ i : Fin (segs cA cB).length,
            Stored w y4.mem J (tcfg.recsBase + 12 * i.val) (segs cA cB)[i.val]) ∧
          ((segs cA cB).map fun sg => sg.ticks + 1).sum + 2 ≤ issueBound ∧
          (∀ sg ∈ segs cA cB, sg.bits.length ≤ n.sqrt) ∧
          tcfg.Stored y4.mem topPtr ∧
          spec.Ready y4.mem ∧
          (∀ i : Fin Kcard, Fits w (totals (guessedClaims cA) i)) ∧
          (∀ (i : Fin Kcard) (j : Fin J),
            y4.mem (tcfg.cABase + i.val * J + j.val) =
              memAB (tcfg.cABase + i.val * J + j.val)) ∧
          (∀ u : Data rCartier, u.mem = y4.mem → u.regs cartierCfgReg = tcfg.cartierCfgPtr →
            (∀ t, Fits w (u.mem t)) →
            ExecRandLaw w cartierCode u P entryT R (fun v => decide (v.regs cartierOut = 1)) law ∧
            AtDepth R (codeComp w cartierCode u) ∧
            law true = (card : ENNReal) / 2 ^ R)))
    (hFuel : tailClock digits Kcard J guardBits admT gatherT issueBound
      (entryT + spec.extra) ≤ fuel) :
    let pc0 := entryAt (qRegs rAdm rCartier + 9) (prologue (qRegs rAdm rCartier)).length
    ((OracleComp.interpret (spec := unifSpec) answers
      (nativeJobs w program fuel (.running ⟨pc0, y0⟩))).map
        (fun o => o.elim 0 (fun z => (z.accepted n.sqrt).elim 0 (privateWeight n d)))).sum =
      ∑ cA : Fin (Kcard * J) → BitString digits,
        ∑ cB : Fin guardBits → BitString 1,
          if admit cB then
            (spec.eval (totals (guessedClaims cA)) : ℤ) *
              ((card : ℤ) * privateWeight n d ((segs cA cB).map Segments.bits))
          else 0 := by
  intro pc0
  unfold tailCodeWith at hPlaced
  extract_lets s1a pc1 s1b pc2a s2a pc2b s2b pc3a at hPlaced
  obtain ⟨hS1a, hR1b⟩ := splitPlaced hPlaced
  obtain ⟨hS1b, hR2a⟩ := splitPlaced hR1b
  obtain ⟨hS2a, hR2b⟩ := splitPlaced hR2a
  obtain ⟨hS2b, hR3a⟩ := splitPlaced hR2b
  -- Stage 1a: prepA
  obtain ⟨y0a, ⟨t1a, ht1a, hExec1a⟩, hm0a, hTop0a, hInitA⟩ :=
    exec_prepA tcfg y0 hTop hTailStored (hFit13.of_le (by decide)) hFitTop
  have hEm1a := emitStage hExec1a hS1a
  have hFuel1 : fuel = t1a + (fuel - t1a) := by unfold tailClock at hFuel; omega
  rw [hFuel1, hEm1a.nativeJobs_eq_of_nil]
  -- Stage 1b: PackedWords for cA
  obtain ⟨drawA, stateA, hExecA, hDepthA, hLawA, hSpecA⟩ :=
    PackedWords.exec_rename w digits tcfg.cABase (Kcard * J) (bankGuess rAdm rCartier) y0a
      hDigW hFitCAEnd
      (by rw [hInitA, hDig, hKJ, hm0a])
  have hCardA : Fintype.card (Fin (Kcard * J) → BitString digits) = 2 ^ (digits * (Kcard * J)) := by
    simp [BitString, pow_mul]
  refine nativeJobs_sum_uniform_prefix (fun cA => (stateA cA, PackedWords.ticks digits (Kcard * J)))
    hExecA hS1b (fun _ _ => by unfold tailClock at hFuel; omega) hDepthA hLawA hCardA
    (fun z => (z.accepted n.sqrt).elim 0 (privateWeight n d)) _ ?_
  intro cA _
  have hPC2aEq : pc1 + (PackedWords.code.rename (bankGuess rAdm rCartier)).size = pc2a := by
    simp only [pc2a, s1b, List.length_map, Code.length_assemble]
  rw [hPC2aEq]
  have outsideTop (i : Fin 8) : bankGuess rAdm rCartier i ≠ rTopHdr rAdm rCartier := by
    simp only [Ne, Fin.ext_iff, bankGuess_val, rTopHdr_val]
    omega
  have hTopA : (stateA cA).regs (rTopHdr rAdm rCartier) = topPtr :=
    ((hSpecA cA).2 _ outsideTop).trans hTop0a
  have hMemA : (stateA cA).mem = PackedWords.install y0.mem tcfg.cABase cA := by
    rw [(hSpecA cA).1, hm0a]
  have hTailA : tcfg.Stored (stateA cA).mem topPtr :=
    hTailStored.of_agree fun q h1 h2 => by
      rw [hMemA]; exact PackedWords.install_outside _ _ _ (Or.inl (by omega))
  -- Stage 2a: prepB
  obtain ⟨y1a, ⟨t2a, ht2a, hExec2a⟩, hm1a, hTop1a, hInitB⟩ :=
    exec_prepB tcfg (stateA cA) hTopA hTailA (hFit13.of_le (by decide)) hFitTop
  have hEm2a := emitStage hExec2a hS2a
  have hFuel2 : fuel - t1a - PackedWords.ticks digits (Kcard * J) =
      t2a + (fuel - t1a - PackedWords.ticks digits (Kcard * J) - t2a) := by
    unfold tailClock at hFuel; omega
  rw [hFuel2, hEm2a.nativeJobs_eq_of_nil]
  -- Stage 2b: PackedWords for cB
  obtain ⟨drawB, stateB, hExecB, hDepthB, hLawB, hSpecB⟩ :=
    PackedWords.exec_rename w 1 tcfg.cBBase guardBits (bankGuess rAdm rCartier) y1a
      h1W hFitCBEnd
      (by rw [hInitB, hGB, hm1a])
  have hCardB : Fintype.card (Fin guardBits → BitString 1) = 2 ^ (1 * guardBits) := by
    simp [BitString]
  refine nativeJobs_sum_uniform_prefix (fun cB => (stateB cB, PackedWords.ticks 1 guardBits))
    hExecB hS2b (fun _ _ => by unfold tailClock at hFuel; omega) hDepthB hLawB hCardB
    (fun z => (z.accepted n.sqrt).elim 0 (privateWeight n d)) _ ?_
  intro cB _
  have hPC3aEq : pc2b + (PackedWords.code.rename (bankGuess rAdm rCartier)).size = pc3a := by
    simp only [pc3a, s2b, List.length_map, Code.length_assemble]
  rw [hPC3aEq]
  have hTopB : (stateB cB).regs (rTopHdr rAdm rCartier) = topPtr :=
    ((hSpecB cB).2 _ outsideTop).trans hTop1a
  have hMemB : (stateB cB).mem =
      PackedWords.install (PackedWords.install y0.mem tcfg.cABase cA) tcfg.cBBase cB := by
    rw [(hSpecB cB).1, hm1a, hMemA]
  have low (q : ℕ) (hq : q < tcfg.cABase) : (stateB cB).mem q = y0.mem q := by
    rw [hMemB, PackedWords.install_outside _ _ _ (Or.inl (by omega)),
      PackedWords.install_outside _ _ _ (Or.inl hq)]
  have hTailB : tcfg.Stored (stateB cB).mem topPtr :=
    hTailStored.of_agree fun q _ h => low q (h.trans_le hTopBelowA)
  have hAdmB : acfg.Stored (stateB cB).mem tcfg.admCfgPtr :=
    hAdmStored.of_agree fun q _ h => low q (h.trans_le hAdmBelowA)
  have hCAReadB (i : Fin Kcard) (j : Fin J) :
      (stateB cB).mem (tcfg.cABase + i.val * J + j.val) = (guessedClaims cA j i).val := by
    have hidx : i.val * J + j.val < Kcard * J := by
      have := Nat.mul_le_mul_right J (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at this; omega
    rw [hMemB, PackedWords.install_outside _ _ _ (Or.inl (by omega)),
      Nat.add_assoc tcfg.cABase (i.val * J) j.val,
      PackedWords.install_read (i := ⟨i.val * J + j.val, hidx⟩)]
    rfl
  -- Neither draw touches the admission or gather banks.
  have preserved (q : Fin (totalRegs rAdm rCartier))
      (high : ∀ i, bankGuess rAdm rCartier i < q) : (stateB cB).regs q = y0.regs q := by
    have tmp : rTmp rAdm rCartier ≠ q :=
      (lt_trans (by rw [Fin.lt_def, rTmp_val, bankGuess_val]; omega) (high 0)).ne
    have outside (i : Fin 8) := (high i).ne
    have preps : (prepA rAdm rCartier).Preserves q ∧ (prepB rAdm rCartier).Preserves q := by
      simp [prepA, prepB, loadOff, Code.Preserves, Op.dest, Op.exactBin, tmp, outside]
    rw [(hSpecB cB).2 q outside, hExec2a.regs_eq preps.2,
      (hSpecA cA).2 q outside, hExec1a.regs_eq preps.1]
  have hAdmFitB : ∀ q, Fits w ((stateB cB).regs (bankAdm rAdm rCartier q)) := fun q => by
    rw [preserved _ (fun i => by rw [Fin.lt_def, bankGuess_val, bankAdm_val]; omega)]
    exact hAdmFit0 q
  have hGathFitB : ∀ q, Fits w ((stateB cB).regs (bankGather rAdm rCartier q)) := fun q => by
    rw [preserved _ (fun i => by rw [Fin.lt_def, bankGuess_val, bankGather_val]; omega)]
    exact hGathFit0 q
  have hMemFitB : ∀ t, Fits w ((stateB cB).mem t) := by
    rw [hMemB]
    exact PackedWords.install_fits h1W _ _ cB (PackedWords.install_fits hDigW _ _ cA hMemFit0)
  obtain ⟨hAdmBr, hGathBr⟩ := hBranch cA cB
  exact localGuard_branch_weight admCode admIn admOk admLam hAdmInInj
    cartierCode cartierCfgReg cartierOut program d tcfg acfg spec cA
    (admit cB) (lamIdx cB) (segs cA cB) P law (stateB cB) hR3a hTopB hTailB hAdmB
    hRecsEnd hJEq hJPos hFit13 hFitTop hFitAdmCfg hFitRecsEnd
    hAdmFitB hGathFitB hMemFitB hCAReadB (hMemB ▸ hAdmBr) (hMemB ▸ hGathBr)
    (by unfold tailClock at hFuel; omega)

/-- **End-to-end fixed-before-`n` local guard job column theorem (`D5b`).**
Wraps `tailCodeWith` in `NativeJobColumnSingleton.program` and evaluates the complete public
certificate sum as `(if target = seed then privateWeight [] else 0)` plus the sum over all valid
`(source, m)` pairs of `card source m` times the flat `(cA, cB)` local guard sum. -/
theorem completed_local_guard_job_column {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w rD dw h b H L rAdm rCartier topPtr n Kcard J digits guardBits
      admT gatherT issueBound entryT R reserved clock : ℕ}
    (D : Stored rD dw) (param : ι ≃ Fin h) (target seed : Index ι (Fin b) H)
    (src base dest targetBase seedBase : ℕ) (mem : ℕ → ℕ)
    (admCode : Code .exact rAdm) (admIn : Fin 13 → Fin rAdm) (admOk admLam : Fin rAdm)
    (hAdmInInj : Function.Injective admIn)
    (cartierCode : Code .exact rCartier) (cartierCfgReg cartierOut : Fin rCartier)
    (d : Desc) (tcfg : TailCfg) (acfg : AdmCfg)
    {code : TallyCode rAdm rCartier} (spec : TallySpec code w Kcard J tcfg)
    (admit : (Fin guardBits → BitString 1) → Prop) [DecidablePred admit]
    (lamIdx : (Fin guardBits → BitString 1) → ℕ)
    (segs : Index ι (Fin b) H → (ι → Fin (L + 1)) →
      (Fin (Kcard * J) → BitString digits) → (Fin guardBits → BitString 1) → List Segments)
    (card : Index ι (Fin b) H → (ι → Fin (L + 1)) → ℕ)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (valid : (NativeColumnGuessCopy.layout D h src base dest).Valid w reserved)
    (hTopFit0 : Fits w topPtr) (hMemFit : ∀ j, Fits w (mem j))
    (hOld : src + D.serialize.length + (h + 2) ≤ base)
    (hDesc : ∀ j < (description D param target).length,
      mem (src + j) = (description D param target)[j]?.getD 0)
    (hTargetFit : Fits w (targetBase + (h + 2))) (hSeedFit : Fits w (seedBase + (h + 2)))
    (hTarget : ∀ j : Fin (h + 2), mem (targetBase + j.val) =
      indexWords param (Equiv.refl _) target j)
    (hSeed : ∀ j : Fin (h + 2), mem (seedBase + j.val) =
      indexWords param (Equiv.refl _) seed j)
    (hClock : max (10 * (h + 2) + 3)
      (PackedWords.ticks w (NativeColumnGuess.words h) +
        NativeColumnGuessCopy.ticks h (NativeColumnGuessCopy.layout D h src base dest) +
        tailClock digits Kcard J guardBits admT gatherT issueBound
          (entryT + spec.extra) + 2) + 2 ≤ clock)
    (hKJ : tcfg.kTimesJ = Kcard * J) (hDig : tcfg.digits = digits) (hDigW : digits ≤ w)
    (hGB : tcfg.guardBits = guardBits) (h1W : 1 ≤ w)
    (hRecsEnd : tcfg.recsEnd = tcfg.recsBase + 12 * tcfg.J)
    (hJEq : tcfg.J = J) (hJPos : 0 < J)
    (hTopBelowA : topPtr + 12 ≤ tcfg.cABase)
    (hAdmBelowA : tcfg.admCfgPtr + 13 ≤ tcfg.cABase)
    (hABelowB : tcfg.cABase + Kcard * J ≤ tcfg.cBBase)
    (hFit13 : Fits w 13) (hFitTop : Fits w (topPtr + 11))
    (hFitAdmCfg : Fits w (tcfg.admCfgPtr + 13))
    (hFitCAEnd : Fits w (tcfg.cABase + Kcard * J))
    (hFitCBEnd : Fits w (tcfg.cBBase + guardBits))
    (hFitRecsEnd : Fits w (tcfg.recsBase + 12 * J))
    (hSuffix : ∀ (raw : NativeColumnGuess.Raw w h) (good : NativeColumnGuess.RawValid b H L raw)
      (y : Data (totalRegs rAdm rCartier)),
      let chosen := NativeColumnGuess.choicesEquiv param hH hb hL ⟨raw, good⟩
      let m := fun j => chosen.2.val (param j)
      Prepared D param target chosen.1 m (NativeColumnGuessCopy.layout D h src base dest)
        (PackedWords.install mem base raw) y.mem →
      tcfg.Stored y.mem topPtr ∧ acfg.Stored y.mem tcfg.admCfgPtr ∧
      ∃ (P : Data rCartier → Prop) (law : PMF Bool),
        ∀ (cA : Fin (Kcard * J) → BitString digits) (cB : Fin guardBits → BitString 1),
          let memAB := PackedWords.install (PackedWords.install y.mem tcfg.cABase cA) tcfg.cBBase cB
          (∀ z : Data rAdm, z.mem = memAB →
            (∀ i : Fin 13, z.regs (admIn i) = acfg.valAt i) →
            ∃ y3, ExecWithin w admCode z y3 admT ∧
              y3.regs admOk = (decide (admit cB)).toNat ∧
              (admit cB → y3.regs admLam = lamIdx cB) ∧
              (admit cB → tcfg.Stored y3.mem topPtr)) ∧
          (∀ (y3 : Data (totalRegs rAdm rCartier)), admit cB →
            (∃ z : Data rAdm, z.mem = memAB ∧ (∀ i : Fin 13, z.regs (admIn i) = acfg.valAt i) ∧
              ExecWithin w admCode z (y3.comap (bankAdm rAdm rCartier)) admT) →
            y3.regs (bankGather rAdm rCartier LocalDirectoryGather.hdrBase) = tcfg.gatherHdr →
            y3.regs (bankGather rAdm rCartier LocalDirectoryGather.basePtr) = lamIdx cB →
            ∃ y4, ExecWithin w LocalDirectoryGather.code
                (y3.comap (bankGather rAdm rCartier)) y4 gatherT ∧
              (segs chosen.1 m cA cB).length = J ∧
              (∀ i : Fin (segs chosen.1 m cA cB).length,
                Stored w y4.mem J (tcfg.recsBase + 12 * i.val) (segs chosen.1 m cA cB)[i.val]) ∧
              ((segs chosen.1 m cA cB).map fun sg => sg.ticks + 1).sum + 2 ≤ issueBound ∧
              (∀ sg ∈ segs chosen.1 m cA cB, sg.bits.length ≤ n.sqrt) ∧
              tcfg.Stored y4.mem topPtr ∧
              spec.Ready y4.mem ∧
              (∀ i : Fin Kcard, Fits w (totals (guessedClaims cA) i)) ∧
              (∀ (i : Fin Kcard) (j : Fin J),
                y4.mem (tcfg.cABase + i.val * J + j.val) =
                  memAB (tcfg.cABase + i.val * J + j.val)) ∧
              (∀ u : Data rCartier, u.mem = y4.mem → u.regs cartierCfgReg = tcfg.cartierCfgPtr →
                (∀ t, Fits w (u.mem t)) →
                ExecRandLaw w cartierCode u P entryT R
                  (fun v => decide (v.regs cartierOut = 1)) law ∧
                AtDepth R (codeComp w cartierCode u) ∧
                law true = (card chosen.1 m : ENNReal) / 2 ^ R))) :
    let P := NativeColumnGuessCopy.layout D h src base dest
    let x := initialCaller rAdm rCartier topPtr mem
    let high := caller h targetBase seedBase x
    let start := NativeJobColumnGuess.initial w h b H L base P high
    let tail := tailCodeWith code admCode admIn admOk admLam cartierCode cartierCfgReg cartierOut
    let observe := fun z : JobPath (totalRegs rAdm rCartier) =>
      (z.accepted n.sqrt).elim 0 (privateWeight n d)
    (∑ slots : Fin clock → Slot w,
      (verifyJobs w (NativeJobColumnSingleton.program tail) clock slots ⟨0, start.regs⟩
        start.mem).elim 0 observe) =
      (if target = seed then privateWeight n d [] else 0) +
        ∑ pair : Index ι (Fin b) H × {m : Fin h → Fin (L + 1) // InDegree m},
          let m := fun j => pair.2.val (param j)
          (card pair.1 m : ℤ) *
            (∑ cA : Fin (Kcard * J) → BitString digits,
              ∑ cB : Fin guardBits → BitString 1,
                if admit cB then
                  (spec.eval (totals (guessedClaims cA)) : ℤ) *
                    privateWeight n d ((segs pair.1 m cA cB).map Segments.bits)
                else 0) := by
  intro P x high start tail observe
  let innerSum (srcIdx : Index ι (Fin b) H) (m : ι → Fin (L + 1)) : ℤ :=
    ∑ cA : Fin (Kcard * J) → BitString digits,
      ∑ cB : Fin guardBits → BitString 1,
        if admit cB then
          (spec.eval (totals (guessedClaims cA)) : ℤ) *
            privateWeight n d ((segs srcIdx m cA cB).map Segments.bits)
        else 0
  exact completed_job_column_with_singleton (w := w) (q := qRegs rAdm rCartier)
    (reserved := reserved) (clock := clock)
    (U := tailClock digits Kcard J guardBits admT gatherT issueBound (entryT + spec.extra))
    (cap := n.sqrt)
    D param target seed src base dest targetBase seedBase x tail (privateWeight n d)
    (fun i m => (card i m : ℤ) * innerSum i m)
    hH hb hL valid (initialCaller_bounded hTopFit0 hMemFit) hOld hDesc hTargetFit hSeedFit
    hTarget hSeed hClock
    (by
      intro raw good y fuel chosen m hPrep hHigh hFuel
      obtain ⟨hTSt, hASt, Pl, lawl, hBr⟩ := hSuffix raw good y hPrep
      have hTopY : y.regs (rTopHdr rAdm rCartier) = topPtr := by
        have h := hHigh (Fin.castAdd 9 ⟨0, by dsimp only [qRegs]; omega⟩)
        simpa only [rTopHdr, callerReg, high, caller, x, initialCaller, Fin.append_left,
          ite_true] using h
      have hAdmFitY : ∀ q, Fits w (y.regs (bankAdm rAdm rCartier q)) := fun q => by
        have h := hHigh (Fin.castAdd 9 ⟨86 + q.val, by have := q.isLt; dsimp only [qRegs]; omega⟩)
        have h0 : y.regs (bankAdm rAdm rCartier q) = 0 := by
          change y.regs (Fin.natAdd 61 (Fin.castAdd 9 ⟨86 + q.val, _⟩)) = 0
          simpa only [high, caller, x, initialCaller, Fin.append_left,
            show 86 + q.val ≠ 0 by omega, ite_false] using h
        rw [h0]; exact hFit13.of_le (Nat.zero_le _)
      have hGathFitY : ∀ q, Fits w (y.regs (bankGather rAdm rCartier q)) := fun q => by
        have h := hHigh (Fin.castAdd 9 ⟨38 + q.val, by have := q.isLt; dsimp only [qRegs]; omega⟩)
        have h0 : y.regs (bankGather rAdm rCartier q) = 0 := by
          change y.regs (Fin.natAdd 61 (Fin.castAdd 9 ⟨38 + q.val, _⟩)) = 0
          simpa only [high, caller, x, initialCaller, Fin.append_left,
            show 38 + q.val ≠ 0 by omega, ite_false] using h
        rw [h0]; exact hFit13.of_le (Nat.zero_le _)
      have hMemFitY : ∀ t, Fits w (y.mem t) :=
        hPrep.image.fits (NativeColumnGuessCopy.loaded_bounded mem base raw hMemFit)
      have hRun := localGuard_tail_sum admCode admIn admOk admLam hAdmInInj
        cartierCode cartierCfgReg cartierOut (dispatchAfter (prologue (qRegs rAdm rCartier)) tail)
        d tcfg acfg spec admit lamIdx (segs chosen.1 m) Pl lawl y
        (dispatchAfter_contains_tail (prologue _) tail) hTopY hTSt hASt hKJ hDig hDigW hGB
        h1W hRecsEnd hJEq hJPos
        hTopBelowA hAdmBelowA hABelowB hFit13 hFitTop hFitAdmCfg
        hFitCAEnd hFitCBEnd hFitRecsEnd hAdmFitY hGathFitY hMemFitY hBr hFuel
      rw [hRun]
      dsimp only [innerSum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun cA _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun cB _ => ?_
      by_cases hAd : admit cB
      · rw [ite_eq_left hAd, ite_eq_left hAd]; ring
      · rw [ite_eq_right hAd, ite_eq_right hAd, mul_zero])

end LocalGuardTail

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
