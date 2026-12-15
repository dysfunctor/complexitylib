/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnSweep
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnInput
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalColumnSweep
import all CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOffsetSweep
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native traversal of every chronological successor column

A fixed outer counting loop updates the column arguments of the native offset
sweep. It reuses the same scratch at every column and conjoins the successor
predicates across the entire physical bucket.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.AllColumns

open Layers Clock RowAdjacency Circuits Circuits.Boolean

private abbrev columnBank : Fin 538 → Fin 544 := Fin.natAdd 6
private abbrev head : Fin 6 → Fin 544 := Fin.castAdd 538
private abbrev lane : Fin 544 := head 0
private abbrev wordWidth : Fin 544 := head 1
private abbrev arity : Fin 544 := head 2
private abbrev one : Fin 544 := head 3
private abbrev two : Fin 544 := head 4
private abbrev selected : Fin 544 := head 5
private abbrev saved (i : Fin 267) : Fin 538 := Fin.castAdd 267 (Fin.natAdd 4 i)
private abbrev dst (i : Fin 4) : Fin 544 := columnBank (saved (ColumnReplay.columnRegister i))

private def select : Code .exact 544 :=
  .branch (.lt lane two) (.op (.copy selected arity))
    (.op (.exactBin .sub selected lane two))

private def place : Code .exact 544 :=
  .seq (.op (.copy (dst 0) lane)) <|
    .seq (.op (.exactBin .add (dst 1) lane one)) <|
    .seq (.op (.exactBin .mul (dst 1) (dst 1) wordWidth)) <|
    .seq (.op (.copy (dst 2) selected)) (.op (.copy (dst 3) selected))

private def prepare : Code .exact 544 := .seq select place

private def seed (L : Layout) (low r k w : ℕ) (mem : ℕ → ℕ) (scratch : Data 267) : Data 544 :=
  BucketLaunch.pair (⟨![0, k, r, 1, 2, 0], mem⟩ : Data 6)
    (OffsetSweep.columnInitial L low k w (.status : Column r) mem scratch)

private def seedWith (dispatch : Fetch.Backend) (L : Layout) (low r k w : ℕ)
    (mem : ℕ → ℕ) (scratch : Data 267) : Data 544 :=
  BucketLaunch.pair (⟨![0, k, r, 1, 2, 0], mem⟩ : Data 6)
    (OffsetSweep.columnInitialWith dispatch L low k w (.status : Column r) mem scratch)

private theorem column_index {r : ℕ} (i : Fin (r + 2)) : (columnAt i).index = i.val := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i <;> rfl

private theorem register_index {r : ℕ} (i : Fin (r + 2)) :
    ColumnInput.FromRow.registerIndex (columnAt i) = if i.val < 2 then r else i.val - 2 := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) i
  · rfl
  · rfl
  · simp only [columnAt, Fin.cases_succ, ColumnInput.FromRow.registerIndex, Fin.val_succ]
    split <;> omega

private theorem prepare_exec {m r low k w : ℕ} (dispatch : Fetch.Backend) (L : Layout)
    (mem : ℕ → ℕ) (scratch : Data 267) (i : Fin (r + 2))
    (indices : Fits m (r + 2)) (room : Fits m ((r + 2) * k)) :
    ∃ y, ExecWithin m prepare ((seedWith dispatch L low r k w mem scratch).set lane i.val) y 8 ∧
      y.comap columnBank =
        OffsetSweep.columnInitialWith dispatch L low k w (columnAt i) mem scratch := by
  let x := seedWith dispatch L low r k w mem scratch
  let a := x.set lane i.val
  let j := ColumnInput.FromRow.registerIndex (columnAt i)
  let b := a.set selected j
  have ctl (t : Fin 6) : x.regs (head t) = ![0, k, r, 1, 2, 0] t := by
    simp only [x, seedWith, BucketLaunch.pair, Fin.addCases_left]
  have hArg : a.regs lane = i.val := Data.set_regs_self _ _ _
  have ar (t : Fin 6) (ht : t ≠ 0) : a.regs (head t) = ![0, k, r, 1, 2, 0] t := by
    rw [show a = x.set lane i.val from rfl, Data.set_regs,
      Function.update_of_ne ((Fin.castAdd_injective 6 538).ne ht), ctl]
  have hTwo : a.regs two = 2 := ar 4 (by decide)
  have hArity : a.regs arity = r := ar 2 (by decide)
  have hSelect : ExecWithin m select a b 3 := by
    have hej : j = if i.val < 2 then r else i.val - 2 := register_index i
    by_cases hi : i.val < 2
    · have hcond : (Cond.lt lane two).Holds a := by
        change a.regs lane < a.regs two
        rwa [hArg, hTwo]
      have hc : ExecWithin m (.op (B := .exact) (.copy selected arity)) a b 1 := by
        change ExecWithin m (.op (B := .exact) (.copy selected arity)) a (a.set selected j) 1
        rw [hej, ite_eq_left hi, ← hArity]
        exact ExecWithin.copy
      exact (ExecWithin.branch_pos hcond hc).mono (by decide)
    · have hcond : ¬ (Cond.lt lane two).Holds a := by
        change ¬ a.regs lane < a.regs two
        rwa [hArg, hTwo]
      have hSub : 2 ≤ i.val := by omega
      have hFit : Fits m (i.val - 2) := indices.of_le (by have := i.isLt; omega)
      have hc : ExecWithin m (.op (.exactBin .sub selected lane two)) a b 1 := by
        apply WP.execWithin
        wram_exec [hArg, hTwo, hSub, hFit]
        simp only [b, hej, ite_eq_right hi]
      exact ExecWithin.branch_neg hcond hc
  have hIndex : b.regs lane = i.val := by
    simp only [b, Data.set_regs, Function.update_of_ne (by decide : lane ≠ selected), hArg]
  have hWidth : b.regs wordWidth = k := by
    simp only [b, Data.set_regs, Function.update_of_ne (by decide : wordWidth ≠ selected)]
    exact ar 1 (by decide)
  have hOne : b.regs one = 1 := by
    simp only [b, Data.set_regs, Function.update_of_ne (by decide : one ≠ selected)]
    exact ar 3 (by decide)
  have hSelected : b.regs selected = j := Data.set_regs_self _ _ _
  have hi1 : Fits m (i.val + 1) := indices.of_le i.isLt
  have hEnd : Fits m ((i.val + 1) * k) :=
    room.of_le (Nat.mul_le_mul_right k i.isLt)
  let y := ((((b.set (dst 0) i.val).set (dst 1) ((i.val + 1) * k)).set (dst 2) j).set
      (dst 3) j)
  have hPlace : ExecWithin m place b y 5 := by
    apply WP.execWithin
    wram_exec [place, hIndex, hWidth, hOne, hSelected, hi1, hEnd]
    wram_simp [y, Data.set, Function.update_idem]
  have inj : columnBank.Injective := Fin.natAdd_injective _ _
  have hSep (t : Fin 538) (u : Fin 6) : columnBank t ≠ head u := by
    intro e
    have h := congrArg Fin.val e
    change 6 + t.val = u.val at h
    have := u.isLt
    omega
  have hView : b.comap columnBank =
      OffsetSweep.columnInitialWith dispatch L low k w (.status : Column r) mem scratch := by
    dsimp only [b, a]
    rw [Data.comap_set_of_forall_ne _ _ _ (fun t => hSep t 5),
      Data.comap_set_of_forall_ne _ _ _ (fun t => hSep t 0)]
    apply Data.ext
    · funext t
      simp only [x, seedWith, BucketLaunch.pair, Data.comap_regs, Fin.addCases_right]
    · rw [OffsetSweep.columnInitialWith, OffsetSweep.initial]
      exact (ColumnReplay.stepInitial_mem_with dispatch L 0 k w (.status : Column r) mem).symm
  refine ⟨y, hSelect.seq hPlace, ?_⟩
  have hVal : i.val = (columnAt i).index := (column_index i).symm
  change ((((b.set (columnBank (saved (ColumnReplay.columnRegister 0))) i.val).set
    (columnBank (saved (ColumnReplay.columnRegister 1))) ((i.val + 1) * k)).set
    (columnBank (saved (ColumnReplay.columnRegister 2))) j).set
    (columnBank (saved (ColumnReplay.columnRegister 3))) j).comap columnBank = _
  simp only [Data.comap_set inj, hView, OffsetSweep.columnInitialWith, OffsetSweep.initial,
    saved, BucketLaunch.pair_set_left, BucketLaunch.pair_set_right, hVal, j,
    ColumnReplay.stepInitial_set_column_with]
  simp only [ColumnReplay.stepInitial_mem_with]

private def step {r : ℕ} (p : List (Jobs.Instruction .exact r)) : Code .exact 544 :=
  .seq prepare ((OffsetSweep.columnCode p).rename columnBank)

private abbrev stepVerdict : Fin 544 := columnBank (OffsetSweep.verdict 267)

/-- Fixed native nested traversal of physical columns and terminal offsets. -/
def code {r : ℕ} (p : List (Jobs.Instruction .exact r)) : Code .exact (4 + 544 + 544) :=
  OffsetSweep.code (step p) lane stepVerdict

/-- Initialize the reusable column template and both scratch banks. -/
def initial (L : Layout) (low r k w : ℕ) (mem : ℕ → ℕ) (offsetScratch : Data 267)
    (columnScratch : Data 544) : Data (4 + 544 + 544) :=
  OffsetSweep.initial (r + 2) (seed L low r k w mem offsetScratch) columnScratch

private def stepWith (lookup : Code .exact 7) : Code .exact 544 :=
  .seq prepare ((OffsetSweep.columnCodeWith lookup).rename columnBank)

/-- Verify the complete successor rectangle using the chosen executable instruction fetch. -/
def codeWith (lookup : Code .exact 7) : Code .exact (4 + 544 + 544) :=
  OffsetSweep.code (stepWith lookup) lane stepVerdict

/-- Both reset templates retain the instruction tape arguments. -/
def initialWith (dispatch : Fetch.Backend) (L : Layout) (low r k w : ℕ) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544) : Data (4 + 544 + 544) :=
  OffsetSweep.initial (r + 2) (seedWith dispatch L low r k w mem offsetScratch) columnScratch

/-- Embedded instruction dispatch gives the original traversal code. -/
theorem codeWith_embedded {r : ℕ} (p : List (Jobs.Instruction .exact r)) :
    codeWith (Fetch.Backend.embedded p).program = code p := by
  simp only [codeWith, code, stepWith, step, OffsetSweep.columnCodeWith_embedded]

/-- Embedded instruction dispatch gives the original traversal template. -/
theorem initialWith_embedded {q : ℕ} (p : List (Jobs.Instruction .exact q)) (L : Layout)
    (low r k w : ℕ) (mem : ℕ → ℕ) (offsetScratch : Data 267) (columnScratch : Data 544) :
    initialWith (Fetch.Backend.embedded p) L low r k w mem offsetScratch columnScratch =
      initial L low r k w mem offsetScratch columnScratch := by
  simp only [initialWith, initial, seedWith, seed, OffsetSweep.columnInitialWith_embedded]

/-- Single verdict of the complete successor-column traversal. -/
abbrev verdict : Fin (4 + 544 + 544) := OffsetSweep.verdict 544

/-- The native column loop checks every physical successor word at every active offset. -/
theorem exec_with {h low r k w base m : ℕ} (dispatch : Fetch.Backend) (cmp : Family)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h)
    (fixedAt pre ticks : ℕ) (start : Row r k) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let perOffset := 110 * k + 3 * dispatch.ticks + 11 * (w + 1)
    Fits m (2 ^ low) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    (∀ o : Offset low, Fits m (L.origin + o.val) ∧ Fits m (L.previous o.val + (r + 2) * k) ∧
      Fits m (L.current o.val + tickWidth r k w)) →
    (∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (packedRow start j).toNat) →
    dispatch.Sound m p mem →
    ∃ y, ExecWithin m (codeWith dispatch.program)
        (initialWith dispatch L low r k w mem offsetScratch columnScratch) y
        ((r + 2) * (2 ^ low * (perOffset + 533) + 560) + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔ ∀ o : Offset low,
        let before := predecessorTick v pre start out inc o
        let now := terminalTick v out o
        let z := clockSignals control alu w p (readRow (rowPart before)) (slotPart now)
        L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop →
          RowAdjacency.Checks cmp k z (rowPart now)) := by
  intro L P perOffset hN hR hk hw hBudget hK h13 hRoom ho hi hf sound
  let valid (c : Column r) (o : Offset low) : Prop :=
    let before := predecessorTick v pre start out inc o
    let now := terminalTick v out o
    let z := clockSignals control alu w p (readRow (rowPart before)) (slotPart now)
    L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop →
      (cmp.circuitry r k).eval interpretation
        (encode k (RowAdjacency.input z.action z.current z.arithmetic z.fault c
          (rowPart now c).val)) 0 = true
  let accept (i : ℕ) : Prop := ∀ hi : i < r + 2, ∀ o, valid (columnAt ⟨i, hi⟩) o
  let a := seedWith dispatch L low r k w mem offsetScratch
  let time := 2 ^ low * (perOffset + 533) + 2 + 8
  have hRoomCols : Fits m ((r + 2) * k) := by
    obtain ⟨_, _, hBound⟩ := hRoom 0
    exact hBound.of_le (by rw [tickWidth]; omega)
  have hStep (i : ℕ) (hi' : i < r + 2) : ∃ b,
      ExecWithin m (stepWith dispatch.program) (a.set lane i) b time ∧ b.mem = mem ∧
      b.regs stepVerdict ≤ 1 ∧ (b.regs stepVerdict = 1 ↔ accept i) := by
    let j : Fin (r + 2) := ⟨i, hi'⟩
    obtain ⟨b, hb, hView⟩ := prepare_exec dispatch L mem offsetScratch j hR hRoomCols
    obtain ⟨d, hd, hdm, hdb, hdv⟩ := OffsetSweep.column_exec_with (base := base)
      dispatch cmp control alu p (columnAt j) v fixedAt pre ticks start mem offsetScratch out inc
        hN hR hk hw hBudget hK h13 hRoom ho hi hf sound
    have hRun : ExecWithin m (OffsetSweep.columnCodeWith dispatch.program) (b.comap columnBank) d
        (2 ^ low * (perOffset + 533) + 2) := by
      rw [hView]
      exact hd
    have inj : columnBank.Injective := Fin.natAdd_injective _ _
    let y := d.extend columnBank b
    have read : y.regs stepVerdict = d.regs (OffsetSweep.verdict 267) :=
      Data.extend_regs_of_eq inj d b _ _ rfl
    refine ⟨y, (hb.seq (hRun.rename inj)).mono (by dsimp only [time]; omega),
      hdm, read ▸ hdb, ?_⟩
    rw [read, hdv]
    change (∀ o, valid (columnAt j) o) ↔ accept i
    exact ⟨fun h _ => h, fun h => h hi'⟩
  obtain ⟨y, hy, hm, hyb, hyv⟩ := OffsetSweep.exec (stepWith dispatch.program) lane stepVerdict
    accept a columnScratch hR (h13.of_le (by decide : 1 ≤ 13)) hStep
  refine ⟨y, ?_, hm, hyb, hyv.trans ?_⟩
  · have htime : time + 544 + 6 = 2 ^ low * (perOffset + 533) + 560 := by dsimp only [time]
    simpa only [codeWith, initialWith, htime] using hy
  · refine ⟨fun h o hw c => ?_, fun h i hi' hj o hw => ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j : Fin (r + 2), columnAt j = c := by
        cases c with
        | status => exact ⟨0, rfl⟩
        | value => exact ⟨(0 : Fin (r + 1)).succ, rfl⟩
        | reg j => exact ⟨j.succ.succ, rfl⟩
      exact h j.val j.isLt j.isLt o hw
    · exact h o hw (columnAt ⟨i, hj⟩)
/-- The native column loop checks every physical successor word at every active offset. -/
theorem exec {h low r k w base m : ℕ} (cmp : Family)
    (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (v : Position h)
    (fixedAt pre ticks : ℕ) (start : Row r k) (mem : ℕ → ℕ)
    (offsetScratch : Data 267) (columnScratch : Data 544)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let perOffset := 110 * k + 9 * p.length + 11 * (w + 1)
    Fits m (2 ^ low) → Fits m (r + 2) → k ≤ m → w + 1 ≤ m →
    Fits m (Arithmetic.budget w) → Fits m (2 ^ k) → Fits m 13 →
    (∀ o : Offset low, Fits m (L.origin + o.val) ∧ Fits m (L.previous o.val + (r + 2) * k) ∧
      Fits m (L.current o.val + tickWidth r k w)) →
    (∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (packedRow start j).toNat) →
    (∀ ins ∈ p, Fetch.FitsFields m (fields (some ins))) →
    ∃ y, ExecWithin m (code p) (initial L low r k w mem offsetScratch columnScratch) y
        ((r + 2) * (2 ^ low * (perOffset + 545) + 560) + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔ ∀ o : Offset low,
        let before := predecessorTick v pre start out inc o
        let now := terminalTick v out o
        let z := clockSignals control alu w p (readRow (rowPart before)) (slotPart now)
        L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop →
          RowAdjacency.Checks cmp k z (rowPart now)) := by
  intro L P perOffset hN hR hk hw hBudget hK h13 hRoom ho hi hf hFits
  obtain ⟨y, hr, hm, hb, hv⟩ := exec_with (base := base) (Fetch.Backend.embedded p)
    cmp control alu p v fixedAt pre ticks start mem offsetScratch columnScratch out inc
      hN hR hk hw hBudget hK h13 hRoom ho hi hf (Fetch.Backend.embedded_sound p mem hFits)
  rw [codeWith_embedded, initialWith_embedded] at hr
  have hTime : 110 * k + 3 * (3 * p.length + 4) + 11 * (w + 1) + 533 = perOffset + 545 := by
    dsimp only [perOffset]
    omega
  simp only [Fetch.Backend.embedded, hTime] at hr
  exact ⟨y, hr, hm, hb, hv⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.AllColumns
