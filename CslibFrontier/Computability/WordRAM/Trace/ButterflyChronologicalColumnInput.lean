/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOperand
import all CslibFrontier.Computability.WordRAM.Trace.PublicControl
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Native current and arithmetic row inputs

The current row and arithmetic buses use the same selected predecessor word.
The native code caps the word for arithmetic, selects the datapath result at
the destination, and supplies zero register inputs at header and terminal cells.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ColumnInput

private abbrev status : Fin 12 := 0
private abbrev counter : Fin 12 := 1
private abbrev destination : Fin 12 := 2
private abbrev arithmetic : Fin 12 := 3
private abbrev index : Fin 12 := 4
private abbrev count : Fin 12 := 5
private abbrev oldWord : Fin 12 := 6
private abbrev span : Fin 12 := 7
private abbrev zero : Fin 12 := 8

/-- The PC used by the physical successor comparison. -/
abbrev currentPC : Fin 12 := 9

/-- The untruncated predecessor word used by jump and other non-arithmetic actions. -/
abbrev currentWord : Fin 12 := 10

/-- The capped predecessor or new arithmetic word for this column. -/
abbrev arithmeticWord : Fin 12 := 11

private def clearWord : Code .exact 12 := ram_exact[currentWord ← #0; arithmeticWord ← #0]

private def registerColumn : Code .exact 12 :=
  .seq (.op (.copy currentWord oldWord)) <|
    .branch (.eq index destination) (.op (.copy arithmeticWord arithmetic))
      (.op (.exactBin .mod arithmeticWord oldWord span))

private def running : Code .exact 12 :=
  .seq (.op (.copy currentPC counter)) (.branch (.lt index count) registerColumn clearWord)

/-- Select one column's PC, current value, and arithmetic input from the native scalar words. -/
def code : Code .exact 12 :=
  .branch (.eq status zero) running (.seq (.op (.const currentPC 0)) clearWord)

/-- Status, PC, writeback and the current untruncated physical predecessor word. -/
@[expose] def initial (r w state pc dest result i old : ℕ) (mem : ℕ → ℕ) : Data 12 :=
  (⟨![state, pc, dest, result, i, r, 0, 2 ^ w, 0, 0, 0, 0], mem⟩ : Data 12).set 6 old

/-- The computed inputs match every register and header column, including terminal padding. -/
theorem exec {m r w : ℕ} (state pc dest result i old : ℕ) (mem : ℕ → ℕ)
    (wide : Fits m (2 ^ w)) :
    ∃ y, ExecWithin m code (initial r w state pc dest result i old mem) y 7 ∧ y.mem = mem ∧
      y.regs currentPC = (if state = 0 then pc else 0) ∧
      y.regs currentWord = (if state = 0 ∧ i < r then old else 0) ∧
      y.regs arithmeticWord =
        (if state = 0 ∧ i < r then (if i = dest then result else old % 2 ^ w) else 0) := by
  have hp := Nat.two_pow_pos w
  have cap := (Nat.mod_lt old hp).trans wide
  wram_exec [code, running, registerColumn, clearWord, initial, Matrix.cons_val,
    status, counter, destination, arithmetic, index, count, oldWord, span, zero, hp, cap,
    fits_zero m] <;> wram_simp [initial] <;> simp_all

namespace FromRow

open Layers Clock RowAdjacency

private abbrev reader : Fin 18 → Fin 30 := Fin.castAdd 12
private abbrev selection : Fin 12 → Fin 30 := Fin.natAdd 18
private abbrev oldInput : Fin 30 := selection oldWord

/-- The physically computed PC of the current step. -/
abbrev pcWord : Fin 30 := Fin.natAdd 18 currentPC

/-- The physically read old value of the selected column. -/
abbrev previousWord : Fin 30 := Fin.natAdd 18 currentWord

/-- The selected arithmetic value of the column. -/
abbrev resultWord : Fin 30 := Fin.natAdd 18 arithmeticWord

/-- Read the selected old value, then compute the current and arithmetic buses. -/
def code : Code .exact 30 :=
  .seq (Operand.code.rename reader) <|
    .seq (.op (.copy oldInput (reader Operand.value))) (ColumnInput.code.rename selection)

/-- The whole old word is needed before the arithmetic-width cap is applied. -/
def initial (r k w base state pc dest result i : ℕ) (mem : ℕ → ℕ) : Data 30 :=
  BucketLaunch.pair (Operand.initial base i r k k mem)
    (ColumnInput.initial r w state pc dest result i 0 mem)

/-- The reader and selector use two copies of the same column register index. -/
theorem initial_set_selector (r k w base state pc dest result i j : ℕ) (mem : ℕ → ℕ) :
    (((initial r k w base state pc dest result i mem).set 1 j).set 22 j) =
      initial r k w base state pc dest result j mem := by
  apply Data.ext
  · funext t
    fin_cases t <;> rfl
  · rfl

/-- The selected predecessor field is read at its actual address. The same physical word
supplies the old value and the truncated arithmetic input. -/
theorem exec_row {m r k w base : ℕ} (state pc dest result i : ℕ)
    (before : BitString (tickWidth r k w)) (mem : ℕ → ℕ)
    (indices : Fits m (r + 2)) (room : Fits m (base + (r + 2) * k)) (width : k ≤ m)
    (wide : Fits m (2 ^ k)) (cap : Fits m (2 ^ w))
    (image : PackedFieldScan.bits mem base ((r + 2) * k) =
      before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)) :
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val⟩
    let old := PublicControl.register s i
    ∃ y, ExecWithin m code (initial r k w base state pc dest result i mem) y (11 * k + 25) ∧
      y.mem = mem ∧ y.regs pcWord = (if state = 0 then pc else 0) ∧
      y.regs previousWord = (if state = 0 ∧ i < r then old else 0) ∧
      y.regs resultWord =
        (if state = 0 ∧ i < r then (if i = dest then result else old % 2 ^ w) else 0) := by
  intro row s old
  let x := initial r k w base state pc dest result i mem
  have injReader : reader.Injective := Fin.castAdd_injective _ _
  have injSelection : selection.Injective := Fin.natAdd_injective _ _
  have hReader : x.comap reader = Operand.initial base i r k k mem := by
    apply Data.ext
    · funext j
      simp only [x, initial, BucketLaunch.pair, Data.comap_regs, Fin.addCases_left]
    · rfl
  have he (j : Fin r) : (row (.reg j)).val % 2 ^ k = (row (.reg j)).val :=
    Nat.mod_eq_of_lt (row (.reg j)).isLt
  have hOld : PublicControl.register
      (⟨(row .value).val, fun j => (row (.reg j)).val % 2 ^ k⟩ : Registers r) i = old :=
    congrArg (fun rs : Fin r → ℕ => PublicControl.register ⟨(row .value).val, rs⟩ i) (funext he)
  obtain ⟨a, ha, ham, hav⟩ := Operand.exec_row_with_cap (cap := k) before mem
    indices room width wide image
  let b := a.extend reader x
  have runA : ExecWithin m (Operand.code.rename reader) x b (11 * k + 17) :=
    (hReader.symm ▸ ha).rename injReader
  have hRead : b.regs (reader Operand.value) = old :=
    (Data.extend_regs_of_eq injReader a x _ _ rfl).trans (hav.trans hOld)
  let c := b.set oldInput (b.regs (reader Operand.value))
  have runB : ExecWithin m (.op (B := .exact) (.copy oldInput (reader Operand.value))) b c 1 :=
    ExecWithin.copy
  have hPrevious : b.comap selection = ColumnInput.initial r w state pc dest result i 0 mem := by
    apply Data.ext
    · funext j
      rw [Data.comap_regs, Data.extend_regs_of_forall_ne a x _ (fun l => Fin.castAdd_ne_natAdd l j)]
      simp only [x, initial, BucketLaunch.pair, Fin.addCases_right]
    · exact ham
  have hSelection : c.comap selection = ColumnInput.initial r w state pc dest result i old mem := by
    change (b.set (selection oldWord) (b.regs (reader Operand.value))).comap selection = _
    rw [Data.comap_set injSelection, hPrevious, hRead, ColumnInput.initial, ColumnInput.initial,
      Data.set_set]
  obtain ⟨d, hd, hdm, hpc, hword, halu⟩ := ColumnInput.exec state pc dest result i old mem cap
  let y := d.extend selection c
  have runC : ExecWithin m (ColumnInput.code.rename selection) c y 7 :=
    (hSelection.symm ▸ hd).rename injSelection
  exact ⟨y, (runA.seq (runB.seq runC)).mono (by omega), hdm,
    (Data.extend_regs_of_eq injSelection d c _ _ rfl).trans hpc,
    (Data.extend_regs_of_eq injSelection d c _ _ rfl).trans hword,
    (Data.extend_regs_of_eq injSelection d c _ _ rfl).trans halu⟩

/-- Header columns use the out-of-range sentinel; register columns use their literal index. -/
def registerIndex {r : ℕ} : Column r → ℕ
  | .reg j => j.val
  | _ => r

/-- The physical current PC and register inputs match the successor circuit buses. The datapath
supplies the decoded destination and arithmetic result for that chronological row. -/
theorem physical_exec {h low r k w base m : ℕ} (z : Signals r) (c : Column r)
    (v : Position h) (o : Offset low) (fixedAt pre ticks dest result : ℕ)
    (start : Row r k) (mem : ℕ → ℕ) (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let before := predecessorTick v pre start out inc o
    let row := rowPart before
    let s : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val⟩
    let state := (row .status).val
    let pc := (row .value).val
    Fits m (r + 2) → Fits m (L.previous o.val + (r + 2) * k) → k ≤ m →
    Fits m (2 ^ k) → Fits m (2 ^ w) →
    (∀ b a, mem (P.outBase b + SlotDirection.ordinal a) = (out b a).toNat) →
    (∀ b a, mem (P.incBase b + SlotDirection.ordinal a) = (inc b a).toNat) →
    (∀ j : Fin ((r + 2) * k), mem (fixedAt + j.val) = (packedRow start j).toNat) →
    (z.current = if state = 0 then s else ⟨0, fun _ => 0⟩) →
    (∀ j, z.arithmetic j = if state = 0 then
      (if j.val = dest then result else s.regs j % 2 ^ w) else 0) →
    ∃ y, ExecWithin m code
      (initial r k w (L.previous o.val) state pc dest result (registerIndex c) mem) y
        (11 * k + 25) ∧ y.mem = mem ∧ y.regs pcWord = z.current.pc ∧
        y.regs previousWord = c.readReg z.current.regs ∧
        y.regs resultWord = c.readReg z.arithmetic := by
  intro L P before row s state pc indices room width wide cap ho hi hf hCurrent hArithmetic
  obtain ⟨_, image⟩ := fields_read (base := base) v fixedAt pre ticks start mem out inc ho hi hf o
  obtain ⟨y, hy, hm, hpc, hOld, hALU⟩ := exec_row state pc dest result (registerIndex c) before mem
    indices room width wide cap image
  refine ⟨y, hy, hm, ?_, ?_, ?_⟩
  · rw [hpc, hCurrent]
    split <;> rfl
  · rw [hOld, hCurrent]
    cases c with
    | status | value =>
      simp only [registerIndex, lt_self_iff_false, and_false, ite_false, Column.readReg]
    | reg j =>
      simp only [registerIndex, PublicControl.register, j.isLt, ↓reduceDIte, and_true,
        Column.readReg]
      split <;> rfl
  · rw [hALU]
    cases c with
    | status | value =>
      simp only [registerIndex, lt_self_iff_false, and_false, ite_false, Column.readReg]
    | reg j =>
      simpa only [registerIndex, PublicControl.register, j.isLt, ↓reduceDIte, and_true,
        Column.readReg] using (hArithmetic j).symm

namespace Caller

private abbrev left {s : ℕ} : Fin s → Fin (s + 30) := Fin.castAdd 30
private abbrev right {s : ℕ} : Fin 30 → Fin (s + 30) := Fin.natAdd s
private def argumentRegister : Fin 5 → Fin 30 := ![0, 18, 19, 20, 21]

/-- Address, state, PC, decoded destination and writeback, in the caller's register order. -/
@[expose] def values (prev state pc dest writeback : ℕ) : Fin 5 → ℕ :=
  ![prev, state, pc, dest, writeback]

/-- Copy the live datapath arguments to the reader and column-selection bank. -/
def load {s : ℕ} (source : Fin 5 → Fin s) : Code .exact (s + 30) :=
  copyBank (left ∘ source) (right ∘ argumentRegister) (right pcWord)

private theorem initial_argument (r k w prev state pc dest writeback i : ℕ)
    (mem : ℕ → ℕ) (j : Fin 5) :
    (initial r k w prev state pc dest writeback i mem).regs (argumentRegister j) =
      values prev state pc dest writeback j := by
  fin_cases j <;> rfl

private theorem initial_frame (r k w prev state pc dest writeback i : ℕ)
    (mem : ℕ → ℕ) (j : Fin 30) (keep : ∀ t, argumentRegister t ≠ j) :
    (initial r k w prev state pc dest writeback i mem).regs j =
      (initial r k w 0 0 0 0 0 i mem).regs j := by
  fin_cases j <;> first | rfl | exact False.elim (keep 0 rfl) | exact False.elim (keep 1 rfl) |
    exact False.elim (keep 2 rfl) | exact False.elim (keep 3 rfl) | exact False.elim (keep 4 rfl)

/-- Prepare the active physical column from the five runtime words, preserving the full caller. -/
theorem load_exec {m s r k w i prev state pc dest writeback : ℕ} (source : Fin 5 → Fin s)
    (x : Data s) (hInput : ∀ j, x.regs (source j) = values prev state pc dest writeback j) :
    ∃ y, ExecWithin m (load source)
        (BucketLaunch.pair x (initial r k w 0 0 0 0 0 i x.mem)) y 6 ∧
      y.mem = x.mem ∧ y.comap (Fin.castAdd 30) = x ∧
      y.comap (Fin.natAdd s) = initial r k w prev state pc dest writeback i x.mem := by
  let a := BucketLaunch.pair x (initial r k w 0 0 0 0 0 i x.mem)
  have inj : (right : Fin 30 → Fin (s + 30)).Injective := Fin.natAdd_injective _ _
  have hArg : argumentRegister.Injective := by
    change ∀ (x y : Fin 5), argumentRegister x = argumentRegister y → x = y
    decide
  have sep (i : Fin s) (j : Fin 30) : left i ≠ right j :=
    Fin.castAdd_ne_natAdd i j
  obtain ⟨y, hy, hMem, hyRead, hyFrame⟩ := copyBank_exec (B := .exact)
    (left ∘ source) (right ∘ argumentRegister) (right pcWord) (inj.comp hArg)
    (fun i j => sep (source i) (argumentRegister j)) m a
  refine ⟨y, hy, hMem, Data.ext ?_ hMem, Data.ext ?_ hMem⟩
  · funext j
    rw [Data.comap_regs, hyFrame _ (fun i => (sep j (argumentRegister i)).symm)]
    simp only [a, BucketLaunch.pair, Fin.addCases_left]
  · funext j
    by_cases h : ∃ i, argumentRegister i = j
    · obtain ⟨i, rfl⟩ := h
      change y.regs ((right ∘ argumentRegister) i) = _
      rw [hyRead, Function.comp_apply, initial_argument]
      simpa only [a, BucketLaunch.pair, Fin.addCases_left] using hInput i
    · have hn (i : Fin 5) : argumentRegister i ≠ j := fun he => h ⟨i, he⟩
      rw [Data.comap_regs, hyFrame _ (fun i he => hn i (inj he))]
      simpa only [a, BucketLaunch.pair, Fin.addCases_right] using
        (initial_frame r k w prev state pc dest writeback i x.mem j hn).symm

/-- Prepare a column's input register bank and run its physical predecessor read. -/
def read {s : ℕ} (source : Fin 5 → Fin s) : Code .exact (s + 30) :=
  .seq (load source) (FromRow.code.rename (Fin.natAdd s))

/-- The same runtime arguments served by the chronological datapath suffice for the complete
physical predecessor read and column value selection. -/
theorem physical_exec {h low r k w base m s : ℕ} (z : Signals r) (c : Column r)
    (v : Position h) (o : Offset low) (fixedAt pre ticks dest result : ℕ)
    (start : Row r k) (x : Data s) (source : Fin 5 → Fin s)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let before := predecessorTick v pre start out inc o
    let row := rowPart before
    let a : Registers r := ⟨(row .value).val, fun j => (row (.reg j)).val⟩
    let state := (row .status).val
    let pc := (row .value).val
    Fits m (r + 2) → Fits m (L.previous o.val + (r + 2) * k) → k ≤ m →
    Fits m (2 ^ k) → Fits m (2 ^ w) →
    (∀ b a, x.mem (P.outBase b + SlotDirection.ordinal a) = (out b a).toNat) →
    (∀ b a, x.mem (P.incBase b + SlotDirection.ordinal a) = (inc b a).toNat) →
    (∀ j : Fin ((r + 2) * k), x.mem (fixedAt + j.val) = (packedRow start j).toNat) →
    (z.current = if state = 0 then a else ⟨0, fun _ => 0⟩) →
    (∀ j, z.arithmetic j = if state = 0 then
      (if j.val = dest then result else a.regs j % 2 ^ w) else 0) →
    (∀ i, x.regs (source i) = values (L.previous o.val) state pc dest result i) →
    ∃ y, ExecWithin m (read source)
      (BucketLaunch.pair x (initial r k w 0 0 0 0 0 (registerIndex c) x.mem)) y (11 * k + 31) ∧
      y.mem = x.mem ∧ y.comap (Fin.castAdd 30) = x ∧
      y.regs (Fin.natAdd s pcWord) = z.current.pc ∧
      y.regs (Fin.natAdd s previousWord) = c.readReg z.current.regs ∧
      y.regs (Fin.natAdd s resultWord) = c.readReg z.arithmetic := by
  intro L P before row a state pc indices room width wide cap ho hi hf hc hALU hInput
  obtain ⟨u, hu, hum, huLeft, huRight⟩ := load_exec source x hInput
  obtain ⟨b, hb, hbm, hpc, hPrevious, hResult⟩ :=
    FromRow.physical_exec (base := base) z c v o fixedAt pre ticks dest result start x.mem out inc
      indices room width wide cap ho hi hf hc hALU
  have inj : (right : Fin 30 → Fin (s + 30)).Injective := Fin.natAdd_injective _ _
  let y := b.extend right u
  have runB : ExecWithin m (FromRow.code.rename right) u y (11 * k + 25) :=
    (huRight.symm ▸ hb).rename inj
  have hValue (i : Fin 30) : y.regs (right i) = b.regs i :=
    Data.extend_regs_of_eq inj b u _ _ rfl
  refine ⟨y, (hu.seq runB).mono (by omega), hbm, Data.ext ?_ hbm,
    (hValue pcWord).trans hpc, (hValue previousWord).trans hPrevious,
    (hValue resultWord).trans hResult⟩
  funext j
  rw [Data.comap_regs, Data.extend_regs_of_forall_ne b u _ (fun i =>
    (Fin.castAdd_ne_natAdd j i).symm)]
  exact congrArg (fun d : Data s => d.regs j) huLeft

end Caller

end FromRow

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ColumnInput
