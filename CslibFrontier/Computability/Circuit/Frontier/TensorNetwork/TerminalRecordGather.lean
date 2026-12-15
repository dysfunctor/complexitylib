/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape
public import CslibFrontier.Computability.WordRAM.CopyExact
public import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Gather one shared terminal field tape in native RAM

Each record row supplies the source address, the computed destination and the
actual length of its field. One fixed loop streams those rows and invokes the
exact array copy bank. The source and descriptor arrays stay available until
all terminal tape words have been written.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.TerminalRecordGather

open Cslib.WordRAM Finset

private abbrev bank : Fin 7 → Fin 10 := Fin.castAdd 3
private abbrev ptr : Fin 10 := 7
private abbrev cursor : Fin 10 := 8
private abbrev limit : Fin 10 := 9

private def readRow : Code .exact 10 :=
  .seq (.op (.load (bank ArrayCopy.src) cursor)) <|
  .seq (.op (.const (bank ArrayCopy.one) 1)) <|
  .seq (.op (.exactBin .add ptr cursor (bank ArrayCopy.one))) <|
  .seq (.op (.load (bank ArrayCopy.dst) ptr)) <|
  .seq (.op (.exactBin .add ptr ptr (bank ArrayCopy.one))) <|
  .seq (.op (.load (bank ArrayCopy.len) ptr)) <|
    .op (.exactBin .add cursor ptr (bank ArrayCopy.one))

private def body : Code .exact 10 := .seq readRow (ArrayCopy.exactProgram.rename bank)

/-- The fixed variable-width field gatherer. -/
def code : Code .exact 10 := .loop (.lt cursor limit) body

/-- Initialize the cursor on the first three-word record. -/
def initial (rows count : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨Function.update (Function.update (fun _ => 0) cursor rows) limit (rows + 3 * count), mem⟩

private def rowData (x : Data 10) (row source destination length : ℕ) : Data 10 :=
  ((((((x.set (bank ArrayCopy.src) source).set (bank ArrayCopy.one) 1).set ptr (row + 1)).set
    (bank ArrayCopy.dst) destination).set ptr (row + 2)).set (bank ArrayCopy.len) length).set
      cursor (row + 3)

private theorem readRow_exec {w row source destination length : ℕ} (x : Data 10)
    (hCur : x.regs cursor = row) (h1 : Fits w 1) (hEnd : Fits w (row + 3))
    (hSrc : x.mem row = source) (hDst : x.mem (row + 1) = destination)
    (hLen : x.mem (row + 2) = length) :
    ExecWithin w readRow x (rowData x row source destination length) 7 := by
  have hA := hEnd.of_le (show row + 1 ≤ row + 3 by omega)
  have hB := hEnd.of_le (show row + 2 ≤ row + 3 by omega)
  wram_exec [readRow, hCur, h1, hSrc, hDst, hLen, hA, hB, hEnd]
  rfl

private theorem body_exec_of_separated {w row source destination length : ℕ} (x : Data 10)
    (hCur : x.regs cursor = row) (h1 : Fits w 1) (hEnd : Fits w (row + 3))
    (hSrc : x.mem row = source) (hDst : x.mem (row + 1) = destination)
    (hLen : x.mem (row + 2) = length)
    (hSource : Fits w (source + length)) (hDestination : Fits w (destination + length))
    (hSeparated : source + length ≤ destination ∨ destination + length ≤ source) :
    ∃ y, ExecWithin w body x y (7 * length + 11) ∧
      y.regs cursor = row + 3 ∧ y.regs limit = x.regs limit ∧
      y.mem = ArrayCopy.copyPrefix x.mem source destination length := by
  let pre := rowData x row source destination length
  let copyInput := pre.comap bank
  have hS : copyInput.regs ArrayCopy.src = source := rfl
  have hD : copyInput.regs ArrayCopy.dst = destination := rfl
  have hL : copyInput.regs ArrayCopy.len = length := rfl
  obtain ⟨a, hcopy, hmem, _⟩ := ArrayCopy.exec_exact_with_registers copyInput h1
    (by simpa only [hS, hL] using hSource) (by simpa only [hD, hL] using hDestination)
    (by simpa only [hS, hD, hL] using hSeparated.imp_right Or.inl)
  have inj : Function.Injective bank := Fin.castAdd_injective 7 3
  let y := a.extend bank pre
  have run : ExecWithin w (ArrayCopy.exactProgram.rename bank) pre y (7 * length + 4) := by
    simpa only [hL] using (ExecWithin.rename inj hcopy)
  have hc : y.regs cursor = pre.regs cursor :=
    Data.extend_regs_of_forall_ne a pre _ (fun j h => by
      have hval := congrArg Fin.val h
      change j.val = 8 at hval
      have := j.isLt
      omega)
  have hl : y.regs limit = pre.regs limit :=
    Data.extend_regs_of_forall_ne a pre _ (fun j h => by
      have hval := congrArg Fin.val h
      change j.val = 9 at hval
      have := j.isLt
      omega)
  refine ⟨y, ?_, hc.trans rfl, hl.trans rfl, ?_⟩
  · exact ((readRow_exec x hCur h1 hEnd hSrc hDst hLen).seq run).mono (by omega)
  · change a.mem = ArrayCopy.copyPrefix x.mem source destination length
    exact hmem

private theorem body_exec {w row source destination length : ℕ} (x : Data 10)
    (hCur : x.regs cursor = row) (h1 : Fits w 1) (hEnd : Fits w (row + 3))
    (hSrc : x.mem row = source) (hDst : x.mem (row + 1) = destination)
    (hLen : x.mem (row + 2) = length)
    (hSource : Fits w (source + length)) (hDestination : Fits w (destination + length))
    (hSeparated : source + length ≤ destination) :
    ∃ y, ExecWithin w body x y (7 * length + 11) ∧
      y.regs cursor = row + 3 ∧ y.regs limit = x.regs limit ∧
      y.mem = ArrayCopy.copyPrefix x.mem source destination length :=
  body_exec_of_separated x hCur h1 hEnd hSrc hDst hLen hSource hDestination (Or.inl hSeparated)

variable {A : Type} {n : ℕ} (layout : FieldTape A n)

/-- The literal destination associated to the actual record order. -/
@[expose] def destination (dst : ℕ) (i : Fin n) : ℕ := dst + (layout.numberedSlice i).start

/-- The native row image before the gather begins. -/
structure RowImage (rows dst : ℕ) (mem : ℕ → ℕ) (source : Fin n → ℕ) : Prop where
  /-- All rows precede the output tape. -/
  before : rows + 3 * n ≤ dst
  /-- Each input interval stays below the output tape. -/
  sourceBefore : ∀ i, source i + layout.lengths i ≤ dst
  /-- The first column is the actual source. -/
  sourceWord : ∀ i, mem (rows + 3 * i.val) = source i
  /-- The second column is the address of this record's output field. -/
  destinationWord : ∀ i, mem (rows + 3 * i.val + 1) = destination layout dst i
  /-- The third column is the exact width. -/
  widthWord : ∀ i, mem (rows + 3 * i.val + 2) = layout.lengths i

/-- The compact descriptor contains three numeric words per actual terminal record. -/
def descriptorCell (dst : ℕ) (source : Fin n → ℕ) (j : Fin (n * 3)) : ℕ :=
  let row := finProdFinEquiv.symm j
  ![source row.1, destination layout dst row.1, layout.lengths row.1] row.2

/-- Loading the compact descriptor establishes the exact native row image. -/
theorem RowImage.of_descriptor {rows dst : ℕ} {mem : ℕ → ℕ} {source : Fin n → ℕ}
    (before : rows + 3 * n ≤ dst) (sourceBefore : ∀ i, source i + layout.lengths i ≤ dst)
    (loaded : ∀ j : Fin (n * 3), mem (rows + j.val) = descriptorCell layout dst source j) :
    RowImage layout rows dst mem source := by
  have cell (i : Fin n) (column : Fin 3) : mem (rows + 3 * i.val + column.val) =
      ![source i, destination layout dst i, layout.lengths i] column := by
    have h := loaded (finProdFinEquiv (i, column))
    have loc : rows + (finProdFinEquiv (i, column)).val = rows + 3 * i.val + column.val := by
      change rows + (column.val + 3 * i.val) = _
      omega
    rw [loc] at h
    simpa only [descriptorCell, finProdFinEquiv.symm_apply_apply] using h
  exact ⟨before, sourceBefore, fun i => Nat.add_zero _ ▸ cell i 0,
    fun i => cell i 1, fun i => cell i 2⟩

/-- A three-word descriptor can copy only a prefix of each full physical field. -/
structure GappedRowImage (rows dst : ℕ) (mem : ℕ → ℕ)
    (source copied : Fin n → ℕ) : Prop where
  /-- All descriptors precede the output tape. -/
  before : rows + 3 * n ≤ dst
  /-- Each copied source prefix precedes the output tape. -/
  sourceBefore : ∀ i, source i + copied i ≤ dst
  /-- Copy widths fit the original fields. -/
  copyBound : ∀ i, copied i ≤ layout.lengths i
  /-- First descriptor word, the actual source. -/
  sourceWord : ∀ i, mem (rows + 3 * i.val) = source i
  /-- Second descriptor word, the full layout's field origin. -/
  destinationWord : ∀ i, mem (rows + 3 * i.val + 1) = destination layout dst i
  /-- Third descriptor word, the number of words to copy. -/
  widthWord : ∀ i, mem (rows + 3 * i.val + 2) = copied i

private def pendingWidths (copied : Fin n → ℕ) (j : ℕ) : ℕ :=
  ∑ i : Fin n, if j ≤ i.val then copied i else 0

private theorem pendingWidths_next (copied : Fin n → ℕ) (i : Fin n) :
    pendingWidths copied i.val = copied i + pendingWidths copied (i.val + 1) := by
  classical
  have split (j : Fin n) : (if i.val ≤ j.val then copied j else 0) =
      (if j = i then copied j else 0) +
        (if i.val + 1 ≤ j.val then copied j else 0) := by
    by_cases hj : j = i
    · subst j
      simp
    · have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
      by_cases h : i.val ≤ j.val
      · rw [ite_eq_left h, ite_eq_right hj, ite_eq_left (show i.val + 1 ≤ j.val by omega),
          zero_add]
      · rw [ite_eq_right h, ite_eq_right hj, ite_eq_right (show ¬i.val + 1 ≤ j.val by omega),
          zero_add]
  unfold pendingWidths
  simp only [split, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

private def pending (j : ℕ) : ℕ := ∑ i : Fin n, if j ≤ i.val then layout.lengths i else 0

private theorem pending_next (i : Fin n) :
    pending layout i.val = layout.lengths i + pending layout (i.val + 1) :=
  pendingWidths_next layout.lengths i

private theorem destination_disjoint (dst : ℕ) {i j : Fin n} (hne : i ≠ j)
    (k : Fin (layout.lengths i)) :
    ¬ (destination layout dst j ≤ destination layout dst i + k.val ∧
      destination layout dst i + k.val < destination layout dst j + layout.lengths j) := by
  intro inside
  let l : Fin (layout.lengths j) :=
    ⟨destination layout dst i + k.val - destination layout dst j, by omega⟩
  have equal : (layout.numberedSlice i).start + k.val = (layout.numberedSlice j).start + l.val := by
    dsimp only [destination] at inside
    dsimp only [l, destination]
    omega
  have keys : (⟨i, k⟩ : (q : Fin n) × Fin (layout.lengths q)) = ⟨j, l⟩ :=
    layout.location_injective equal
  exact hne (congrArg Sigma.fst keys)

/-- Gather each specified source prefix into the unchanged physical field destinations.
The clock charges the copied words, and the frame includes the skipped field suffixes. -/
theorem gather_gapped_exec {w rows dst : ℕ} (mem : ℕ → ℕ) (source copied : Fin n → ℕ)
    (image : GappedRowImage layout rows dst mem source copied)
    (hOne : Fits w 1) (hEnd : Fits w (dst + layout.extent)) :
    ∃ y, ExecWithin w code (initial rows n mem) y (7 * (∑ i, copied i) + 13 * n + 2) ∧
      (∀ (i : Fin n) (k : Fin (copied i)),
        y.mem (destination layout dst i + k.val) = mem (source i + k.val)) ∧
      (∀ q, (∀ i, q < destination layout dst i ∨ destination layout dst i + copied i ≤ q) →
        y.mem q = mem q) := by
  let Gap (q : ℕ) : Prop :=
    ∀ i, q < destination layout dst i ∨ destination layout dst i + copied i ≤ q
  have belowGap (q : ℕ) (h : q < dst) : Gap q :=
    fun i => .inl (h.trans_le (Nat.le_add_right ..))
  let I (j : ℕ) (x : Data 10) := j ≤ n ∧ x.regs cursor = rows + 3 * j ∧
    x.regs limit = rows + 3 * n ∧
    (∀ (i : Fin n), i.val < j → ∀ k : Fin (copied i),
      x.mem (destination layout dst i + k.val) = mem (source i + k.val)) ∧
    ∀ q, Gap q → x.mem q = mem q
  let cost (j : ℕ) := 7 * pendingWidths copied j + 13 * (n - j)
  have start : I 0 (initial rows n mem) := by
    refine ⟨Nat.zero_le _, ?_, rfl, fun i h => (Nat.not_lt_zero i.val h).elim, fun _ _ => rfl⟩
    have distinct : cursor ≠ limit := by decide
    simp only [initial, Function.update_of_ne distinct, Function.update_self,
      Nat.mul_zero, Nat.add_zero]
  have advance : ∀ j x, I j x → (Cond.lt cursor limit).Holds x →
      ∃ j' y ticks, ExecWithin w body x y ticks ∧ I j' y ∧ ticks + 2 + cost j' ≤ cost j := by
    intro j x hx go
    obtain ⟨hj, hcur, hlimit, done, frame⟩ := hx
    change x.regs cursor < x.regs limit at go
    rw [hcur, hlimit] at go
    have jr : j < n := by omega
    let i : Fin n := ⟨j, jr⟩
    have hTable := image.before
    have hSource := image.sourceBefore i
    have hLength := (layout.numberedSlice i).endpoint
    have hBound := image.copyBound i
    have hDestination : destination layout dst i + copied i ≤ dst + layout.extent := by
      unfold destination
      omega
    have src : x.mem (rows + 3 * j) = source i :=
      (frame _ (belowGap _ (by omega))).trans (image.sourceWord i)
    have dest : x.mem (rows + 3 * j + 1) = destination layout dst i :=
      (frame _ (belowGap _ (by omega))).trans (image.destinationWord i)
    have len : x.mem (rows + 3 * j + 2) = copied i :=
      (frame _ (belowGap _ (by omega))).trans (image.widthWord i)
    obtain ⟨z, run, hZ, hZlim, hmem⟩ := body_exec x hcur hOne (hEnd.of_le (by omega))
      src dest len (hEnd.of_le (by omega)) (hEnd.of_le hDestination)
      (hSource.trans (Nat.le_add_right ..))
    refine ⟨j + 1, z, 7 * copied i + 11, run, ?_, ?_⟩
    · refine ⟨jr, hZ.trans (by omega), hZlim.trans hlimit, ?_, ?_⟩
      · intro k hk l
        rw [hmem]
        by_cases equal : k = i
        · subst k
          rw [ArrayCopy.copyPrefix_read l.isLt]
          exact frame _ (belowGap _ (by have := l.isLt; omega))
        · have noOverlap := destination_disjoint layout dst equal
            (Fin.castLE (image.copyBound k) l)
          rw [ArrayCopy.copyPrefix_outside]
          · exact done k (by have : k.val ≠ j := fun h => equal (Fin.ext h); omega) l
          · intro inside
            exact noOverlap ⟨inside.1, inside.2.trans_le (Nat.add_le_add_left hBound _)⟩
      · intro q hq
        rw [hmem, ArrayCopy.copyPrefix_outside]
        · exact frame q hq
        · exact fun h => (hq i).elim (fun lo => (Nat.not_lt_of_ge h.1) lo)
            (fun hi => (Nat.not_lt_of_ge hi) h.2)
    · have next := pendingWidths_next copied i
      change pendingWidths copied j = copied i + pendingWidths copied (j + 1) at next
      dsimp only [cost]
      rw [next, Nat.mul_add]
      omega
  obtain ⟨j, y, run, hy, exit⟩ := ExecWithin.loop_potential_state I cost advance start
  obtain ⟨hj, hcur, hlimit, done, frame⟩ := hy
  have exactCount : j = n := by
    change ¬y.regs cursor < y.regs limit at exit
    rw [hcur, hlimit] at exit
    omega
  have startCost : cost 0 = 7 * (∑ i, copied i) + 13 * n := by
    simp [cost, pendingWidths]
  rw [startCost] at run
  exact ⟨y, run, fun i k => done i (exactCount.symm ▸ i.isLt) k, frame⟩

/-- The shared tape is gathered by the runtime loop in width-plus-record work.
Every record word is read from its actual source and memory outside the tape
is preserved. -/
theorem gather_exec {w rows dst : ℕ} (mem : ℕ → ℕ) (source : Fin n → ℕ)
    (image : RowImage layout rows dst mem source)
    (hOne : Fits w 1) (hEnd : Fits w (dst + layout.extent)) :
    ∃ y, ExecWithin w code (initial rows n mem) y (7 * layout.extent + 13 * n + 2) ∧
      (∀ (i : Fin n) (k : Fin (layout.lengths i)),
        y.mem (destination layout dst i + k.val) = mem (source i + k.val)) ∧
      (∀ q, q < dst ∨ dst + layout.extent ≤ q → y.mem q = mem q) := by
  have gapped : GappedRowImage layout rows dst mem source layout.lengths :=
    ⟨image.before, image.sourceBefore, fun _ => le_rfl, image.sourceWord,
      image.destinationWord, image.widthWord⟩
  obtain ⟨y, run, read, frame⟩ :=
    gather_gapped_exec layout mem source layout.lengths gapped hOne hEnd
  refine ⟨y, run, read, fun q h => frame q (fun i => ?_)⟩
  rcases h with low | high
  · exact .inl (low.trans_le (Nat.le_add_right ..))
  have endAt := (layout.numberedSlice i).endpoint
  unfold destination
  omega

end Cslib.Circuits.Frontier.SixPartyLayout.NativeMotifInput.TerminalRecordGather
