/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.SelectedFieldScatter
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.StrideOmega

/-!
# Scatter selected bit fields into several interleaved columns

`SelectedFieldScatter` fills one strided output column. Here `k` such scans run one after the
other, each in its own bank of 21 registers, and fill a rectangle with one row of `k` cells per
selector. All columns read the same selector tape, while each column has its own width table and
its own concatenated bit payload, read with its own bit pointer. The columns write disjoint
cells, so every address outside the rectangle keeps its value and no property of the original
rectangle contents is needed.

## Main definitions

* `SelectedFieldColumns.Column` and `SelectedFieldColumns.Layout`: the width table and payload of
  one column, and the selector tape, the output rectangle and the columns.
* `SelectedFieldColumns.code` and `SelectedFieldColumns.initial`: the column scans and their start
  state.
* `SelectedFieldColumns.Image`: the memory contents that one column reads.

## Main results

* `SelectedFieldColumns.exec`: the scans write the selected field of every column into its cell
  of the rectangle within `k * (u * (11 * cap + 22) + 2)` instructions, and leave all other memory
  unchanged.
-/

public section

namespace Cslib.WordRAM.SelectedFieldColumns

/-- The width table and the payload of one column. -/
structure Column where
  /-- The first bit of the concatenated fields of this column. -/
  payload : ℕ
  /-- The width-table cell of selector zero. -/
  table : ℕ
  /-- The distance between consecutive width-table cells, possibly zero. -/
  tableStride : ℕ

/-- `k` columns read one selector tape and fill one rectangle, which starts at `rows` and has one
row of `k` cells per selector. -/
structure Layout (k : ℕ) where
  /-- The first cell of the selector tape. -/
  selectors : ℕ
  /-- The first cell of the output rectangle. -/
  rows : ℕ
  /-- The width table and payload of each column. -/
  columns : Fin k → Column

variable {k : ℕ}

/-- Column `col` as a single-column scan that writes every `k`-th cell of the rectangle. -/
private def columnLayout (L : Layout k) (col : Fin k) : SelectedFieldScatter.Layout where
  selectors := L.selectors
  payload := (L.columns col).payload
  output := L.rows + col.val
  table := (L.columns col).table
  tableStride := (L.columns col).tableStride
  pitch := k

private abbrev bank (col : Fin k) (i : Fin 21) : Fin (k * 21) :=
  finProdFinEquiv (col, i)

private theorem bank_injective (col : Fin k) : (bank col).Injective :=
  finProdFinEquiv.injective.comp (Prod.mk_right_injective col)

private theorem banks_ne {a b : Fin k} (h : a ≠ b) (i j : Fin 21) : bank a i ≠ bank b j :=
  fun he => h (congrArg Prod.fst (finProdFinEquiv.injective he))

private def run (cols : List (Fin k)) : Code .exact (k * 21) :=
  (cols.map fun col => SelectedFieldScatter.code.rename (bank col)).foldr Code.seq .skip

/-- Run the scan of each column in turn, each in its own bank of 21 registers. -/
def code (k : ℕ) : Code .exact (k * 21) := run (List.finRange k)

/-- The start state: the bank of each column holds the start registers of its scan. -/
@[expose] def initial (L : Layout k) (count : ℕ) (mem : ℕ → ℕ) : Data (k * 21) :=
  ⟨fun r =>
    let ⟨col, j⟩ := (finProdFinEquiv (m := k) (n := 21)).symm r
    (SelectedFieldScatter.initial
      { selectors := L.selectors, payload := (L.columns col).payload, output := L.rows + col.val,
        table := (L.columns col).table, tableStride := (L.columns col).tableStride, pitch := k }
      count mem).regs j, mem⟩

/-- The memory contents that column `col` reads: a width table indexed by selector and, for each
copy `i`, the bits of its field, of the width of its selector `sel i`, all below the rectangle. -/
structure Image {N u : ℕ} (L : Layout k) (cap : ℕ) (mem : ℕ → ℕ) (sel : Fin u → Fin N)
    (col : Fin k) where
  /-- The field width of each selector. -/
  widths : Fin N → ℕ
  /-- The field of each copy. -/
  fields : (i : Fin u) → BitString (widths (sel i))
  /-- Every selected field fits the common bit budget. -/
  width_le : ∀ i, widths (sel i) ≤ cap
  /-- The width table lies below the rectangle. -/
  table_before : ∀ i : Fin N, (L.columns col).table + i.val * (L.columns col).tableStride < L.rows
  /-- The payload lies below the rectangle. -/
  payload_before : (L.columns col).payload +
    SelectedFieldScatter.bitOffset (widths ∘ sel) u ≤ L.rows
  /-- The width table in memory holds `widths`. -/
  table_read : ∀ i : Fin N,
    mem ((L.columns col).table + i.val * (L.columns col).tableStride) = widths i
  /-- The payload in memory holds the fields one after the other. -/
  payload_read : ∀ (i : Fin u) (j : Fin (widths (sel i))),
    mem ((L.columns col).payload + SelectedFieldScatter.bitOffset (widths ∘ sel) i.val + j.val) =
      (fields i j).toNat

private def cell (L : Layout k) (i : ℕ) (col : Fin k) : ℕ :=
  L.rows + col.val + i * k

private theorem cell_disjoint (L : Layout k) {a b : Fin k} (h : a ≠ b) (i j : ℕ) :
    cell L i a ≠ cell L j b := by
  intro he
  have ha := a.isLt
  have hb := b.isLt
  refine h (Fin.ext ?_)
  dsimp only [cell] at he
  stride_omega

private theorem initial_bank (L : Layout k) (u : ℕ) (mem : ℕ → ℕ) (col : Fin k) :
    (initial L u mem).comap (bank col) =
      SelectedFieldScatter.initial (columnLayout L col) u mem := by
  apply Data.ext
  · funext j
    simp only [initial, Data.comap_regs, bank, Equiv.symm_apply_apply]
    rfl
  · rfl

section Run

variable {w N u cap : ℕ} (L : Layout k) (sel : Fin u → Fin N) (mem : ℕ → ℕ)
  (inputs : (col : Fin k) → Image L cap mem sel col) (hCap : cap ≤ w) (hTwo : Fits w 2)
  (hEnd : Fits w (L.rows + k + u * k)) (hNumbers : L.selectors + u ≤ L.rows)
  (hSelectors : ∀ i : Fin u, mem (L.selectors + i.val) = (sel i).val)
include hCap hTwo hEnd hNumbers hSelectors

/-- The scan of one column, run in its bank, writes the cells of that column and leaves the other
banks and all other memory unchanged. -/
private theorem exec_column (col : Fin k) (x : Data (k * 21))
    (hBank : x.comap (bank col) = SelectedFieldScatter.initial (columnLayout L col) u x.mem)
    (hBefore : ∀ a < L.rows, x.mem a = mem a) :
    ∃ y, ExecWithin w (SelectedFieldScatter.code.rename (bank col)) x y
        (u * (11 * cap + 22) + 2) ∧
      (∀ r, (∀ j, bank col j ≠ r) → y.regs r = x.regs r) ∧
      (∀ i : Fin u, y.mem (cell L i.val col) = (BitString.equivFin _ ((inputs col).fields i)).val) ∧
      ∀ a, (∀ i : Fin u, a ≠ cell L i.val col) → y.mem a = x.mem a := by
  let C := inputs col
  have fit : Fits w (L.rows + col.val + u * k) := by fits [col.isLt]
  have nread (i : Fin u) : x.mem (L.selectors + i.val) = (sel i).val :=
    (hBefore _ (by omega)).trans (hSelectors i)
  have bread (i : Fin u) (j : Fin (C.widths (sel i))) :
      x.mem ((L.columns col).payload +
        SelectedFieldScatter.bitOffset (C.widths ∘ sel) i.val + j.val) = (C.fields i j).toNat := by
    have := SelectedFieldScatter.offset_add_width_le (C.widths ∘ sel) i
    have : j.val < (C.widths ∘ sel) i := j.isLt
    have := C.payload_before
    exact (hBefore _ (by omega)).trans (C.payload_read i j)
  obtain ⟨a, ha, hw, hf⟩ := SelectedFieldScatter.exec (columnLayout L col) C.widths sel
    C.fields x.mem hTwo hCap C.width_le col.pos
    (fun i => (C.table_before i).trans_le (Nat.le_add_right ..))
    (hNumbers.trans (Nat.le_add_right ..)) (C.payload_before.trans (Nat.le_add_right ..)) fit
    (fun i => (hBefore _ (C.table_before i)).trans (C.table_read i))
    nread bread
  exact ⟨a.extend (bank col) x, ExecWithin.rename (bank_injective col) (hBank.symm ▸ ha),
    fun r hr => Data.extend_regs_of_forall_ne a x r hr, hw, hf⟩

/-- The scans of a list of distinct columns, run in turn. -/
private theorem exec_run (cols : List (Fin k)) (hn : cols.Nodup) (x : Data (k * 21))
    (hBank : ∀ col ∈ cols,
      x.comap (bank col) = SelectedFieldScatter.initial (columnLayout L col) u x.mem)
    (hBefore : ∀ a < L.rows, x.mem a = mem a) :
    ∃ y, ExecWithin w (run cols) x y (cols.length * (u * (11 * cap + 22) + 2)) ∧
      (∀ (i : Fin u) (col : Fin k), col ∈ cols →
        y.mem (cell L i.val col) = (BitString.equivFin _ ((inputs col).fields i)).val) ∧
      ∀ a, (∀ (i : Fin u) (col : Fin k), col ∈ cols → a ≠ cell L i.val col) →
        y.mem a = x.mem a := by
  induction cols generalizing x with
  | nil => exact ⟨x, ⟨0, Nat.zero_le _, .skip⟩, by simp, fun _ _ => rfl⟩
  | cons col rest ih =>
    obtain ⟨hNot, hRest⟩ := List.nodup_cons.mp hn
    have hDistinct (c : Fin k) (hc : c ∈ rest) : col ≠ c := fun he => hNot (he ▸ hc)
    obtain ⟨z, hz, hRegs, hw, hf⟩ := exec_column L sel mem inputs hCap hTwo hEnd hNumbers
      hSelectors col x (hBank col List.mem_cons_self) hBefore
    have hView (c : Fin k) (hc : c ∈ rest) :
        z.comap (bank c) = SelectedFieldScatter.initial (columnLayout L c) u z.mem := by
      apply Data.ext
      · funext i
        rw [Data.comap_regs, hRegs _ (fun l => banks_ne (hDistinct c hc) l i)]
        exact congrFun (congrArg Data.regs (hBank c (List.mem_cons_of_mem _ hc))) i
      · rfl
    have hPrefix (a : ℕ) (ha : a < L.rows) : z.mem a = mem a :=
      (hf a fun _ => (ha.trans_le (Nat.le_add_right_of_le (Nat.le_add_right ..))).ne).trans
        (hBefore a ha)
    obtain ⟨y, hy, hTail, hFrame⟩ := ih hRest z hView hPrefix
    refine ⟨y, (hz.seq hy).mono (le_of_eq ?_), fun i c h => ?_, fun a ha => ?_⟩
    · rw [List.length_cons, Nat.add_one_mul rest.length]
      exact Nat.add_comm _ _
    · rcases List.mem_cons.mp h with rfl | h
      · rw [hFrame _ (fun l c' hc => cell_disjoint L (hDistinct c' hc) _ _)]
        exact hw i
      · exact hTail i c h
    · exact (hFrame a (fun i c hc => ha i c (List.mem_cons_of_mem _ hc))).trans
        (hf a (fun i => ha i col List.mem_cons_self))

/-- The scans fill the rectangle: the cell of copy `i` in column `col` holds the field of copy `i`
in that column. Every address outside the rectangle keeps its value, and no property of the
original rectangle contents is needed. -/
theorem exec :
    ∃ y, ExecWithin w (code k) (initial L u mem) y (k * (u * (11 * cap + 22) + 2)) ∧
      (∀ (i : Fin u) (col : Fin k),
        y.mem (L.rows + i.val * k + col.val) = (BitString.equivFin _ ((inputs col).fields i)).val) ∧
      ∀ a, a < L.rows ∨ L.rows + u * k ≤ a → y.mem a = mem a := by
  obtain ⟨y, hy, hw, hf⟩ := exec_run L sel mem inputs hCap hTwo hEnd hNumbers hSelectors
    (List.finRange k) (List.nodup_finRange k) (initial L u mem)
    (fun col _ => initial_bank L u mem col) (fun _ _ => rfl)
  rw [List.length_finRange] at hy
  refine ⟨y, hy, fun i col => ?_, fun a ha => hf a fun i col _ => ?_⟩
  · simpa only [cell, Nat.add_right_comm] using hw i col (List.mem_finRange col)
  · have hc := col.isLt
    dsimp only [cell]
    stride_omega

end Run

end Cslib.WordRAM.SelectedFieldColumns

end
