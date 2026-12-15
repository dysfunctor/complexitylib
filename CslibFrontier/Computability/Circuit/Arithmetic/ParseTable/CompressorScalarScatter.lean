/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorScalarRows
public import CslibFrontier.Computability.WordRAM.SelectedFieldScatter
import CslibFrontier.Computability.WordRAM.RegisterFrame
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Native preparation of local scalar coordinate columns

The fixed sequence of column scans reads the admitted widths and actual payload
bits. Each scan keeps its own bit pointer. The columns occupy disjoint cells in
the same rectangle and can read the same untouched selector tape.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeScalarScatter

open Cslib.WordRAM

/-- The literal width source and first bit for a coordinate column. -/
structure Column where
  /-- The first bit of this concatenated coordinate family. -/
  payload : ℕ
  /-- The width of selector zero, optionally shared by all selectors. -/
  table : ℕ
  /-- Advance between width cells. -/
  stride : ℕ

/-- All columns use the same selector tape and write a single shared row-per-copy rectangle. -/
structure ColumnsLayout (extra : ℕ) where
  /-- The already packed numeric selectors. -/
  numbers : ℕ
  /-- The first writable coordinate cell. -/
  rows : ℕ
  /-- The literal source of each coordinate. -/
  columns : Fin (extra + 1) → Column

variable {extra : ℕ}

/-- The per-column view of the shared scatter layout. -/
@[expose] def scatterLayout (L : ColumnsLayout extra) (col : Fin (extra + 1)) :
    SelectedFieldScatter.Layout where
  selectors := L.numbers
  payload := (L.columns col).payload
  output := L.rows + col.val
  table := (L.columns col).table
  tableStride := (L.columns col).stride
  pitch := extra + 1

private abbrev bank (col : Fin (extra + 1)) (i : Fin 21) : Fin ((extra + 1) * 21) :=
  finProdFinEquiv (col, i)

private theorem bank_injective {extra : ℕ} (col : Fin (extra + 1)) : (bank col).Injective :=
  fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)

private theorem banks_ne {a b : Fin (extra + 1)} (h : a ≠ b) (i j : Fin 21) :
    bank a i ≠ bank b j :=
  fun he => h (congrArg Prod.fst (finProdFinEquiv.injective he))

private def run {extra : ℕ} (cols : List (Fin (extra + 1))) : Code .exact ((extra + 1) * 21) :=
  (cols.map fun col => SelectedFieldScatter.code.rename (bank col)).foldr Code.seq
    (let tmp : Fin ((extra + 1) * 21) := ⟨0, Nat.mul_pos (Nat.succ_pos _) (by decide)⟩
     .op (.copy tmp tmp))

/-- Execute the fixed number of coordinate scans. -/
def columnsCode (extra : ℕ) : Code .exact ((extra + 1) * 21) := run (List.finRange (extra + 1))

/-- The coordinate scans are independently initialized from their actual physical sources. -/
@[expose] def columnsInitial (L : ColumnsLayout extra) (count : ℕ) (mem : ℕ → ℕ) :
    Data ((extra + 1) * 21) :=
  ⟨fun r =>
    let ⟨col, j⟩ := (finProdFinEquiv (m := extra + 1) (n := 21)).symm r
    (SelectedFieldScatter.initial (scatterLayout L col) count mem).regs j, mem⟩

/-- The physical input image of one coordinate column. -/
structure ColumnImage {N u extra : ℕ} (L : ColumnsLayout extra) (cap : ℕ) (mem : ℕ → ℕ)
    (sel : Fin u → Fin N) (col : Fin (extra + 1)) where
  /-- Width by base-map selector. -/
  widths : Fin N → ℕ
  /-- The actual coordinate bits in each copy. -/
  fields : (i : Fin u) → BitString (widths (sel i))
  /-- Every selected coordinate fits the common bit budget. -/
  width_le : ∀ i, widths (sel i) ≤ cap
  /-- All width cells are read-only. -/
  table_before : ∀ i : Fin N, (L.columns col).table + i.val * (L.columns col).stride < L.rows
  /-- The last packed bit is read-only. -/
  payload_before : (L.columns col).payload +
    SelectedFieldScatter.bitOffset (widths ∘ sel) u ≤ L.rows
  /-- The physical width table agrees with the typed width function. -/
  table_read : ∀ i : Fin N,
    mem ((L.columns col).table + i.val * (L.columns col).stride) = widths i
  /-- The consecutive payload bits agree with the typed coordinate fields. -/
  payload_read : ∀ (i : Fin u) (j : Fin (widths (sel i))),
    mem ((L.columns col).payload + SelectedFieldScatter.bitOffset (widths ∘ sel) i.val + j.val) =
      (fields i j).toNat

private def cell (L : ColumnsLayout extra) (i : ℕ) (col : Fin (extra + 1)) : ℕ :=
  L.rows + col.val + i * (extra + 1)

private theorem cell_disjoint (L : ColumnsLayout extra) {a b : Fin (extra + 1)}
    (h : a ≠ b) (i j : ℕ) :
    cell L i a ≠ cell L j b := by
  intro he
  have ha := a.isLt
  have hb := b.isLt
  have he' : a.val + i * (extra + 1) = b.val + j * (extra + 1) := by
    dsimp only [cell] at he
    omega
  have hv := congrArg (fun x => x % (extra + 1)) he'
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact h (Fin.ext hv)

private theorem initial_bank (L : ColumnsLayout extra) (u : ℕ) (mem : ℕ → ℕ)
    (col : Fin (extra + 1)) :
    (columnsInitial L u mem).comap (bank col) =
      SelectedFieldScatter.initial (scatterLayout L col) u mem := by
  apply Data.ext
  · funext j
    simp only [columnsInitial, Data.comap_regs, bank, Equiv.symm_apply_apply]
  · rfl

/-- The shared scratch rectangle is filled by actual bit scans. Every outside
address is preserved, and no property of the original scratch contents is required. -/
theorem exec_columns {w N u cap : ℕ} (L : ColumnsLayout extra)
    (sel : Fin u → Fin N) (mem : ℕ → ℕ)
    (inputs : (col : Fin (extra + 1)) → ColumnImage L cap mem sel col)
    (hCap : cap ≤ w) (hTwo : Fits w 2)
    (hEnd : Fits w (L.rows + (extra + 1) + u * (extra + 1))) (hNumbers : L.numbers + u ≤ L.rows)
    (hSelectors : ∀ i : Fin u, mem (L.numbers + i.val) = (sel i).val) :
    ∃ y, ExecWithin w (columnsCode extra) (columnsInitial L u mem) y
        ((extra + 1) * (u * (11 * cap + 22) + 2) + 1) ∧
      (∀ (i : Fin u) (col : Fin (extra + 1)),
        y.mem (L.rows + i.val * (extra + 1) + col.val) =
          (BitString.equivFin _ ((inputs col).fields i)).val) ∧
      ∀ a, a < L.rows ∨ L.rows + u * (extra + 1) ≤ a → y.mem a = mem a := by
  let T := u * (11 * cap + 22) + 2
  have run_aux (cols : List (Fin (extra + 1))) (hn : cols.Nodup) (x : Data ((extra + 1) * 21))
      (hBank : ∀ col ∈ cols, x.comap (bank col) =
        SelectedFieldScatter.initial (scatterLayout L col) u x.mem)
      (hBefore : ∀ a < L.rows, x.mem a = mem a) :
      ∃ y, ExecWithin w (run cols) x y (T * cols.length + 1) ∧
        (∀ (i : Fin u) (col : Fin (extra + 1)), col ∈ cols →
          y.mem (cell L i.val col) = (BitString.equivFin _ ((inputs col).fields i)).val) ∧
        ∀ a, (∀ (i : Fin u) (col : Fin (extra + 1)), col ∈ cols → a ≠ cell L i.val col) →
          y.mem a = x.mem a := by
    induction cols generalizing x with
    | nil => exact ⟨x, ExecWithin.copy_self, by simp, fun _ _ => rfl⟩
    | cons col rest ih =>
      obtain ⟨hNot, hRest⟩ := List.nodup_cons.mp hn
      have hDistinct (c : Fin (extra + 1)) (hc : c ∈ rest) : col ≠ c :=
        fun he => hNot (by rwa [he])
      let C := inputs col
      have fit : Fits w ((scatterLayout L col).output + u * (scatterLayout L col).pitch) := by
        have := col.isLt
        exact hEnd.of_le (by dsimp only [scatterLayout]; omega)
      have nread (i : Fin u) : x.mem (L.numbers + i.val) = (sel i).val :=
        (hBefore _ (by have := i.isLt; omega)).trans (hSelectors i)
      have wread (i : Fin N) :
          x.mem ((L.columns col).table + i.val * (L.columns col).stride) = C.widths i :=
        (hBefore _ (C.table_before i)).trans (C.table_read i)
      have bread (i : Fin u) (j : Fin (C.widths (sel i))) :
          x.mem ((L.columns col).payload +
            SelectedFieldScatter.bitOffset (C.widths ∘ sel) i.val + j.val) =
            (C.fields i j).toNat := by
        exact (hBefore _ (by
          have h := SelectedFieldScatter.offset_add_width_le (C.widths ∘ sel) i
          have ht := C.payload_before
          have hj := j.isLt
          change j.val < (C.widths ∘ sel) i at hj
          omega)).trans (C.payload_read i j)
      obtain ⟨a, ha, hw, hf⟩ := SelectedFieldScatter.exec (scatterLayout L col) C.widths sel
        C.fields x.mem hTwo hCap C.width_le (Nat.succ_pos _)
        (fun i => (C.table_before i).trans_le (Nat.le_add_right ..))
        (hNumbers.trans (Nat.le_add_right ..)) (C.payload_before.trans (Nat.le_add_right ..))
        fit wread nread bread
      let z := a.extend (bank col) x
      have hz : ExecWithin w (SelectedFieldScatter.code.rename (bank col)) x z T :=
        ExecWithin.rename (bank_injective col) ((hBank col List.mem_cons_self).symm ▸ ha)
      have hView j (hj : j ∈ rest) : z.comap (bank j) =
          SelectedFieldScatter.initial (scatterLayout L j) u z.mem := by
        apply Data.ext
        · funext i
          rw [Data.comap_regs, Data.extend_regs_of_forall_ne a x _
            (fun l => banks_ne (hDistinct j hj) l i)]
          exact congrFun (congrArg Data.regs (hBank j (List.mem_cons_of_mem _ hj))) i
        · rfl
      have hPrefix a (hp : a < L.rows) : z.mem a = mem a := by
        have he : z.mem a = x.mem a := hf a (fun i => by dsimp only [scatterLayout]; omega)
        exact he.trans (hBefore _ hp)
      obtain ⟨y, hy, hTail, hFrame⟩ := ih hRest z hView hPrefix
      refine ⟨y, (hz.seq hy).mono (by simp only [List.length_cons, Nat.mul_succ]; omega), ?_, ?_⟩
      · intro i j h
        rcases List.mem_cons.mp h with rfl | h
        · rw [hFrame _ (fun l c hc => cell_disjoint L (hDistinct c hc) _ _)]
          exact hw i
        · exact hTail i j h
      · intro a xframe
        exact (hFrame a (fun i j hj => xframe i j (List.mem_cons_of_mem _ hj))).trans
          (hf a (fun i => xframe i col List.mem_cons_self))
  obtain ⟨y, hy, hw, hf⟩ := run_aux (List.finRange (extra + 1))
    (List.nodup_finRange (extra + 1)) (columnsInitial L u mem)
    (fun col _ => initial_bank L u mem col) (fun _ _ => rfl)
  have bound : T * (List.finRange (extra + 1)).length + 1 = (extra + 1) * T + 1 := by
    rw [List.length_finRange, Nat.mul_comm]
  refine ⟨y, bound ▸ hy, fun i j => ?_, fun a ha => hf a ?_⟩
  · simpa only [cell, Nat.add_right_comm] using hw i j (List.mem_finRange j)
  · intro i j _
    have rowEnd : i.val * (extra + 1) + (extra + 1) ≤ u * (extra + 1) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ i.isLt
    have hj := j.isLt
    dsimp only [cell]
    omega

/-- The six-party map has eight supply coordinates and one target coordinate. -/
abbrev Layout := ColumnsLayout 8

/-- The six-party coordinate scatter code. -/
def code : Code .exact 189 := columnsCode 8

/-- The six-party scatter register image. -/
@[expose] def initial (L : Layout) (count : ℕ) (mem : ℕ → ℕ) : Data 189 :=
  columnsInitial L count mem

/-- One physical column of the six-party map. -/
abbrev Image {N u : ℕ} (L : Layout) (cap : ℕ) (mem : ℕ → ℕ)
    (sel : Fin u → Fin N) (col : Fin 9) := ColumnImage L cap mem sel col

/-- The nine-column scratch rectangle is filled by actual bit scans. Every outside
address is preserved, and no property of the original scratch contents is required. -/
theorem exec {w N u cap : ℕ} (L : Layout) (sel : Fin u → Fin N) (mem : ℕ → ℕ)
    (inputs : (col : Fin 9) → Image L cap mem sel col) (hCap : cap ≤ w) (hTwo : Fits w 2)
    (hEnd : Fits w (L.rows + 9 + u * 9)) (hNumbers : L.numbers + u ≤ L.rows)
    (hSelectors : ∀ i : Fin u, mem (L.numbers + i.val) = (sel i).val) :
    ∃ y, ExecWithin w code (initial L u mem) y (9 * (u * (11 * cap + 22) + 2) + 1) ∧
      (∀ (i : Fin u) (col : Fin 9),
        y.mem (L.rows + i.val * 9 + col.val) = (BitString.equivFin _ ((inputs col).fields i)).val) ∧
      ∀ a, a < L.rows ∨ L.rows + u * 9 ≤ a → y.mem a = mem a :=
  exec_columns L sel mem inputs hCap hTwo hEnd hNumbers hSelectors

end Cslib.Circuits.Frontier.SixPartyLayout.NativeScalarScatter

end
