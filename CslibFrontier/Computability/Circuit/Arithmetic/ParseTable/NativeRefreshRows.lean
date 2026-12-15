/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshScalarKey
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorScalarScatter
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Native extraction of the scalar numbers of the admitted refresh copies

Each argument column is scanned from the caller's unchanged tape. The
selected widths separate its copy fields. The native row loop resolves
those genuine digits and writes the shared counter address for each copy.
-/

public section

namespace Cslib.RotationMap.NativeRefreshScalar

open Cslib.WordRAM Cslib.Circuits.Frontier.SixPartyLayout

/-- The physical digit columns and output addresses of a refresh extraction job. -/
structure RowsLayout (extra : ℕ) where
  /-- The actual source and width table of every digit column. -/
  scatter : NativeScalarScatter.ColumnsLayout extra
  /-- First output cell for the resolved global scalar addresses. -/
  output : ℕ
  /-- Base of the dense lookup for this fixed table and port. -/
  table : ℕ
  /-- The base of the global scalar count bank. -/
  counters : ℕ

/-- Both passes agree on the numeric selectors and the coordinate rows. -/
@[expose] def RowsLayout.lookup {extra : ℕ} (L : RowsLayout extra) : NativeScalarRows.Layout :=
  ⟨L.scatter.numbers, L.scatter.rows, L.output, L.table, L.counters⟩

private abbrev scatterBank {extra : ℕ} : Fin ((extra + 1) * 21) → Fin ((extra + 1) * 21 + 26) :=
  Fin.castAdd 26

private abbrev lookupBank {extra : ℕ} : Fin 26 → Fin ((extra + 1) * 21 + 26) :=
  Fin.natAdd ((extra + 1) * 21)

/-- The native coordinate scatter followed by the scalar lookup pass. -/
def rowsCode (extra : ℕ) : Code .exact ((extra + 1) * 21 + 26) :=
  .seq ((NativeScalarScatter.columnsCode extra).rename scatterBank)
    (NativeScalarRows.code.rename lookupBank)

/-- Initialize both native passes from the selected row's numeric dimensions and addresses. -/
@[expose] def rowsInitial {extra : ℕ} (L : RowsLayout extra) (u bits : ℕ) (mem : ℕ → ℕ) :
    Data ((extra + 1) * 21 + 26) :=
  ⟨fun j => Fin.addCases (NativeScalarScatter.columnsInitial L.scatter u mem).regs
    (NativeScalarRows.initialColumns L.lookup u (2 ^ bits) (extra + 1) 1 0 mem).regs j, mem⟩

/-- Charge each scanned coordinate bit and each scalar lookup in the two native passes. -/
def rowsTicks (columns u bits : ℕ) : ℕ :=
  (columns * (u * (11 * bits + 22) + 2) + 1) + ((7 * columns + 29) * u + 2)

variable {V D K : Type} {G : RotationMap V D} {base : RefreshTie V → ℕ}
  (S : RefreshTable G base K) (v : V)

/-- Scan the exact digit arguments of each selected map and resolve its global address.
All original input cells and cells outside the digit and output allocations keep their values. -/
theorem rows_exec {w u k extra : ℕ} (L : RowsLayout extra) (shape : Shape S v (extra + 1))
    (number : S.PortParameter → Fin k) (entry : Fin u → Entry S v) (mem : ℕ → ℕ)
    (inputs : ∀ j : Fin (extra + 1), NativeScalarScatter.ColumnImage L.scatter shape.bits mem
      (fun i => (entry i).term) j)
    (hDigits : ∀ (i : Fin u) (j : Fin (extra + 1)),
      (BitString.equivFin _ ((inputs j).fields i)).val = (digits S v shape (entry i) j).val)
    (hCap : shape.bits ≤ w) (hTwo : Fits w 2)
    (hEnd : Fits w (L.scatter.rows + (extra + 1) + u * (extra + 1)))
    (hNumbers : L.scatter.numbers + u ≤ L.scatter.rows)
    (hTable : L.table + slots S v shape ≤ L.scatter.rows)
    (hRows : L.scatter.rows + u * (extra + 1) ≤ L.output)
    (hOutput : Fits w (L.output + u)) (hCounters : Fits w (L.counters + k))
    (hSelectors : ∀ i : Fin u, mem (L.scatter.numbers + i.val) = (entry i).term.val)
    (hTableRead : ∀ i : Fin (slots S v shape),
      mem (L.table + i.val) = tableWord S v shape number i) :
    ∃ y, ExecWithin w (rowsCode extra) (rowsInitial L u shape.bits mem) y
        (rowsTicks (extra + 1) u shape.bits) ∧
      (∀ i : Fin u, y.mem (L.output + i.val) = L.counters + (number (entry i).parameter).val) ∧
      ∀ a, a < L.scatter.rows ∨ L.output + u ≤ a → y.mem a = mem a := by
  let x := rowsInitial L u shape.bits mem
  let left := Fin.castAdd_injective ((extra + 1) * 21) 26
  let right := Fin.natAdd_injective 26 ((extra + 1) * 21)
  have firstView : x.comap scatterBank = NativeScalarScatter.columnsInitial L.scatter u mem := by
    apply Data.ext
    · funext j
      simp only [x, rowsInitial, Data.comap_regs, Fin.addCases_left]
    · rfl
  obtain ⟨a, scatter, hCells, firstFrame⟩ := NativeScalarScatter.exec_columns L.scatter
    (fun i => (entry i).term) mem inputs hCap hTwo hEnd hNumbers hSelectors
  let z := a.extend scatterBank x
  have hFirst := ExecWithin.rename left (firstView.symm ▸ scatter)
  have secondView : z.comap lookupBank = NativeScalarRows.initialColumns L.lookup u
      (2 ^ shape.bits) (extra + 1) 1 0 z.mem := by
    apply Data.ext
    · funext j
      rw [Data.comap_regs, Data.extend_regs_of_forall_ne a x _ (fun i same => by
        have he : i.val = (extra + 1) * 21 + j.val := congrArg Fin.val same
        have hi := i.isLt
        omega)]
      simp only [x, rowsInitial, lookupBank, Fin.addCases_right]
      rfl
    · rfl
  have hRead (i : Fin u) (j : Fin (extra + 1)) :
      z.mem (L.scatter.rows + i.val * (extra + 1) + j.val) = (digits S v shape (entry i) j).val :=
    (hCells i j).trans (hDigits i j)
  have numeric (i : Fin u) : z.mem (L.scatter.numbers + i.val) = (entry i).term.val :=
    (firstFrame _ (Or.inl (by have := i.isLt; omega))).trans (hSelectors i)
  have tableCell (i : Fin u) : z.mem (L.table + (key S v shape (entry i)).val) =
      (number (entry i).parameter).val := by
    have hSlot := (key S v shape (entry i)).isLt
    exact (firstFrame _ (Or.inl (by omega))).trans
      ((hTableRead _).trans (tableWord_key S v shape number (entry i)))
  obtain ⟨b, lookup, hEntries, secondFrame⟩ := NativeScalarRows.exec_columns L.lookup 1 0
    (fun i => (entry i).term.val) (fun i => (entry i).term) (fun i => digits S v shape (entry i))
    (fun i => number (entry i).parameter) z.mem (Nat.pow_pos (by decide : 0 < 2))
    (fun _ => by simp only [one_mul, Nat.add_zero])
    (hNumbers.trans ((Nat.le_add_right ..).trans hRows)) hRows
    (hTable.trans ((Nat.le_add_right ..).trans hRows)) hOutput hCounters numeric hRead tableCell
  let y := b.extend lookupBank z
  have hSecond := ExecWithin.rename right (secondView.symm ▸ lookup)
  refine ⟨y, hFirst.seq hSecond, hEntries, ?_⟩
  intro a ha
  have hLower : L.scatter.rows ≤ L.output := (Nat.le_add_right ..).trans hRows
  exact (secondFrame a (ha.imp (fun h => h.trans_le hLower) id)).trans
    (firstFrame a (ha.imp id (fun h => hRows.trans ((Nat.le_add_right ..).trans h))))

end Cslib.RotationMap.NativeRefreshScalar
