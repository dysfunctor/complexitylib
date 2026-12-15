/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorScalarRows
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CompressorMapDegree

/-!
# Native scalar numbers for the selected refresh copy

At a fixed port, the selector and each incident tie or supply argument have
one ordered numeric coordinate. The dense radix key distinguishes every
entry of the actual base table and resolves to its global scalar number.
-/

public section

namespace Cslib.RotationMap.NativeRefreshScalar

open Cslib.WordRAM PartyTensor Cslib.Circuits.Frontier.SixPartyLayout
open Cslib.Circuits.Frontier.PortRefresh

variable {V D K : Type}
  {G : RotationMap V D} {base : RefreshTie V → ℕ}
  (S : RefreshTable G base K) (v : V)

/-- The local tie end has its own ordered field, including both ends of a tie loop. -/
abbrev TieEnd := (e : RefreshTie V) × {j : Fin 2 // ![tieSrc e, tieDst e] j = v}

/-- Base-table coordinates read by one refresh port. -/
abbrev Coordinate := TieEnd v ⊕ G.PortArcs v

/-- One base entry at the fixed physical port of the row. -/
structure Entry where
  /-- Selected term of the actual fixed base table. -/
  term : Fin S.count
  /-- Demand bits at the precise tie ends of this port. -/
  demand : WireEnds tieSrc tieDst base v
  /-- Supply bits on the exact incident expander arcs. -/
  supply : (e : G.PortArcs v) → BitString (S.width term e.val)

/-- The same entry as a selected symbolic refresh parameter. -/
@[expose] def Entry.parameter {S : RefreshTable G base K} {v : V}
    (e : Entry S v) : S.PortParameter :=
  ⟨e.term, v, e.demand, e.supply⟩

/-- The fixed native encoding of each actual coordinate at this port. -/
structure Shape (columns : ℕ) where
  /-- All tie and supply widths fit this number of bits. -/
  bits : ℕ
  /-- The bijection used when writing the coordinate rows. -/
  order : Fin columns ≃ Coordinate (G := G) v
  /-- Every tie starts with a constant base width. -/
  tie_fits : ∀ e, base e ≤ bits
  /-- Every selected supply width fits this radix. -/
  arc_fits : ∀ i e, S.width i e ≤ bits

variable {columns : ℕ} (shape : Shape S v columns)

private def digit {width bits : ℕ} (fits : width ≤ bits) (word : BitString width) :
    Fin (2 ^ bits) :=
  ⟨(BitString.equivFin width word).val, (BitString.equivFin width word).isLt.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) fits)⟩

/-- Read the actual selected digit for each literal incident coordinate. -/
def digits (e : Entry S v) (j : Fin columns) : Fin (2 ^ shape.bits) :=
  match shape.order j with
  | .inl ⟨a, side⟩ => digit (shape.tie_fits a) (e.demand a side)
  | .inr arc => digit (shape.arc_fits e.term arc.val) (e.supply arc)

/-- Each tie field occupies its designated coordinate. -/
theorem tieDigit (e : Entry S v) (a : TieEnd v) :
    (digits S v shape e (shape.order.symm (.inl a))).val =
      (BitString.equivFin _ (e.demand a.1 a.2)).val := by
  unfold digits
  rw [shape.order.apply_symm_apply]
  rfl

/-- Each incident expander field occupies its designated coordinate. -/
theorem arcDigit (e : Entry S v) (a : G.PortArcs v) :
    (digits S v shape e (shape.order.symm (.inr a))).val =
      (BitString.equivFin _ (e.supply a)).val := by
  unfold digits
  rw [shape.order.apply_symm_apply]
  rfl

/-- All possible rectangular key slots for this fixed port table. -/
@[expose] def slots : ℕ := S.count * (2 ^ shape.bits) ^ columns

/-- The selected term followed by the uniform-radix digits in their physical order. -/
@[expose] def key (e : Entry S v) : Fin (slots S v shape) :=
  finProdFinEquiv (e.term, finFunctionFinEquiv (digits S v shape e))

/-- Different true base entries of this port have distinct physical table slots. -/
theorem key_injective : (key S v shape).Injective := by
  rintro ⟨i, x, y⟩ ⟨j, x', y'⟩ h
  have both := finProdFinEquiv.injective h
  have selector : i = j := congrArg Prod.fst both
  subst j
  have digit_eq : digits S v shape ⟨i, x, y⟩ = digits S v shape ⟨i, x', y'⟩ :=
    finFunctionFinEquiv.injective (congrArg Prod.snd both)
  have demand : x = x' := by
    funext a side
    have value := congrArg Fin.val (congrFun digit_eq (shape.order.symm (.inl ⟨a, side⟩)))
    rw [tieDigit, tieDigit] at value
    exact (BitString.equivFin _).injective (Fin.ext value)
  have supply : y = y' := by
    funext e
    have value := congrArg Fin.val (congrFun digit_eq (shape.order.symm (.inr e)))
    rw [arcDigit, arcDigit] at value
    exact (BitString.equivFin _).injective (Fin.ext value)
  subst x'
  subst y'
  rfl

variable {k : ℕ} (number : S.PortParameter → Fin k)

/-- The physical lookup table of this port in the common scalar numbering. -/
noncomputable def tableWord (slot : Fin (slots S v shape)) : ℕ :=
  open scoped Classical in
  if h : ∃ e, key S v shape e = slot then (number (Classical.choose h).parameter).val else 0

/-- Every valid entry reads its original selected global coordinate. -/
theorem tableWord_key (e : Entry S v) :
    tableWord S v shape number (key S v shape e) = (number e.parameter).val := by
  classical
  have exists_entry : ∃ e', key S v shape e' = key S v shape e := ⟨e, rfl⟩
  rw [tableWord, dite_eq_left exists_entry,
    key_injective S v shape (Classical.choose_spec exists_entry)]

/-- Resolve the selected refresh entry using the same four-instruction native scalar lookup. -/
theorem exec_key {w : ℕ} (e : Entry S v) (table counters dst : ℕ) (mem : ℕ → ℕ)
    (hTable : Fits w (table + slots S v shape)) (hCounters : Fits w (counters + k))
    (hRead : ∀ slot : Fin (slots S v shape),
      mem (table + slot.val) = tableWord S v shape number slot) :
    ∃ y, ExecWithin w NativeScalar.code (NativeScalar.initial table (key S v shape e).val
        counters dst mem) y 4 ∧
      y.mem = Function.update mem dst (counters + (number e.parameter).val) :=
  NativeScalar.exec_slot (key S v shape e) (number e.parameter) table counters dst mem
    hTable hCounters ((hRead _).trans (tableWord_key S v shape number e))

/-- Pack the physical refresh digits and emit exactly their genuine global counter address. -/
theorem exec_digits {w : ℕ} (e : Entry S v) (baseAddr table counters dst : ℕ) (mem : ℕ → ℕ)
    (hCoords : Fits w (baseAddr + columns)) (hTable : Fits w (table + slots S v shape))
    (hCounters : Fits w (counters + k))
    (hRead : ∀ i : Fin columns, mem (baseAddr + i.val) = (digits S v shape e i).val)
    (hTableRead : ∀ slot : Fin (slots S v shape),
      mem (table + slot.val) = tableWord S v shape number slot) :
    ∃ y, ExecWithin w NativeScalar.digitsCode (NativeScalar.numericDigitsCount columns
        (2 ^ shape.bits) e.term.val baseAddr table counters dst mem) y (7 * columns + 7) ∧
      y.mem = Function.update mem dst (counters + (number e.parameter).val) := by
  have lookup : mem (table + (key S v shape e).val) = (number e.parameter).val :=
    (hTableRead _).trans (tableWord_key S v shape number e)
  exact NativeScalar.exec_numbered_digits e.term (digits S v shape e) (number e.parameter)
    baseAddr table counters dst mem (Nat.pow_pos (by decide : 0 < 2))
    hCoords hTable hCounters hRead lookup

end Cslib.RotationMap.NativeRefreshScalar
