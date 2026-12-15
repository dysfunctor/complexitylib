/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshRows
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRefreshCopyEntries
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorPayloadRead

/-!
# The concrete bit streams of a refresh lookup row

The native column scanner uses the actual padded tie words and incident
payloads. These fields give precisely the digits of the same admitted copy
entries evaluated by the physical refresh network.
-/

public section

namespace Cslib.RotationMap.NativeRefreshScalar

open PartyTensor Cslib.Circuits.Frontier.SixPartyLayout Cslib.Circuits.Frontier.PortRefresh
open Cslib.WordRAM Finset

variable {V D K : Type} {G : RotationMap V D} {base : RefreshTie V → ℕ}
  (S : RefreshTable G base K) (v : V) {u s extra columnCount : ℕ}
  (L : RowsLayout extra) (shape : Shape S v (extra + 1))
  (old : RefreshTie V → ℕ)
  (payload : V × D → ℕ) (seq : Sequences (u := u) S.width payload)
  (demand : WireEnds tieSrc tieDst old v)
  (bits : (e : G.PortArcs v) → BitString (u * s + payload e.val)) (mem : ℕ → ℕ)

/-- Physical locations of the arc width table and source bits after gathering and padding. -/
structure CopySources where
  /-- One fixed width cell per dense tie end. -/
  tieWidths : TieEnd v → ℕ
  /-- The padded field of each tie end, before its copy slices. -/
  tieBits : TieEnd v → ℕ
  /-- Literal base address of an incident selector and payload word. -/
  arcBits : G.PortArcs v → ℕ
  /-- The row-major base-width table used by native refresh admission. -/
  widths : ℕ
  /-- The public numbering of all physical arc widths. -/
  arcOrder : Fin columnCount ≃ V × D

variable (source : CopySources (G := G) (columnCount := columnCount) v)

/-- Each native column reads exactly its prescribed tie word or selected-width arc stream. -/
structure CopySources.Image : Prop where
  /-- Tie columns read a fixed-width stride-zero table with the padded bit source. -/
  tie_layout : ∀ a, L.scatter.columns (shape.order.symm (.inl a)) =
    ⟨source.tieBits a, source.tieWidths a, 0⟩
  /-- Supply columns read their actual payload after the fixed header and the shared width table. -/
  arc_layout : ∀ e, L.scatter.columns (shape.order.symm (.inr e)) =
    ⟨source.arcBits e + u * s, source.widths + (source.arcOrder.symm e.val).val, columnCount⟩
  /-- Fixed tie widths are read-only. -/
  tie_width_before : ∀ a, source.tieWidths a < L.scatter.rows
  /-- The padded tie words are read-only. -/
  tie_bits_before : ∀ a : TieEnd v,
    source.tieBits a + (∑ _ : Fin u, base a.1) ≤ L.scatter.rows
  /-- The entire base-width table is read-only. -/
  widths_before : source.widths + columnCount * S.count ≤ L.scatter.rows
  /-- Every incident payload is read-only. -/
  arc_bits_before : ∀ e, source.arcBits e + (u * s + payload e.val) ≤ L.scatter.rows
  /-- Each literal tie width equals its base-copy width. -/
  tie_width : ∀ a : TieEnd v, mem (source.tieWidths a) = base a.1
  /-- The padded field holds the actual original tie end followed by zeroes. -/
  tie_bits : ∀ (a : TieEnd v) (j : Fin (∑ _ : Fin u, base a.1)),
    mem (source.tieBits a + j.val) = (BitString.zeroExtend (demand a.1 a.2) j).toNat
  /-- The width table holds the original base widths. -/
  width_read : ∀ (k : Fin S.count) (j : Fin columnCount),
    mem (source.widths + columnCount * k.val + j.val) = S.width k (source.arcOrder j)
  /-- The incident field is the exact gathered selector and payload word. -/
  arc_bits : ∀ (e : G.PortArcs v) (j : Fin (u * s + payload e.val)),
    mem (source.arcBits e + j.val) = (bits e j).toNat

/-- The complete literal argument image lies before the numeric selector scratch. -/
structure CopySources.Before (limit : ℕ) : Prop where
  /-- The fixed widths of the padded tie ends are protected. -/
  tie_widths : ∀ a, source.tieWidths a < limit
  /-- Every padded tie word is protected. -/
  tie_words : ∀ a : TieEnd v, source.tieBits a + (∑ _ : Fin u, base a.1) ≤ limit
  /-- All selectors' declared widths are protected. -/
  width_table : source.widths + columnCount * S.count ≤ limit
  /-- The incident headers and payloads are protected. -/
  arc_words : ∀ e, source.arcBits e + (u * s + payload e.val) ≤ limit

/-- The actual source image survives a native stage that writes only after its protected prefix. -/
theorem CopySources.Image.transport
    (image : CopySources.Image S v L shape old payload demand bits mem source)
    {limit : ℕ} (before : CopySources.Before S v payload source (u := u) (s := s) limit)
    {m : ℕ → ℕ} (same : ∀ a < limit, m a = mem a) :
    CopySources.Image S v L shape old payload demand bits m source where
  tie_layout := image.tie_layout
  arc_layout := image.arc_layout
  tie_width_before := image.tie_width_before
  tie_bits_before := image.tie_bits_before
  widths_before := image.widths_before
  arc_bits_before := image.arc_bits_before
  tie_width a := (same _ (before.tie_widths a)).trans (image.tie_width a)
  tie_bits a j :=
    (same _ (by have := before.tie_words a; have := j.isLt; omega)).trans (image.tie_bits a j)
  width_read k j := by
    have row : columnCount * k.val + columnCount ≤ columnCount * S.count := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left columnCount k.isLt
    have real := j.isLt
    have table := before.width_table
    exact (same _ (by omega)).trans (image.width_read k j)
  arc_bits e j :=
    (same _ (by have := before.arc_words e; have := j.isLt; omega)).trans (image.arc_bits e j)

/-- The native digit scans read the literal fields of the exact prepared copy. -/
theorem copyColumns (image : CopySources.Image S v L shape old payload demand bits mem source)
    (j : Fin (extra + 1)) :
    ∃ read : NativeScalarScatter.ColumnImage L.scatter shape.bits mem seq.val j,
      ∀ i, (BitString.equivFin _ (read.fields i)).val =
        (digits S v shape (copyEntry S v old payload seq demand bits i) j).val := by
  let entry := copyEntry S v old payload seq demand bits
  obtain ⟨a | e, rfl⟩ := shape.order.symm.surjective j
  · refine ⟨⟨fun _ => base a.1, fun i => (entry i).demand a.1 a.2,
      fun _ => shape.tie_fits a.1, ?_, ?_, ?_, ?_⟩, fun i => (tieDigit S v shape (entry i) a).symm⟩
    · intro k
      rw [image.tie_layout, Nat.mul_zero, Nat.add_zero]
      exact image.tie_width_before a
    · rw [image.tie_layout, SelectedFieldScatter.offset_end]
      exact image.tie_bits_before a
    · intro k
      rw [image.tie_layout, Nat.mul_zero, Nat.add_zero]
      exact image.tie_width a
    · intro i q
      rw [image.tie_layout, SelectedFieldScatter.offset_eq]
      rw [Nat.add_assoc]
      have read := image.tie_bits a (finSigmaFinEquiv (n := fun _ : Fin u => base a.1) ⟨i, q⟩)
      rw [finSigmaFinEquiv_apply] at read
      exact read
  · refine ⟨⟨fun k => S.width k e.val, fun i => (entry i).supply e,
      fun i => shape.arc_fits (seq.val i) e.val, ?_, ?_, ?_, ?_⟩,
      fun i => (arcDigit S v shape (entry i) e).symm⟩
    · intro k
      rw [image.arc_layout]
      have row : k.val * columnCount + columnCount ≤ columnCount * S.count := by
        rw [← Nat.succ_mul, Nat.mul_comm columnCount]
        exact Nat.mul_le_mul_right columnCount k.isLt
      have col := (source.arcOrder.symm e.val).isLt
      have table := image.widths_before
      dsimp only
      omega
    · rw [image.arc_layout, SelectedFieldScatter.offset_end]
      change source.arcBits e + u * s + payloadWidth S.width seq.val e.val ≤ L.scatter.rows
      rw [seq.property, Nat.add_assoc]
      exact image.arc_bits_before e
    · intro k
      rw [image.arc_layout]
      have eq : source.widths + (source.arcOrder.symm e.val).val + k.val * columnCount =
          source.widths + columnCount * k.val + (source.arcOrder.symm e.val).val := by ac_rfl
      rw [eq, image.width_read, Equiv.apply_symm_apply]
    · intro i l
      rw [image.arc_layout, SelectedFieldScatter.offset_eq]
      let size (j : Fin u) := S.width (seq.val j) e.val
      have total : (∑ j, size j) = payload e.val := congrFun seq.property e.val
      have bound := (Packing.offset_add_le_sum size id i).trans_eq total
      have lt : Packing.offset size id i + l.val < payload e.val :=
        (Nat.add_lt_add_left l.isLt _).trans_le bound
      let q : Fin (payload e.val) := ⟨_, lt⟩
      let t := (SelectorField.equivBits u s (payload e.val)).symm (bits e)
      have raw : t.bits q = bits e ⟨u * s + q.val, by have := q.isLt; omega⟩ := rfl
      change _ = (sliceAtWidth size total t.bits i l).toNat
      rw [sliceAtWidth_apply]
      change _ = (t.bits q).toNat
      rw [raw, Nat.add_assoc, Nat.add_assoc]
      have off := Packing.val_pack_apply (v := size) (key := id) (Set.injOn_id _) ⟨i, l⟩
      rw [Packing.pack_id_eq_finSigmaFinEquiv, finSigmaFinEquiv_apply] at off
      exact (congrArg (fun n => mem (source.arcBits e + (u * s + n))) off).trans
        (image.arc_bits e ⟨u * s + q.val, by have := q.isLt; omega⟩)

/-- Execute the native copy scan against the literal argument tapes of the selected entry. -/
theorem copyRows_exec {w k : ℕ} (number : S.PortParameter → Fin k)
    (image : CopySources.Image S v L shape old payload demand bits mem source)
    (hCap : shape.bits ≤ w) (hTwo : Fits w 2)
    (hEnd : Fits w (L.scatter.rows + (extra + 1) + u * (extra + 1)))
    (hNumbers : L.scatter.numbers + u ≤ L.scatter.rows)
    (hTable : L.table + slots S v shape ≤ L.scatter.rows)
    (hRows : L.scatter.rows + u * (extra + 1) ≤ L.output)
    (hOutput : Fits w (L.output + u)) (hCounters : Fits w (L.counters + k))
    (hSelectors : ∀ i : Fin u, mem (L.scatter.numbers + i.val) = (seq.val i).val)
    (hTableRead : ∀ i : Fin (slots S v shape),
      mem (L.table + i.val) = tableWord S v shape number i) :
    ∃ y, ExecWithin w (rowsCode extra) (rowsInitial L u shape.bits mem) y
        (rowsTicks (extra + 1) u shape.bits) ∧
      (∀ i : Fin u, y.mem (L.output + i.val) = L.counters +
        (number (copyEntry S v old payload seq demand bits i).parameter).val) ∧
      ∀ a, a < L.scatter.rows ∨ L.output + u ≤ a → y.mem a = mem a := by
  classical
  choose fields actual using
    copyColumns S v L shape old payload seq demand bits mem source image
  exact rows_exec S v L shape number (copyEntry S v old payload seq demand bits) mem fields
    (fun i j => actual j i) hCap hTwo hEnd hNumbers hTable hRows hOutput hCounters
    hSelectors hTableRead

end Cslib.RotationMap.NativeRefreshScalar
