/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorMapAdmission
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorScalarRows
public import CslibFrontier.Computability.WordRAM.SelectedFieldColumns
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Native local scalar tape from an admitted six-party descriptor

The width table and coordinates are consumed in the order of the canonical
local map. The resulting address tape can be passed directly to the exponent
counter. The descriptor and constant tables are read-only.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout.NativeLocalEntries

open Cslib.WordRAM

/-- All sources and destinations for the local scalar tape. -/
structure Layout (v : Party) where
  /-- The same physical descriptor and numeric selector tape used by admission. -/
  admission : NativeAdmission.Layout v
  /-- The zero width literal for unused slots. -/
  zeroWidth : ℕ
  /-- The width literal for the padded target field. -/
  targetWidthCell : ℕ
  /-- The start of the padded target field. -/
  targetBits : ℕ
  /-- The writable rectangular coordinate buffer. -/
  rows : ℕ
  /-- The fixed scalar lookup table. -/
  table : ℕ
  /-- The writable local scalar-address tape. -/
  entries : ℕ
  /-- First address of the exponent counters. -/
  counters : ℕ

/-- The physical views for the nine source and target scans. -/
@[expose] def Layout.scatter {v : Party} (L : Layout v) (u s : ℕ) :
    SelectedFieldColumns.Layout 9 where
  selectors := L.admission.numbers
  rows := L.rows
  columns := fun col => Fin.addCases (m := 8) (n := 1)
    (fun j =>
      let e := NativeAdmission.supplyOrder j
      if h : supplySrc e = v ∨ supplyTgt e = v then
        ⟨L.admission.header ⟨e, h⟩ + u * s, L.admission.table + j.val, 8⟩
      else ⟨0, L.zeroWidth, 0⟩)
    (fun _ => ⟨L.targetBits, L.targetWidthCell, 0⟩) col

/-- The row walker reads the numeric selector and coordinate scratch. -/
@[expose] def Layout.lookup {v : Party} (L : Layout v) : NativeScalarRows.Layout :=
  ⟨L.admission.numbers, L.rows, L.entries, L.table, L.counters⟩

/-- Effective layout and word bounds for the physical entry tape. -/
structure Layout.Valid {v : Party} (L : Layout v) (w N u s B k : ℕ)
    (payload : Supply → ℕ) (outWidth : ℕ) : Prop where
  /-- Every source bit is outside both writable banks. -/
  source_before : ∀ e, L.admission.header e + u * s + payload e.val ≤ L.rows
  /-- The source width table is outside both writable banks. -/
  widths_before : L.admission.table + 8 * N ≤ L.rows
  /-- The literal zero width survives all output writes. -/
  zero_before : L.zeroWidth < L.rows
  /-- The literal target width survives all output writes. -/
  target_width_before : L.targetWidthCell < L.rows
  /-- The padded exterior bits are read-only. -/
  target_before : L.targetBits + u * outWidth ≤ L.rows
  /-- The previously admitted selector tape remains intact. -/
  numbers_before : L.admission.numbers + u ≤ L.rows
  /-- Write only within the coordinate buffer before the scalar-address tape. -/
  rows_before : L.rows + 9 + u * 9 ≤ L.entries
  /-- The scalar lookup table is read-only through both passes. -/
  table_before : L.table + NativeScalar.slots N B ≤ L.rows
  /-- Scalar-address writing and cursor increments fit. -/
  entries_fit : Fits w (L.entries + u)
  /-- Every possible counter address fits. -/
  counters_fit : Fits w (L.counters + k)
  /-- All scratch bit-packing operations can use the natural constants. -/
  two_fit : Fits w 2
  /-- The constant coordinate width fits in a word. -/
  width_fit : B ≤ w

private abbrev scatterBank : Fin 189 → Fin 215 := Fin.castAdd 26
private abbrev rowsBank : Fin 26 → Fin 215 := Fin.natAdd 189

/-- One fixed native program prepares the actual scalar-address tape. -/
def code : Code .exact 215 :=
  .seq ((SelectedFieldColumns.code 9).rename scatterBank) (NativeScalarRows.code.rename rowsBank)

/-- Register bank image using the descriptor's actual physical addresses. -/
@[expose] def initial {v : Party} (L : Layout v) (u s B : ℕ) (mem : ℕ → ℕ) : Data 215 :=
  ⟨fun j => Fin.addCases (SelectedFieldColumns.initial (L.scatter u s) u mem).regs
    (NativeScalarRows.initial L.lookup u (2 ^ B) v mem).regs j, mem⟩

/-- All register setup depends only on lengths and addresses. -/
theorem initial_regs {v : Party} (L : Layout v) (u s B : ℕ) (m₁ m₂ : ℕ → ℕ) :
    (initial L u s B m₁).regs = (initial L u s B m₂).regs := by
  rfl

/-- The entry routine starts on the caller's memory. -/
@[simp] theorem initial_mem {v : Party} (L : Layout v) (u s B : ℕ) (mem : ℕ → ℕ) :
    (initial L u s B mem).mem = mem := rfl

/-- Common native bound for the whole two-pass routine, including zero copies. -/
@[expose] def ticks (u B : ℕ) : ℕ := (9 * (u * (11 * B + 22) + 2) + 1) + (92 * u + 2)

variable {N u s k w : ℕ} {width : Fin N → Supply → ℕ} {target : Demand → ℕ} {v : Party}

private theorem put_width_address (base : ℕ) (i : Fin N) (j : Fin 8) :
    base + j.val + i.val * 8 = base + 8 * i.val + j.val := by
  ac_rfl

private theorem constant_offset (size : ℕ) (i : Fin u) :
    SelectedFieldScatter.bitOffset (fun _ : Fin u => size) i.val = i.val * size := by
  rw [SelectedFieldScatter.offset_eq]
  simp

private theorem same_digits (S : NativeScalar.Shape width target)
    (e : EntryIndex width target) (f : Incident e.party) :
    (NativeScalar.digits S e (Fin.castAdd 1 (NativeAdmission.supplyOrder.symm f.val))).val =
      (BitString.equivFin _ (e.source f)).val :=
  NativeScalar.sourceDigit S e f

private theorem source_image (L : Layout v) (S : NativeScalar.Shape width target)
    (payload : Supply → ℕ) (valid : L.Valid w N u s S.bits k payload (targetWidth target v))
    (selector : Fin u → Fin N) (hPayload : payloadWidth width selector = payload)
    (fields : (e : Incident v) → SelectorField u s (payload e.val)) (mem : ℕ → ℕ)
    (hWidths : ∀ (i : Fin N) (j : Fin 8),
      mem (L.admission.table + 8 * i.val + j.val) = width i (NativeAdmission.supplyOrder j))
    (hBits : ∀ (e : Incident v) (j : Fin (payload e.val)),
      mem (L.admission.header e + u * s + j.val) = ((fields e).bits j).toNat)
    (j : Fin 8) (h : supplySrc (NativeAdmission.supplyOrder j) = v ∨
      supplyTgt (NativeAdmission.supplyOrder j) = v) :
    let e : Incident v := ⟨NativeAdmission.supplyOrder j, h⟩
    ∃ A : SelectedFieldColumns.Image (L.scatter u s) S.bits mem selector (Fin.castAdd 1 j),
      ∀ i, (BitString.equivFin _ (A.fields i)).val =
        (BitString.equivFin _ (sliceAtWidth (fun l => width (selector l) e.val)
          (congrFun hPayload e.val) (fields e).bits i)).val := by
  intro e
  let sizes := fun l : Fin u => width (selector l) e.val
  have layout : (L.scatter u s).columns (Fin.castAdd 1 j) =
      ⟨L.admission.header e + u * s, L.admission.table + j.val, 8⟩ := by
    simp only [Layout.scatter, Fin.addCases_left, dite_eq_left h, e]
  refine ⟨⟨fun i => width i e.val, sliceAtWidth sizes (congrFun hPayload e.val) (fields e).bits,
    fun i => S.source_fits (selector i) e.val, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro i
    rw [layout, put_width_address]
    change L.admission.table + 8 * i.val + j.val < L.rows
    have hi := i.isLt
    have hj := j.isLt
    have ht := valid.widths_before
    omega
  · rw [layout, SelectedFieldScatter.offset_end]
    change L.admission.header e + u * s + payloadWidth width selector e.val ≤ L.rows
    rw [hPayload]
    exact valid.source_before e
  · intro i
    rw [layout, put_width_address]
    exact hWidths i j
  · intro i l
    have hTotal : (∑ i, sizes i) = payload e.val := congrFun hPayload e.val
    change mem _ = (sliceAtWidth sizes hTotal (fields e).bits i l).toNat
    have off := Packing.val_pack_apply (v := sizes) (key := id) (Set.injOn_id _) ⟨i, l⟩
    rw [Packing.pack_id_eq_finSigmaFinEquiv, finSigmaFinEquiv_apply] at off
    rw [layout, SelectedFieldScatter.offset_eq, sliceAtWidth_apply, Nat.add_assoc]
    exact (congrArg (fun n => mem (L.admission.header e + u * s + n)) off).trans
      (hBits e ⟨_, (Nat.add_lt_add_left l.isLt _).trans_le
        ((Packing.offset_add_le_sum sizes id i).trans_eq hTotal)⟩)

private theorem unused_image (L : Layout v) (S : NativeScalar.Shape width target)
    (payload : Supply → ℕ) (valid : L.Valid w N u s S.bits k payload (targetWidth target v))
    (selector : Fin u → Fin N) (mem : ℕ → ℕ) (hZero : mem L.zeroWidth = 0)
    (j : Fin 8) (h : ¬(supplySrc (NativeAdmission.supplyOrder j) = v ∨
      supplyTgt (NativeAdmission.supplyOrder j) = v)) :
    ∃ A : SelectedFieldColumns.Image (L.scatter u s) S.bits mem selector (Fin.castAdd 1 j),
      ∀ i, (BitString.equivFin _ (A.fields i)).val = 0 := by
  have layout : (L.scatter u s).columns (Fin.castAdd 1 j) = ⟨0, L.zeroWidth, 0⟩ := by
    simp only [Layout.scatter, Fin.addCases_left, dite_eq_right h]
  refine ⟨⟨fun _ => 0, fun _ j => j.elim0, fun _ => Nat.zero_le _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    rw [layout, Nat.mul_zero, Nat.add_zero]
    exact valid.zero_before
  · rw [layout, SelectedFieldScatter.offset_end]
    simp
  · intro i
    simpa only [layout, Nat.mul_zero, Nat.add_zero] using hZero
  · intro _ j
    exact j.elim0
  · intro i
    exact Nat.lt_one_iff.mp (BitString.equivFin 0 (fun j => j.elim0)).isLt

private theorem target_image (L : Layout v) (S : NativeScalar.Shape width target)
    (payload : Supply → ℕ) (valid : L.Valid w N u s S.bits k payload (targetWidth target v))
    (selector : Fin u → Fin N) (output : Fin u → BitString (targetWidth target v)) (mem : ℕ → ℕ)
    (hWidth : mem L.targetWidthCell = targetWidth target v)
    (hTarget : ∀ (i : Fin u) (j : Fin (targetWidth target v)),
      mem (L.targetBits + i.val * targetWidth target v + j.val) = (output i j).toNat)
    (col : Fin 1) :
    ∃ A : SelectedFieldColumns.Image (L.scatter u s) S.bits mem selector (Fin.natAdd 8 col),
      ∀ i, (BitString.equivFin _ (A.fields i)).val = (BitString.equivFin _ (output i)).val := by
  have layout : (L.scatter u s).columns (Fin.natAdd 8 col) =
      ⟨L.targetBits, L.targetWidthCell, 0⟩ := by
    simp only [Layout.scatter, Fin.addCases_right]
  refine ⟨⟨fun _ => targetWidth target v, output, fun _ => S.target_fits v, ?_, ?_, ?_,
    ?_⟩, fun _ => rfl⟩
  · intro i
    rw [layout, Nat.mul_zero, Nat.add_zero]
    exact valid.target_width_before
  · rw [layout, SelectedFieldScatter.offset_end]
    simpa [Function.comp_def, Layout.scatter] using valid.target_before
  · intro i
    simpa only [layout, Nat.mul_zero, Nat.add_zero] using hWidth
  · intro i j
    rw [layout]
    change mem (L.targetBits + SelectedFieldScatter.bitOffset
      (fun _ : Fin u => targetWidth target v) i.val + j.val) = _
    rw [constant_offset]
    exact hTarget i j

/-- Read the actual bit payloads of an admitted local entry and emit the scalar
counter addresses in copy order. The writable ranges are precisely the scratch
coordinate rectangle and the address tape. -/
theorem exec_selected (L : Layout v) (S : NativeScalar.Shape width target)
    (number : EntryIndex width target → Fin k) (payload : Supply → ℕ)
    (valid : L.Valid w N u s S.bits k payload (targetWidth target v))
    (selector : Fin u → Fin N) (hPayload : payloadWidth width selector = payload)
    (fields : (e : Incident v) → SelectorField u s (payload e.val))
    (output : Fin u → BitString (targetWidth target v)) (mem : ℕ → ℕ)
    (hNumbers : ∀ i : Fin u, mem (L.admission.numbers + i.val) = (selector i).val)
    (hWidths : ∀ (i : Fin N) (j : Fin 8),
      mem (L.admission.table + 8 * i.val + j.val) = width i (NativeAdmission.supplyOrder j))
    (hBits : ∀ (e : Incident v) (j : Fin (payload e.val)),
      mem (L.admission.header e + u * s + j.val) = ((fields e).bits j).toNat)
    (hZero : mem L.zeroWidth = 0) (hWidth : mem L.targetWidthCell = targetWidth target v)
    (hTarget : ∀ (i : Fin u) (j : Fin (targetWidth target v)),
      mem (L.targetBits + i.val * targetWidth target v + j.val) = (output i j).toNat)
    (hTable : ∀ slot : Fin (NativeScalar.slots N S.bits),
      mem (L.table + slot.val) = NativeScalar.tableWord S number slot) :
    let labels := readEntries width target v selector payload hPayload (fun e => (fields e).bits)
      output
    ∃ y, ExecWithin w code (initial L u s S.bits mem) y (ticks u S.bits) ∧
      (∀ i : Fin u, y.mem (L.entries + i.val) = L.counters + (number (labels i)).val) ∧
      ∀ a, (a < L.rows ∨ L.rows + u * 9 ≤ a) →
        (a < L.entries ∨ L.entries + u ≤ a) → y.mem a = mem a := by
  classical
  intro labels
  have hImg (col : Fin 9) :
      ∃ C : SelectedFieldColumns.Image (L.scatter u s) S.bits mem selector col,
        ∀ i, (BitString.equivFin _ (C.fields i)).val =
          (NativeScalar.digits S (labels i) col).val := by
    refine Fin.addCases (m := 8) (n := 1) (motive := fun j =>
      ∃ C : SelectedFieldColumns.Image (L.scatter u s) S.bits mem selector j,
        ∀ i, (BitString.equivFin _ (C.fields i)).val = (NativeScalar.digits S (labels i) j).val)
      ?_ ?_ col
    · intro j
      by_cases h : supplySrc (NativeAdmission.supplyOrder j) = v ∨
        supplyTgt (NativeAdmission.supplyOrder j) = v
      · obtain ⟨C, hC⟩ := source_image L S payload valid selector hPayload fields mem
          hWidths hBits j h
        refine ⟨C, fun i => (hC i).trans ?_⟩
        let e : Incident v := ⟨NativeAdmission.supplyOrder j, h⟩
        have he : NativeAdmission.supplyOrder.symm e.val = j :=
          NativeAdmission.supplyOrder.symm_apply_apply j
        have hd := (same_digits S (labels i) e).symm
        have hslot := congrArg
          (fun c => (NativeScalar.digits S (labels i) (Fin.castAdd 1 c)).val) he
        exact hd.trans hslot
      · obtain ⟨C, hC⟩ := unused_image L S payload valid selector mem hZero j h
        refine ⟨C, fun i => (hC i).trans ?_⟩
        exact (NativeScalar.unusedDigit S (labels i) j h).symm
    · intro col
      obtain ⟨C, hC⟩ := target_image L S payload valid selector output mem hWidth hTarget col
      refine ⟨C, fun i => (hC i).trans ?_⟩
      have hc : col = 0 := Fin.eq_zero col
      rw [hc, NativeScalar.targetDigit]
      rfl
  let C := fun col => Classical.choose (hImg col)
  have hDig := fun col => Classical.choose_spec (hImg col)
  have hFit : Fits w (L.rows + 9 + u * 9) :=
    valid.entries_fit.of_le (valid.rows_before.trans (Nat.le_add_right ..))
  obtain ⟨a, ha, haRead, haFrame⟩ := SelectedFieldColumns.exec (L.scatter u s) selector mem
    C valid.width_fit valid.two_fit hFit valid.numbers_before hNumbers
  have readRows (i : Fin u) (j : Fin 9) :
      a.mem (L.rows + i.val * 9 + j.val) = (NativeScalar.digits S (labels i) j).val :=
    (haRead i j).trans (hDig j i)
  have frameA : ∀ p, p < L.rows ∨ L.rows + u * 9 ≤ p → a.mem p = mem p := haFrame
  have readNumbers (i : Fin u) : a.mem (L.admission.numbers + i.val) = (labels i).selector.val := by
    have hi := i.isLt
    have hn := valid.numbers_before
    exact (frameA _ (Or.inl (by omega))).trans (hNumbers i)
  have readTable (j : Fin (NativeScalar.slots N S.bits)) :
      a.mem (L.table + j.val) = NativeScalar.tableWord S number j := by
    have hj := j.isLt
    have ht := valid.table_before
    exact (frameA _ (Or.inl (by omega))).trans (hTable j)
  have hLarge := valid.rows_before
  have hRows : L.rows + u * 9 ≤ L.entries := by omega
  have hBefore : L.rows ≤ L.entries := by omega
  obtain ⟨b, hb, hWritten, hFrame⟩ := NativeScalarRows.exec L.lookup S number v labels a.mem
    (fun _ => rfl) (valid.numbers_before.trans hBefore) hRows
    (valid.table_before.trans hBefore) valid.entries_fit valid.counters_fit
    readNumbers readRows readTable
  let x := initial L u s S.bits mem
  let z := a.extend scatterBank x
  have hi := Fin.castAdd_injective 189 26
  have hj := Fin.natAdd_injective 26 189
  have hView : x.comap scatterBank = SelectedFieldColumns.initial (L.scatter u s) u mem := by
    apply Data.ext
    · funext j
      simp only [x, initial, Data.comap_regs, Fin.addCases_left]
    · rfl
  have hA : ExecWithin w ((SelectedFieldColumns.code 9).rename scatterBank) x z
      (9 * (u * (11 * S.bits + 22) + 2) + 1) :=
    (ExecWithin.rename hi (hView.symm ▸ ha)).mono (Nat.le_succ _)
  have hViewB : z.comap rowsBank = NativeScalarRows.initial L.lookup u (2 ^ S.bits) v a.mem := by
    apply Data.ext
    · funext j
      rw [Data.comap_regs, Data.extend_regs_of_forall_ne a x _ (fun i he => by
        have heq : i.val = 189 + j.val := congrArg Fin.val he
        have := i.isLt
        omega)]
      simp only [x, initial, Fin.addCases_right, NativeScalarRows.initial,
        NativeScalarRows.initialColumns]
    · rfl
  have hB := ExecWithin.rename hj (hViewB.symm ▸ hb)
  exact ⟨b.extend rowsBank z, hA.seq hB, hWritten,
    fun a h₁ h₂ => (hFrame a h₂).trans (haFrame a h₁)⟩

end Cslib.Circuits.Frontier.SixPartyLayout.NativeLocalEntries
end
