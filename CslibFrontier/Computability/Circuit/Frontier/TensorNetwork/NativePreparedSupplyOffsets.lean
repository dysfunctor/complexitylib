/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedOffsets
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedSupplyReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedSupplyReady
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyPointers
import all CslibFrontier.Computability.WordRAM.Trace.NativeClockOutputTape

/-!
# Allocate absolute raw supply intervals from the admitted width tape

The existing exclusive prefix program starts its accumulator at the payload
base. Its output consequently consists of live pointers, and its final
accumulator is the end of the entire allocated supply payload.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open WordRAM Geometry SixPartyLayout NativeMotifInput

variable {K : Type} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))

local notation "Motifs" => bundleCount n j r * (3 * quarter (2 ^ j))

/-- All original supply widths in the native row order. -/
def supplyTape : FieldTape (Fin Motifs × Supply) (Motifs * 8) where
  order := (Equiv.prodCongr (Equiv.refl _) NativeAdmission.supplyOrder.symm).trans finProdFinEquiv
  width q := term.width (step.motifAt q.fst) q.snd

private theorem stored_order {A : Type} {count : ℕ} (layout : FieldTape A count)
    (dst payload : ℕ) (mem : ℕ → ℕ)
    (stored : ∀ i : Fin count, mem (dst + i.val) = payload + (layout.numberedSlice i).start)
    (key : A) :
    mem (dst + (layout.order key).val) = payload + (layout.slice key).start := by
  rw [FieldTape.slice_start]
  exact stored (layout.order key)

/-- Allocate each supply's absolute raw pointer from the native admitted widths. -/
theorem supplyOffsets_exec {w widths pointers payload : ℕ} (mem : ℕ → ℕ)
    (image : ∀ (i : Fin Motifs) (e : Supply),
      mem (widths + (i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) =
        term.width (step.motifAt i) e)
    (before : widths + Motifs * 8 ≤ pointers) (room : Fits w (pointers + Motifs * 8))
    (fit : Fits w (payload + (step.supplyTape N term).extent)) :
    ∃ y, ExecWithin w NativePreparedOffsets.code
      (NativePreparedOffsets.initialAt widths pointers (Motifs * 8) payload mem) y
        (8 * (Motifs * 8) + 2) ∧
      y.regs NativePreparedOffsets.total = payload + (step.supplyTape N term).extent ∧
      (∀ (m : step.geometry.Motif) (e : Supply),
        y.mem (step.supplyPointerAddress pointers m e) =
          payload + ((step.supplyTape N term).slice (step.motifAt.symm m, e)).start) ∧
      ∀ a, a < pointers ∨ pointers + Motifs * 8 ≤ a → y.mem a = mem a := by
  let layout := step.supplyTape N term
  have number (i : Fin Motifs) (e : Supply) :
      (layout.order (i, e)).val = i.val * 8 + (NativeAdmission.supplyOrder.symm e).val := by
    change (NativeAdmission.supplyOrder.symm e).val + 8 * i.val = _
    rw [Nat.add_comm, Nat.mul_comm]
  have read (k : Fin (Motifs * 8)) : mem (widths + k.val) = layout.lengths k := by
    obtain ⟨⟨i, e⟩, rfl⟩ := layout.order.surjective k
    unfold FieldTape.lengths
    rw [Equiv.symm_apply_apply, number]
    exact image i e
  obtain ⟨y, run, total, stored, frame⟩ :=
    NativePreparedOffsets.execAt layout widths pointers payload mem read before room fit
  refine ⟨y, run, total, ?_, frame⟩
  intro m e
  have h := stored_order layout pointers payload y.mem stored (step.motifAt.symm m, e)
  rw [number] at h
  exact h

/-- Allocate the canonical supply payload and route its pointers to every selected party record. -/
def supplyAddressesCode : Code .exact 44 :=
  PlacementTable.NativeOrdered.followedBy NativePreparedOffsets.code
    NativePreparedSupplyPointers.code

/-- Initial addresses for the two fixed supply pointer passes. -/
def supplyAddressesInitial (rom widths pointers raw payload motifs : ℕ) (mem : ℕ → ℕ) : Data 44 :=
  PlacementTable.NativeOrdered.banks
    (NativePreparedOffsets.initialAt widths pointers (motifs * 8) payload mem)
    (NativePreparedSupplyPointers.initial rom pointers raw motifs mem).regs

/-- Starting from actual admitted widths, install the absolute canonical and party supply
pointers in one program. The raw payload can be written or retained in the framed memory. -/
theorem supplyAddresses_exec {w rom widths pointers raw payload : ℕ} (mem : ℕ → ℕ)
    (image : ∀ (i : Fin Motifs) (e : Supply),
      mem (widths + (i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)) =
        term.width (step.motifAt i) e)
    (stored : PartyRecordOrder.NativeRom.Stored step.layout rom mem)
    (romBefore : rom + 128 ≤ pointers) (before : widths + Motifs * 8 ≤ pointers)
    (pointerBefore : pointers + Motifs * 8 ≤ raw) (room : Fits w (raw + Motifs * 32))
    (fit : Fits w (payload + (step.supplyTape N term).extent)) :
    ∃ y, ExecWithin w supplyAddressesCode
      (supplyAddressesInitial rom widths pointers raw payload Motifs mem) y (1216 * Motifs + 4) ∧
      (∀ (m : step.geometry.Motif) (e : Supply),
        y.mem (step.supplyPointerAddress pointers m e) =
          payload + ((step.supplyTape N term).slice (step.motifAt.symm m, e)).start) ∧
      step.RawSupplyImage raw pointers y.mem ∧
      (∀ (i : Fin Motifs) (c : Fin 32), ¬NativePreparedSupplyPointers.usesSupply step.layout c →
        y.mem (raw + (i.val * 32 + c.val)) = mem (raw + (i.val * 32 + c.val))) ∧
      ∀ a, (a < pointers ∨ pointers + Motifs * 8 ≤ a) →
        (a < raw ∨ raw + Motifs * 32 ≤ a) → y.mem a = mem a := by
  obtain ⟨a, offsets, _, absolute, offsetsFrame⟩ := step.supplyOffsets_exec N term mem image before
    (room.of_le (pointerBefore.trans (Nat.le_add_right ..))) fit
  have stored' := stored.congr_prefix romBefore (fun d hd => offsetsFrame d (.inl hd))
  obtain ⟨b, place, fields, other, frame⟩ := NativePreparedSupplyPointers.exec step.layout
    a.mem stored' (romBefore.trans ((Nat.le_add_right ..).trans pointerBefore)) pointerBefore room
  obtain ⟨y, done, yMem⟩ := PlacementTable.NativeOrdered.followedBy_exec offsets place
  refine ⟨y, done.mono (by omega), ?_, ?_, ?_, ?_⟩
  · intro m e
    have ilt := (step.motifAt.symm m).isLt
    have elt := (NativeAdmission.supplyOrder.symm e).isLt
    rw [yMem, frame _ (.inl (by unfold supplyPointerAddress; omega)), absolute]
  · rw [yMem]
    exact RawSupplyImage.of_frame step pointerBefore (fun a h => frame a (.inl h)) fields
  · intro i c hc
    rw [yMem, other i c hc, offsetsFrame _ (.inr (by omega))]
  · intro x gap1 gap2
    rw [yMem, frame x gap2, offsetsFrame x gap1]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
