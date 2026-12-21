/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMatchedWidths
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCheckedChoice
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedSlots
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedSlots

/-!
# Construct slots exactly when the numbered shrinking tape decodes

The parent graph supplies a verdict and announced widths for every tape. A rejected tape
leaves the post-admission memory intact. The successful branch uses the selected child's
physical terms to identify the slots produced by one fixed instruction tree.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingSlots

open WordRAM Geometry SixPartyLayout ShrinkVertexStep

abbrev bankSize := 2 + 10 + 3 + 78

@[expose] def keep : Code .exact 2 := .op (.copy 0 0)

@[expose] def install (j out : ℕ) : Code .exact bankSize :=
  NativeSelectedSlots.code (NativeOrdered.followedBy keep NativeLayout.code)
    (Fin.natAdd 2 NativeLayout.result) (2 ^ j) out

@[expose] def start (n j r out wb table dst : ℕ) (mem : ℕ → ℕ) : Data bankSize :=
  let base : Data 2 := ⟨![0, 1], mem⟩
  let m := bundleCount n j r * (3 * quarter (2 ^ j))
  let args : Fin 10 → ℕ := ![wb, m, 0, 0, 0, 0, 0, 0, 0, 0]
  NativeSelectedSlots.initial (NativeOrdered.banks base args) n j r out wb table dst

@[expose] def bank (i : Fin 2) : Fin bankSize := Fin.castAdd 78 (Fin.castAdd 3 (Fin.castAdd 10 i))

variable {K I : Type} [Field K] {S : ShrinkGrid K} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} (N : A.Network K)
  {B : I → Level (n * 2 ^ tagBits (2 ^ j)) out r} (placement : (i : I) → ShrinkVertexStep A (B i))

abbrev count (n j r : ℕ) := bundleCount n j r * (3 * quarter (2 ^ j))
abbrev arcs (n j r out : ℕ) := (n * 2 ^ tagBits (2 ^ j)) * out * 2 ^ r

/-- A witness for the weighted child includes its selected layout and exact physical
payload, along with the packed network from which the native slot fields are read. -/
structure Child (idx : S.GuessIndex (count n j r) I) (i : I) where
  term : (placement i).geometry.PackedTerm ((placement i).inputNetwork N) (placement i).layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j))))
  grid : S.SelectedGridTerm ((placement i).inputNetwork N) term
  ordered : term.order = relativeBundleOrder (placement i).geometry
  selected : (placement i).layout = cheaperLayout term.width
  physical : ∀ t, let a := (placement i).motifAt t
    term.order.demandAt ((placement i).inputNetwork N).width a = idx.demand t ∧
      ∀ e, ((grid.choice a).val e).val =
        (idx.rows i t).val (supplyOrder.symm e)

abbrev layoutReg : Fin bankSize :=
  Fin.castAdd 78 (Fin.castAdd 3 (Fin.natAdd 2 NativeLayout.result))

@[expose] def records {idx : S.GuessIndex (count n j r) I} {i : I} (child : Child N placement idx i)
    (dst : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ a (c : Fin 6), mem (dst + ((placement i).slotRow.symm a).val * 6 + c.val) =
    NativeSlotRecord.fields (placement i) child.term.width a c

/-- A single pass over the physical graph decides the tape. The slot pass executes only
on a decoded child and preserves the announced widths and the original motif identifiers. -/
theorem after_admission {k w ticks R wb table dst : ℕ} {p : Code .exact k} {x y : Data k}
    (result : Fin k) (idx : S.GuessIndex (count n j r) I) (words : PayloadTape (count n j r))
    (children : ∀ i, Child N placement idx i)
    (run : ExecWithin w p x y ticks)
    (answer : y.regs result = ((PayloadCodec.ofIndex idx).read words).isSome.toNat)
    (tape : ∀ (i : Fin (count n j r)) (c : Fin 8),
      let u := gridCopies (idx.demand i) S.resolution S.power
      y.mem (wb + i.val * 8 + c.val) = u * S.power +
        if words i c ≤ u * (S.shape (idx.direction i)).bound then words i c else 0)
    (bounded : ∀ e, N.width e ≤ R) (before : wb + count n j r * 8 ≤ table)
    (scratch : table + 16 ≤ dst) (room : Fits w (dst + arcs n j r out * 6))
    (degree : Fits w out) (big : Fits w 20)
    (scores : Fits w (count n j r * (41 * ((R + 1) * S.fieldFactor) ^ 2)))
    (fields : Fits w ((R + 1) * S.fieldFactor)) :
    let decoded := (PayloadCodec.ofIndex idx).read words
    let regs := (start n j r out wb table dst x.mem).regs
    ∃ z, ExecWithin w (NativeCheckedChoice.code p result (install j out) (bank 0) (bank 1))
        (NativeOrdered.banks x regs) z
        (ticks + (if decoded.isSome then 51 * count n j r + 106 * arcs n j r out + 68 else 3)) ∧
      z.regs (result.castAdd bankSize) = decoded.isSome.toNat ∧
      (decoded = none → z.mem = y.mem) ∧
      (∀ i, decoded = some i → records N placement (children i) dst z.mem ∧
        z.regs (Fin.natAdd k layoutReg) = (placement i).layout.toNat) ∧
      ∀ a, (a < table ∨ table + 16 ≤ a) → (a < dst ∨ dst + arcs n j r out * 6 ≤ a) →
        z.mem a = y.mem a := by
  intro decoded regs
  let u := 51 * count n j r + 106 * arcs n j r out + 66
  let frame (mem : ℕ → ℕ) := ∀ a, (a < table ∨ table + 16 ≤ a) →
    (a < dst ∨ dst + arcs n j r out * 6 ≤ a) → mem a = y.mem a
  let P (i : I) (v : Data bankSize) := (records N placement (children i) dst v.mem ∧
    v.regs layoutReg = (placement i).layout.toNat) ∧ frame v.mem
  obtain ⟨z, both, bit, rejected, success⟩ := NativeCheckedChoice.exec (q := install j out)
    (u := u) result (bank 0) (bank 1) regs run rfl decoded (some : I → Option I) answer P (by
      intro i hi
      let c := children i
      let initial : Data 2 := ⟨![0, 1], y.mem⟩
      have idle : ExecWithin w keep initial initial 1 := ExecWithin.copy_self
      have matchRows := (PayloadCodec.ofIndex_read_eq_some idx words i).mp hi
      have size := (placement i).slotRow_count
      change _ = arcs n j r out at size
      obtain ⟨last, build, data, outside, picked, kept⟩ := NativeSelectedSlots.accepted_exec
        (placement i) N c.term c.grid c.selected bounded idx i words matchRows c.physical idle
        tape before scratch (size.symm ▸ room) degree big scores fields
      refine ⟨last, build.mono ?_, kept 1, ⟨data, picked⟩, ?_⟩
      · dsimp only [u, count]
        rw [size]
        omega
      · simpa only [size] using outside)
  have identity : decoded.bind some = decoded := by cases decoded <;> rfl
  rw [identity] at bit
  refine ⟨z, both.mono ?_, bit, rejected, fun i hi => (success i hi).1, ?_⟩
  · dsimp only [u]
    split <;> omega
  · cases h : decoded with
    | none => exact fun a _ _ => congrFun (rejected h) a
    | some i => exact (success i h).2

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingSlots
