/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildDartTable
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePlacementOwner

/-!
# Both numbered darts of every shrinking child arc on one native memory

The outgoing pass finishes before the incoming pass starts. The two outputs are
in common scratch-row order. Their programs and clock constants precede all graph data.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePairedDarts

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeChildDartTable

/-- The departure dart of each slot, in the physical numbering order. -/
@[expose] def DepartureImage {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
    (address : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i, mem (address + i.val) = (arcNumber _ _ _ (step.sourceDart i)).val

theorem DepartureImage.of_prefix {n j r out address : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    {step : ShrinkVertexStep A B} {mem next : ℕ → ℕ} (image : DepartureImage step address mem)
    (frame : ∀ k < address + n * 2 ^ tagBits (2 ^ j) * out * 2 ^ r, next k = mem k) :
    DepartureImage step address next := by
  intro i
  have before := i.isLt.trans_le step.slotRow_count.le
  have bound := Nat.add_lt_add_left before address
  exact (frame _ (by simpa only [Nat.add_assoc, Nat.mul_assoc] using bound)).trans (image i)

/-- Both orientations of each physical slot are produced in the same execution. -/
theorem exists_builder : ∃ (k₁ k₂ C : ℕ) (program : Code .exact
    ((NativeChildRankProducer.Registers k₁ + 14) + (NativeChildRankProducer.Registers k₂ + 14))),
    ∀ {n j r out w slotBase descBase base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
      (T : Tables) (width : step.geometry.Motif → Supply → ℕ) (mem : ℕ → ℕ),
      let m := bundleCount n j r * (3 * quarter (2 ^ j))
      let v := n * 2 ^ tagBits (2 ^ j) * 2 ^ r
      let s := m * (∑ c, cutCounts (2 ^ j) out step.layout c) +
        v * (out - physicalDegree (2 ^ j) out step.layout)
      let src := dartBase base v s
      let next := src + s
      let dst := dartBase next v s
      let x₁ := initial k₁ n j r out v s slotBase descBase base T step.layout mem
      let x₂ := initial k₂ n j r out v s slotBase descBase next T step.layout mem
      let start := NativeOrdered.banks x₁ x₂.regs
      start.Bounded w →
      (∀ (i : Fin s) (c : Fin 6), mem (slotBase + i.val * 6 + c.val) =
        NativeSlotRecord.fields step width (step.slotRow i) c) →
      (∀ i : Fin m, mem (descBase + i.val * 4 + 2) =
        (arcNumber n _ _ (step.motifArc (step.motifAt i))).val) →
      T.Allocated n (2 ^ j) base → T.Holds step mem →
      slotBase + s * 6 ≤ base → descBase + m * 4 ≤ base → 0 < out →
      Fits w (dst + s) → Fits w 2 → Fits w (arcCount n j r) →
      Fits w (n * 2 ^ shrinkBits j r) → Fits w v → Fits w (2 ^ shrinkBits j r) →
      Fits w (2 ^ r) → Fits w (9 * arcCount n j r * out) →
      ∃ y, ExecWithin w program start y (C * (s + v + 1) + 2 * ((7 * out + 78) * s) + 12) ∧
        (∀ a < base, y.mem a = mem a) ∧ (∀ i : Fin s, y.mem (src + i.val) =
          (arcNumber _ _ _ (step.sourceDart i)).val) ∧
        ∀ i : Fin s, y.mem (dst + i.val) =
          (arcNumber _ _ _ (step.slotDart false (step.slotRow i))).val := by
  obtain ⟨k₁, c₁, p, send⟩ := NativeChildDartTable.exists_builder true
  obtain ⟨k₂, c₂, q, receive⟩ := NativeChildDartTable.exists_builder false
  refine ⟨k₁, k₂, c₁ + c₂, NativeOrdered.followedBy p q, ?_⟩
  intro n j r out w slotBase descBase base A B step T width mem m v s src next dst
    x₁ x₂ start bounded rows ids alloc graph slotsEnd idsEnd hOut room two oldArcs oldNodes
    vertices full lanes keyFit
  have before : base ≤ next := base_le_dart_end base v s
  have firstBound : x₁.Bounded w := NativeBlock.bounded_left bounded
  have enough := room.of_le (base_le_dart_end next v s)
  obtain ⟨a, run₁, prev, srcAt⟩ := send step T width mem (endpoint_bounded firstBound) rows ids
    alloc graph slotsEnd idsEnd hOut enough two oldArcs oldNodes vertices full lanes keyFit
  let args₂ := initial k₂ n j r out v s slotBase descBase next T step.layout a.mem
  have nextBound : args₂.Bounded w := NativeBlock.bounded_right bounded (run₁.bounded firstBound).2
  have rows' (i : Fin s) (c : Fin 6) := (prev (slotBase + i.val * 6 + c.val)
    (by have := i.isLt; have := c.isLt; omega)).trans (rows i c)
  have ids' (i : Fin m) := (prev (descBase + i.val * 4 + 2)
    (by have := i.isLt; omega)).trans (ids i)
  have alloc' := alloc.mono before
  have graph' := T.holds_of_agree step alloc graph prev
  obtain ⟨b, run₂, keep, dstAt⟩ := receive step T width a.mem (endpoint_bounded nextBound)
    rows' ids' alloc' graph' (slotsEnd.trans before) (idsEnd.trans before) hOut room two
    oldArcs oldNodes vertices full lanes keyFit
  obtain ⟨y, both, endMem⟩ := NativeOrdered.followedBy_exec (regs := x₂.regs) run₁ run₂
  refine ⟨y, both.mono ?_, ?_⟩
  · change c₁ * (s + v + 1) + (7 * out + 78) * s + 6 +
      (c₂ * (s + v + 1) + (7 * out + 78) * s + 6) ≤ _
    exact le_of_eq (by ring)
  · rw [endMem]
    exact ⟨fun k hk => (keep _ (hk.trans_le before)).trans (prev _ hk),
      fun i => (keep _ (Nat.add_lt_add_left i.isLt src)).trans (srcAt i), dstAt⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePairedDarts
