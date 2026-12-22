/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildRankProducer
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRankedAddresses
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Native full dart numbers for all child arcs in either orientation

The endpoint key and the rank are produced from the same physical graph and slot records.
The final pass combines them on the same memory to write the full numbered dart for every row.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildDartTable

open WordRAM ShrinkVertexStep Geometry SixPartyLayout

/-- First address of the completed full dart ordinals at one orientation. -/
@[expose] def dartBase (base positions arcs : ℕ) :=
  NativeChildRankProducer.rankBase base positions arcs + arcs

/-- The end of one dart pass is a valid starting address for the next pass. -/
theorem base_le_dart_end (base positions arcs : ℕ) :
    base ≤ dartBase base positions arcs + arcs := by
  simp only [dartBase, NativeChildRankProducer.rankBase]
  omega

/-- The producer's physical starting state is determined by public dimensions and the layout bit. -/
@[expose] def initial (k n j r out positions arcs slotBase descBase base : ℕ) (T : Tables)
    (flag : Bool) (mem : ℕ → ℕ) : Data (NativeChildRankProducer.Registers k + 14) :=
  let start := NativeEndpointRows.publicInitial T j r flag arcs slotBase descBase base mem
  let ranks := NativeChildRankProducer.initial k n j r out positions arcs slotBase descBase
    base start
  let nums := NativeRankedAddresses.initial arcs base (NativeChildRankProducer.rankBase base
    positions arcs) (2 ^ r) out (dartBase base positions arcs) mem
  NativeOrdered.banks ranks nums.regs

/-- Word-bounded inputs to the full pass bound its endpoint bank as well. -/
theorem endpoint_bounded {k n j r out positions arcs slotBase descBase base w : ℕ} {T : Tables}
    {flag : Bool} {mem : ℕ → ℕ}
    (ok : (initial k n j r out positions arcs slotBase descBase base T flag mem).Bounded w) :
    (NativeEndpointRows.publicInitial T j r flag arcs slotBase descBase base mem).Bounded w :=
  NativeBlock.bounded_left (NativeBlock.bounded_left (NativeBlock.bounded_left ok))

/-- Emit one actual numbered endpoint per scratch arc with an explicit degree-dependent clock. -/
theorem exists_builder (outgoing : Bool) :
    ∃ (k C : ℕ) (program : Code .exact (NativeChildRankProducer.Registers k + 14)),
    ∀ {n j r out w slotBase descBase base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
      (T : Tables) (width : step.geometry.Motif → Supply → ℕ) (mem : ℕ → ℕ),
      let m := bundleCount n j r * (3 * quarter (2 ^ j))
      let v := n * 2 ^ tagBits (2 ^ j) * 2 ^ r
      let s := m * (∑ c, cutCounts (2 ^ j) out step.layout c) +
        v * (out - physicalDegree (2 ^ j) out step.layout)
      let addr := dartBase base v s
      let start := NativeEndpointRows.initial step T slotBase descBase base mem
      start.Bounded w →
      (∀ (i : Fin s) (c : Fin 6), mem (slotBase + i.val * 6 + c.val) =
        NativeSlotRecord.fields step width (step.slotRow i) c) →
      (∀ i : Fin m, mem (descBase + i.val * 4 + 2) =
        (arcNumber n _ _ (step.motifArc (step.motifAt i))).val) →
      T.Allocated n (2 ^ j) base → T.Holds step mem →
      slotBase + s * 6 ≤ base → descBase + m * 4 ≤ base →
      0 < out → Fits w (addr + s) → Fits w 2 →
      Fits w (arcCount n j r) → Fits w (n * 2 ^ shrinkBits j r) → Fits w v →
      Fits w (2 ^ shrinkBits j r) → Fits w (2 ^ r) → Fits w (9 * arcCount n j r * out) →
      ∃ y, ExecWithin w program (initial k n j r out v s slotBase descBase base T step.layout mem) y
          (C * (s + v + 1) + (7 * out + 78) * s + 6) ∧
        (∀ a < base, y.mem a = mem a) ∧ ∀ i : Fin s, y.mem (addr + i.val) =
          (arcNumber _ _ _ (step.slotDart outgoing (step.slotRow i))).val := by
  obtain ⟨k, C, p, build⟩ := NativeChildRankProducer.exists_builder_with_keys outgoing
  refine ⟨k, C, NativeOrdered.followedBy p NativeRankedAddresses.code, ?_⟩
  intro n j r out w slotBase descBase base A B step T width mem m v s addr start bounded
    stored ids alloc graph slotEnd descEnd pos room two oldArcs oldNodes vertices span lanes
    keyFit
  let rankStart := NativeChildRankProducer.rankBase base v s
  have frontier : base + 2 * s ≤ rankStart := by
    change base + 2 * s ≤ base + 2 * s + v + 2 * s + 1 + 2 * s
    omega
  have rankEnd : rankStart + s = addr := rfl
  obtain ⟨x, run, old, keys, ports⟩ := build step T width mem bounded stored ids alloc graph
    slotEnd descEnd pos (room.of_le (Nat.le_add_right addr s)) two oldArcs oldNodes vertices
    span lanes keyFit
  have atRank (i : Fin s) : x.mem (rankStart + i.val) =
      (step.rankedEndpoint outgoing (step.slotRow i)).2.val := by
    have h := ports (step.slotRow i)
    rw [Equiv.symm_apply_apply] at h
    exact h
  obtain ⟨z, number, data, frame⟩ := NativeRankedAddresses.exec step outgoing x.mem keys atRank
    (show base + 2 * s ≤ addr by omega) rankEnd.le room
  let nums := NativeRankedAddresses.initial s base rankStart (2 ^ r) out addr mem
  obtain ⟨y, both, yz⟩ := NativeOrdered.followedBy_exec (regs := nums.regs) run number
  refine ⟨y, both.mono ?_, ?_⟩
  · change C * (s + v + 1) + (7 * out + 62) * s + 4 + (16 * s + 2) ≤
      C * (s + v + 1) + (7 * out + 78) * s + 6
    exact le_of_eq (by ring)
  · rw [yz]
    exact ⟨fun a ha => (frame _ (.inl (by omega))).trans (old a ha), data⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildDartTable
