/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePairedDarts
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNumberedChild

/-!
# Reconstructing a further shrinking level from the preceding term's physical records

A fixed program constructs both oriented dart numberings, scatters the child width and
full route arrays, and reads the zero lane to build the next shrinking graph. The input has
only the preceding graph, slot rows and motif descriptors.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildGraph

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeChildDartTable

/-- Consecutive shrinking steps communicate through ordinary numbered graph and width arrays. -/
theorem exists_builder : ∃ (k₁ k₂ C : ℕ) (program : Code .exact
    (((NativeChildRankProducer.Registers k₁ + 14) +
      (NativeChildRankProducer.Registers k₂ + 14)) + 34)),
    ∀ {n j next tail w slotBase descBase base : ℕ}
      {A : Level n (2 ^ j) (shrinkBits j (shrinkBits next tail))}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ next) (shrinkBits next tail)}
      (step : ShrinkVertexStep A B) {K : Type} [CommSemiring K] (N : A.Network K)
      (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ next)
        (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
      (T : Tables) (child : ForbiddenRows.Arrays) (mem : ℕ → ℕ),
      let r := shrinkBits next tail
      let out := 2 ^ next
      let nodes := n * 2 ^ tagBits (2 ^ j)
      let v := nodes * 2 ^ r
      let baseDarts := nodes * out
      let arcs := baseDarts * 2 ^ r
      let m := bundleCount n j r * (3 * quarter (2 ^ j))
      let src := dartBase base v arcs
      let second := src + arcs
      let dst := dartBase second v arcs
      let wb := dst + arcs
      let rb := wb + arcs
      let x₁ := initial k₁ n j r out v arcs slotBase descBase base T step.layout mem
      let x₂ := initial k₂ n j r out v arcs slotBase descBase second T step.layout mem
      let start := NativeOrdered.banks x₁ x₂.regs
      start.Bounded w →
      (∀ i (c : Fin 6), mem (slotBase + i.val * 6 + c.val) =
        NativeSlotRecord.fields step term.width (step.slotRow i) c) →
      (∀ i : Fin m, mem (descBase + i.val * 4 + 2) =
        (arcNumber n _ _ (step.motifArc (step.motifAt i))).val) →
      T.Allocated n (2 ^ j) base → T.Holds step mem →
      slotBase + arcs * 6 ≤ base → descBase + m * 4 ≤ base →
      rb + arcs ≤ child.targets → child.targets + baseDarts ≤ child.shifts →
      child.shifts + baseDarts ≤ child.inverse → Fits w (child.inverse + baseDarts) →
      Fits w 2 → Fits w (arcCount n j r) → Fits w (n * 2 ^ shrinkBits j r) → Fits w v →
      Fits w (2 ^ shrinkBits j r) → Fits w (2 ^ r) → Fits w (9 * arcCount n j r * out) →
      let finish := NativeNumberedChild.initial nodes next tail src dst slotBase wb rb child mem
      ∃ y, ExecWithin w program (NativeOrdered.banks start finish.regs) y
          (C * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) + 20 * arcs + 15 * baseDarts + 18) ∧
        ForbiddenRows.Graph B child y.mem ∧
        (∀ a, y.mem (wb + (arcNumber _ _ _ a).val) =
          (step.outputNumbering.network term.network).width a) ∧
        (∀ a, y.mem (rb + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ (B.route a)).val) ∧
        NativePairedDarts.DepartureImage step src y.mem ∧
        ∀ a < base, y.mem a = mem a := by
  obtain ⟨k₁, k₂, C, p, both⟩ := NativePairedDarts.exists_builder
  refine ⟨k₁, k₂, C, NativeOrdered.followedBy p NativeNumberedChild.code, ?_⟩
  intro n j next tail w slotBase descBase base A B step K inst N term T child mem r out
    nodes v baseDarts arcs m src second dst wb rb x₁ x₂ start bounded rows ids alloc graph
    slotsEnd idsEnd rbEnd tEnd sEnd room two oldArcs oldNodes vertices span lanes keyFit finish
  have size := step.slotRow_count
  change _ = arcs at size
  have srcEnd : src + arcs ≤ wb := base_le_dart_end second v arcs
  have pairRoom : Fits w (dst + arcs) := room.of_le (by
    change wb ≤ child.inverse + baseDarts
    change wb + arcs + arcs ≤ child.targets at rbEnd
    omega)
  obtain ⟨a, pair, frame, sources, targets⟩ := both (w := w) (slotBase := slotBase)
    (descBase := descBase) (base := base) step T term.width mem (by rw [size]; exact bounded)
    rows ids alloc graph (size.symm ▸ slotsEnd) idsEnd (Nat.two_pow_pos next)
    (by rw [size]; exact pairRoom) two oldArcs oldNodes vertices span lanes keyFit
  simp only [size] at pair sources targets
  have widths (i) : a.mem (slotBase + i.val * 6 + 5) =
      NativeSlotRecord.fields step term.width (step.slotRow i) 5 := by
    have lt := i.isLt.trans_le size.le
    exact (frame _ (by omega)).trans (rows i 5)
  have before := (base_le_dart_end base v arcs).trans srcEnd
  obtain ⟨z, numbered, graph', widthAt, routeAt, keep⟩ := NativeNumberedChild.exec step N term
    child a.mem sources targets widths srcEnd (le_refl wb)
    (slotsEnd.trans before) (le_refl rb) rbEnd tEnd sEnd room
  obtain ⟨y, run, yz⟩ :=
    NativeOrdered.followedBy_exec (regs := finish.regs) pair numbered
  have clock : C * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) + 12 +
      (20 * arcs + 15 * baseDarts + 6) ≤
      C * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) + 20 * arcs + 15 * baseDarts + 18 := by omega
  have departure : NativePairedDarts.DepartureImage step src a.mem := sources
  refine ⟨y, run.mono clock, ?_⟩
  rw [yz]
  exact ⟨graph', widthAt, routeAt, departure.of_prefix (fun a h => keep a (h.trans_le srcEnd)),
    fun addr h => (keep _ (h.trans_le before)).trans (frame addr h)⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildGraph
