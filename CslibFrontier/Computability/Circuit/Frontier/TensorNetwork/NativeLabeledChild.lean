/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildGraph
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextShrinkLabels
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePairedDartBounds

/-!
# A labeled, weighted graph for the next shrinking step

The old graph, motif descriptors and physical slot rows suffice to construct both
the numbered child width tape and the four arrays used by its next graph admission.
All scratch addresses and the final allocation frontier use only public dimensions.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildGraph

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeChildDartTable ForbiddenRows

/-- Allocate the three graph arrays before the native label pass supplies both label arrays. -/
@[expose] def rawGraph (base len : ℕ) : Arrays where
  colors := 0
  offsets := 0
  targets := base
  shifts := base + len
  inverse := base + len + len

/-- From physical scratch records to the labeled graph and numbered widths of the next
shrinking step. Both the numbering and its full initialization run on the same memory. -/
theorem exists_labeled_builder : ∃ (k₁ k₂ C : ℕ) (program : ℕ → Code .exact
    ((((NativeChildRankProducer.Registers k₁ + 14) +
      (NativeChildRankProducer.Registers k₂ + 14)) + 34) + 50)),
    ∀ {n j next tail newOut w slotBase descBase base : ℕ}
      {A : Level n (2 ^ j) (shrinkBits j (shrinkBits next tail))}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ next) (shrinkBits next tail)}
      {D : Level ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ tagBits (2 ^ next)) newOut tail}
      (step : ShrinkVertexStep A B) (nextStep : ShrinkVertexStep B D)
      {K : Type} [CommSemiring K] (N : A.Network K)
      (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ next)
        (cyclicTag (tagNumbers (tagBits (2 ^ j))))) (T : Tables) (mem : ℕ → ℕ),
      let r := shrinkBits next tail
      let out := 2 ^ next
      let nodes := n * 2 ^ tagBits (2 ^ j)
      let v := nodes * 2 ^ r
      let bd := nodes * out
      let arcs := bd * 2 ^ r
      let m := bundleCount n j r * (3 * quarter (2 ^ j))
      let src := dartBase base v arcs
      let second := src + arcs
      let dst := dartBase second v arcs
      let wb := dst + arcs
      let rb := wb + arcs
      let child := rawGraph (rb + arcs) bd
      let labels := child.inverse + bd
      let tables := NativeNextLabels.output child nodes next labels
      let endAddr := NativeNextLabels.frontier nodes next labels
      let x₁ := initial k₁ n j r out v arcs slotBase descBase base T step.layout mem
      let x₂ := initial k₂ n j r out v arcs slotBase descBase second T step.layout mem
      let start := NativeOrdered.banks x₁ x₂.regs
      (∀ a, Fits w (mem a)) →
      (∀ i (c : Fin 6), mem (slotBase + i.val * 6 + c.val) =
        NativeSlotRecord.fields step term.width (step.slotRow i) c) →
      (∀ i : Fin m, mem (descBase + i.val * 4 + 2) =
        (arcNumber n _ _ (step.motifArc (step.motifAt i))).val) →
      T.Allocated n (2 ^ j) base → T.Holds step mem →
      slotBase + arcs * 6 ≤ base → descBase + m * 4 ≤ base →
      Fits w endAddr → Fits w (NativePairedDarts.wordEnvelope n j r out base) →
      Fits w (2 ^ tagBits (2 ^ next)) →
      let finish := NativeNumberedChild.initial nodes next tail src dst slotBase wb rb child mem
      let graphStart := NativeOrdered.banks start finish.regs
      let labelStart := NativeNextLabels.initial child nodes next labels mem
      ∃ y, ExecWithin w (program next) (NativeOrdered.banks graphStart labelStart.regs) y
          (C * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) + 20 * arcs + 15 * bd + 18 +
            NativeNextLabels.time nodes next) ∧
        tables.toTables.Allocated nodes out endAddr ∧ tables.toTables.Holds nextStep y.mem ∧
        Graph B tables y.mem ∧ (∀ a, y.mem (wb + (arcNumber _ _ _ a).val) =
          (step.outputNumbering.network term.network).width a) ∧
        (∀ a, y.mem (rb + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ (B.route a)).val) ∧
        NativePairedDarts.DepartureImage step src y.mem ∧
        ∀ i < base, y.mem i = mem i := by
  obtain ⟨k₁, k₂, C, p, build⟩ := exists_builder
  refine ⟨k₁, k₂, C, fun j => NativeOrdered.followedBy p (NativeNextLabels.code j), ?_⟩
  intro n j next tail newOut w slotBase descBase base A B D step nextStep K inst N term T mem r out
    nodes v bd arcs m src second dst wb rb child labels tables endAddr x₁ x₂ start memory rows ids
    alloc holds slotEnd descEnd room envelope tagFit
    finish graphStart labelStart
  have labelLe : labels ≤ endAddr := by
    change labels ≤ labels + 2 * (nodes * 2 ^ next) + nodes + nodes + length (2 ^ next)
    omega
  have words := NativePairedDarts.wordBounds envelope
  have bounded : start.Bounded w := by
    have h := NativePairedDarts.initial_bounded k₁ k₂ step T mem memory alloc
      (slotBase := slotBase) (descBase := descBase) (by omega) (by omega) envelope
    dsimp only at h
    change (NativeOrdered.banks _ _).Bounded w at h
    simpa only [NativePairedDarts.childPositions, step.slotRow_count] using h
  obtain ⟨a, graphRun, graph, widths, routes, departure, earlier⟩ :=
    build step N term T child mem bounded rows ids alloc holds slotEnd descEnd
      (le_refl _) (le_refl _) (le_refl _) (room.of_le labelLe)
      (words.six.of_le (by decide : 2 ≤ 6)) words.oldArcs words.oldNodes words.positions
      words.span words.lanes words.key
  have below : NativeNextLabels.Below child nodes next labels := by
    constructor <;> change _ ≤ (rb + arcs + bd + bd) + bd <;> dsimp [child, rawGraph, bd, out] <;>
      omega
  obtain ⟨z, labelRun, ready, owned, routed, keep⟩ :=
    NativeNextLabels.exec nextStep child a.mem graph below room words.lanes tagFit
  rw [NativeNextLabels.initial_with_memory child nodes next labels mem a.mem] at labelRun
  obtain ⟨y, run, yz⟩ :=
    NativeOrdered.followedBy_exec (regs := labelStart.regs) graphRun labelRun
  have limit : rb + arcs ≤ labels := by change rb + arcs ≤ (rb + arcs + bd + bd) + bd; omega
  have first : base ≤ wb := by
    change base ≤ dartBase second v arcs + arcs
    dsimp [dartBase, NativeChildRankProducer.rankBase, second, src]
    omega
  have endWidth : wb + arcs = rb := rfl
  have departureEnd : src + arcs ≤ rb + arcs := by
    change second ≤ dartBase second v arcs + arcs + arcs + arcs
    dsimp [dartBase, NativeChildRankProducer.rankBase]
    omega
  exact ⟨y, run, ready, yz.symm ▸ owned, yz.symm ▸ routed,
    fun e => (congrFun yz _).trans ((keep _ (by
      have h : (arcNumber _ _ _ e).val < arcs := (arcNumber _ _ _ e).isLt
      omega)).trans (widths e)),
    fun e => (congrFun yz _).trans ((keep _ (by
      have h : (arcNumber _ _ _ e).val < arcs := (arcNumber _ _ _ e).isLt
      omega)).trans (routes e)),
    departure.of_prefix (fun k h =>
      (congrFun yz k).trans (keep k ((h.trans_le departureEnd).trans_le limit))),
    fun i h => (congrFun yz i).trans ((keep i (by omega)).trans (earlier i h))⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildGraph
