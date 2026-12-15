/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePairedDartBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNumberedChild

/-!
# Numbering the terminal child's widths and routes

The final shrinking step supplies an arbitrary remaining lane length. Its two
oriented dart rankings determine the width and route tapes consumed by refresh.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeTerminalChild

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeChildDartTable

/-- The two ranking banks and the two ten-register tape writers. -/
abbrev Registers (k₁ k₂ : ℕ) := ((NativeChildRankProducer.Registers k₁ + 14) +
  (NativeChildRankProducer.Registers k₂ + 14)) + 20

/-- Construct both numbered tapes directly from the stored term's six-word physical slots. -/
theorem exists_builder : ∃ (k₁ k₂ C : ℕ) (program : Code .exact (Registers k₁ k₂)),
    ∀ {n j r out w slotBase descBase base : ℕ}
      {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
      (step : ShrinkVertexStep A B) {K : Type} [CommSemiring K] (N : A.Network K)
      (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
        (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
      (T : Tables) (mem : ℕ → ℕ),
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
      (∀ a, Fits w (mem a)) →
      (∀ i (c : Fin 6), mem (slotBase + i.val * 6 + c.val) =
        NativeSlotRecord.fields step term.width (step.slotRow i) c) →
      (∀ i : Fin m, mem (descBase + i.val * 4 + 2) =
        (arcNumber n _ _ (step.motifArc (step.motifAt i))).val) →
      T.Allocated n (2 ^ j) base → T.Holds step mem →
      slotBase + arcs * 6 ≤ base → descBase + m * 4 ≤ base →
      0 < out → Fits w (NativePairedDarts.wordEnvelope n j r out base) → Fits w (rb + arcs) →
      let widthArgs := NativeChildScatter.initial arcs src (slotBase + 5) 6 wb mem
      let routeArgs := NativeChildScatter.initial arcs src dst 1 rb mem
      let finish := NativeOrdered.banks widthArgs routeArgs.regs
      ∃ y, ExecWithin w program (NativeOrdered.banks start finish.regs) y
          (C * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) + 20 * arcs + 16) ∧
        (∀ a, y.mem (wb + (arcNumber _ _ _ a).val) =
          (step.outputNumbering.network term.network).width a) ∧
        (∀ a, y.mem (rb + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ (B.route a)).val) ∧
        NativePairedDarts.DepartureImage step src y.mem ∧
        ∀ a < base, y.mem a = mem a := by
  obtain ⟨k₁, k₂, C, p, both⟩ := NativePairedDarts.exists_builder
  refine ⟨k₁, k₂, C, NativeOrdered.followedBy p
    (NativeOrdered.followedBy NativeChildScatter.code NativeChildScatter.code), ?_⟩
  intro n j r out w slotBase descBase base A B step K inst N term T mem
    nodes v baseDarts arcs m src second dst wb rb x₁ x₂ start memory rows ids alloc graph
    slotsEnd idsEnd pos envelope room widthArgs routeArgs finish
  have words := NativePairedDarts.wordBounds envelope
  have bounded : start.Bounded w := by
    have h := NativePairedDarts.initial_bounded k₁ k₂ step T mem memory alloc
      (slotBase := slotBase) (descBase := descBase) (by omega) (by omega) envelope
    dsimp only at h
    simpa only [NativePairedDarts.childPositions, step.slotRow_count] using h
  have size := step.slotRow_count
  change _ = arcs at size
  have baseLe : base ≤ src := by
    change base ≤ base + 2 * arcs + v + 2 * arcs + 1 + 2 * arcs + arcs
    omega
  have srcEnd : src + arcs ≤ dst := by
    change second ≤ second + 2 * arcs + v + 2 * arcs + 1 + 2 * arcs + arcs
    omega
  have pairRoom : Fits w (dst + arcs) := room.of_le (by change wb ≤ wb + arcs + arcs; omega)
  obtain ⟨a, pair, frame, sources, targets⟩ := both (w := w) (slotBase := slotBase)
    (descBase := descBase) (base := base) step T term.width mem (by rw [size]; exact bounded)
    rows ids alloc graph (size.symm ▸ slotsEnd) idsEnd pos
    (by rw [size]; exact pairRoom) (words.six.of_le (by decide : 2 ≤ 6))
    words.oldArcs words.oldNodes
    words.positions words.span words.lanes words.key
  rw [size] at pair
  have srcEq := congrArg (dartBase base v) size
  have dstEq := congrArg (fun a => dartBase (dartBase base v a + a) v a) size
  rw [srcEq] at sources
  rw [dstEq] at targets
  have widths (i) : a.mem (slotBase + i.val * 6 + 5) =
      NativeSlotRecord.fields step term.width (step.slotRow i) 5 := by
    have lt := i.isLt.trans_le size.le
    exact (frame _ (by omega)).trans (rows i 5)
  have before : base ≤ wb := by change base ≤ dst + arcs; omega
  obtain ⟨z, numbered, widthAt, routeAt, keep⟩ := NativeNumberedChild.scatter_exec step N term
    a.mem sources targets widths (srcEnd.trans (Nat.le_add_right ..)) (le_refl wb)
    (slotsEnd.trans before) (le_refl rb) room
  obtain ⟨y, run, yz⟩ :=
    NativeOrdered.followedBy_exec (regs := finish.regs) pair numbered
  have clock : C * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) + 12 +
      (20 * arcs + 4) ≤
      C * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) + 20 * arcs + 16 := by omega
  have departure : NativePairedDarts.DepartureImage step src a.mem := sources
  exact ⟨y, run.mono clock, fun e => (congrFun yz _).trans (widthAt e),
    fun e => (congrFun yz _).trans (routeAt e), departure.of_prefix (fun addr h =>
      (congrFun yz _).trans (keep _ (h.trans_le (srcEnd.trans (Nat.le_add_right ..))))),
    fun addr h => (congrFun yz addr).trans ((keep _ (h.trans_le before)).trans (frame addr h))⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeTerminalChild
