/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CompressorFieldBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedFieldBounds

/-!
# Widths of the actual prepared shrinking fields

Each record produced by a selected shrinking step is bounded by that step's
kernel envelope. This includes the padded demands and internal supply words,
as well as the original and surviving arc words.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout Compressor

variable {K : Type} [Field K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)

/-- Every present immediate prepared record from the selected shrinking term
has at most the kernel width bound for the incoming exact wire widths. -/
theorem prepareWord_width_le {maximum : ℕ} (hWidth : ∀ e, N.width e ≤ maximum)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (hidden : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (key : step.Records v) :
    ((step.prepareWord N term v S grid hidden bits key).getD ⟨0, Fin.elim0⟩).1 ≤
      S.kernelFactor (2 ^ j) * (maximum + 1) := by
  let network := step.inputNetwork N
  let kernel := S.kernelWidths term.order network.width grid.direction grid.choice
    step.layout out
  have hInput (a) : network.width a + 1 ≤ maximum + 1 :=
    Nat.add_le_add_right (hWidth _) 1
  have hFields (a : ShrinkGrid.KernelField step.geometry S grid.direction step.layout out) :
      S.kernelFieldWidth term.order network.width grid.direction grid.choice a ≤
        S.kernelFactor (2 ^ j) * (maximum + 1) :=
    ((kernel.bounds (maximum + 1) (Nat.succ_pos _) hInput).2.1) a
  have width_eq : term.width = fun m => (grid.choice m).width := funext grid.width_eq
  have hOutput (a) : (step.outputNumbering.network term.network).width a ≤
      S.kernelFactor (2 ^ j) * (maximum + 1) := by
    change step.geometry.paddedWidth term.width (step.outputNumbering.edges.symm a) ≤ _
    rw [width_eq]
    exact hFields (.slot _)
  rcases key with (slot | slot) | (⟨u, slot | slot⟩ | ⟨⟨party, motif, field⟩, owner⟩)
  · exact hOutput ((v.1, slot), v.2)
  · exact hOutput (B.route.symm ((v.1, slot), v.2))
  · exact hFields (.oldWire (incidentDart (step.fiberEquiv v u).val slot))
  · exact hFields (.oldWire (step.geometry.move.symm (incidentDart (step.fiberEquiv v u).val slot)))
  rcases field with ⟨⟩ | ⟨⟩ | incident | privateField
  · exact Nat.zero_le _
  · have hPadded := hFields (.paddedDemand motif party)
    simpa only [prepareWord, Option.getD_some, ShrinkGrid.kernelFieldWidth, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using hPadded
  · exact hFields (.supply motif incident.val)
  · change term.width motif privateField.val ≤ _
    rw [grid.width_eq motif]
    exact hFields (.supply motif privateField.val)

/-- The selected shrinking evaluator keeps its exact kernel envelope. -/
theorem preparedTerm_boundsFieldWidths :
    (step.preparedTerm N term S grid).BoundsFieldWidths (S.kernelFactor (2 ^ j)) := by
  intro width positive incoming v hidden bits key
  have hOld (e) : N.width e ≤ width - 1 := by
    have bound := incoming e
    omega
  have localBound := step.prepareWord_width_le N term S grid hOld v hidden bits key
  simpa only [PreparedContraction.sourceWord, preparedTerm, Nat.sub_add_cancel positive] using
    localBound

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PortRefresh RotationMap

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {n p r d₀ pad : ℕ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  {ports : RotationMap (Fin (2 ^ p)) D} (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (term : (plan L N).PortTerm (G := ports) (K := K))

omit [Fintype D] [DecidableEq D] in
/-- The prepared refresh records have at most the maximum width of the
actual incoming and restored darts. The bundled words are restored wires. -/
theorem prepareWord_width_le {maximum : ℕ} (oldWidths : ∀ a, N.width a ≤ maximum)
    (newWidths : ∀ a, (termNetwork L N hn nl slots term).width a ≤ maximum)
    (v : Fin (n * 2 ^ p) × BitString r)
    (hidden : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
    (bits : (e : Arc (n * 2 ^ p) d₀ r) →
      BitString ((termNetwork L N hn nl slots term).width e))
    (key : Records (ports := ports) (pad := pad) v) :
    ((prepareWord term v hidden bits key).getD ⟨0, Fin.elim0⟩).1 ≤ maximum := by
  let old := plan L N
  let numbered := output L ports hn nl slots
  let physical := numbered.nodes.symm v
  have hOld (e) (i) : old.width e i ≤ maximum :=
    oldWidths ((input L).edges.symm (e, i))
  have hRestored (a : (_ × Fin (2 ^ p)) × Slot D pad) :
      old.slotWidth term.width a ≤ maximum := by
    have bound := newWidths (numbered.edges a)
    change old.slotWidth term.width (numbered.edges.symm (numbered.edges a)) ≤ maximum at bound
    rw [Equiv.symm_apply_apply] at bound
    exact bound
  rcases key with _ | side | ⟨side, slot⟩ | ⟨side, slot⟩ | ⟨tie, half⟩ | a
  · exact Nat.zero_le _
  · simp only [prepareWord]
    split
    · exact hRestored (physical, .inl ())
    · exact hRestored (old.base.symm physical, .inl ())
  · simp only [prepareWord]
    split
    · exact hOld (physical.1, slot) physical.2
    · exact hOld (old.base.symm (physical.1, slot)) _
  · simp only [prepareWord]
    split
    · exact newWidths ((v.1, slots slot), v.2)
    · exact newWidths ((L.refresh ports hn nl slots).route.symm ((v.1, slots slot), v.2))
  · exact old.blockWidth_le hOld physical.1 tie
  · exact hRestored (BundlePlan.internalArc physical.1 a.val)

omit [Fintype D] [DecidableEq D] in
/-- The actual restored-wire kernel envelope also bounds every prepared
record of this refresh evaluator. -/
theorem preparedTerm_boundsFieldWidths {growth : ℕ}
    (kernel : Compressor.KernelWidthHistory N.width
      (termNetwork L N hn nl slots term).width growth) :
    (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).BoundsFieldWidths growth := by
  intro width positive incoming v hidden bits key
  have outgoing := (kernel.bounds width positive incoming).1
  simp only [PreparedContraction.sourceWord, preparedTerm]
  exact prepareWord_width_le L N hn nl slots term
    (fun e => ((Nat.le_succ _).trans (incoming e)).trans
      (Nat.le_mul_of_pos_left _ kernel.growth_pos))
    (fun e => (Nat.le_succ _).trans (outgoing e)) v hidden bits key

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
