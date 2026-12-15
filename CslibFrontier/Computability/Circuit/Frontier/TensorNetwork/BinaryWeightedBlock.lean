/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthOnlyWeightedBlock

/-!
# Weighted block expansions for a given network

Specialize `weighted_block_widthOnly` to the input network. Forgetting decoder data
preserves the same weighted sum, vertex multiplicities, evaluation and resource bounds.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open Geometry SixPartyLayout RotationMap PortRefresh Finset Compressor

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (B : BlockTables K D)

/-- The two inputs select one summand and the corresponding fixed port-grid descriptor. -/
theorem weighted_block_decision_with_grid (v : B.Valid) {n r : ℕ} (hn : 0 < n)
    (L : Level n B.degree (laneBits B.port r B.degrees)) (N : L.Network K) :
    let P := n * 2 ^ laneBits B.port r B.degrees
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.nextBases n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) →
        BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L (F i)),
      ∃ decoder : SelectionDecoder (B.SelectionTape n r) I,
      B.BlockDecision v N I F M placement decoder ∧
      (∀ i, ∃ sel : B.BlockSelection v (placement i) N (M i),
        sel.words B = decoder.write i ∧ sel.FollowsFixedGrid B) ∧
      N.value = ∑ i, (M i).value ∧
      (∀ i u, Nat.card {x // (placement i).place x = u} = divisor B.degrees) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width B.kernelGrowth)) ∧
      (∀ i old, Nonempty ((eval : PreparedContraction N (M i) (placement i).place
        ((placement i).terminalRecords old).Address) ×
          AddressedEvaluation N (M i) (placement i).place
            ((placement i).terminalRecords old).Address ×
          RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) eval
            ((placement i).recordTransfer old) (fun _ => Unit) × OriginalPortRecords eval ×
          PLift (eval.BoundsFieldWidths B.kernelGrowth))) ∧
      (∀ i, (M i).energy ≤ N.energy / 4 + B.charge * (P : ℝ) ^ 2) ∧
      (∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth * (W + 1)) ∧
      Nonempty I := by
  obtain ⟨I, fi, F, place, decoder, _, fibers, inhabited, expand⟩ :=
    B.weighted_block_widthOnly v hn L N.width
  obtain ⟨M, _, decision, selected, value, kernels, evaluations, energy, widths⟩ := expand N rfl
  exact ⟨I, fi, F, M, place, decoder, decision, selected, value, fibers,
    kernels, evaluations, energy, widths, inhabited⟩

/-- The two private inputs decode to exactly one summand of the weighted block expansion. -/
theorem weighted_block_decision (v : B.Valid) {n r : ℕ} (hn : 0 < n)
    (L : Level n B.degree (laneBits B.port r B.degrees)) (N : L.Network K) :
    let P := n * 2 ^ laneBits B.port r B.degrees
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.nextBases n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) →
        BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L (F i)),
      ∃ decoder : SelectionDecoder (B.SelectionTape n r) I,
      B.BlockDecision v N I F M placement decoder ∧
      (∀ i, ∃ sel : B.BlockSelection v (placement i) N (M i), sel.words B = decoder.write i) ∧
      N.value = ∑ i, (M i).value ∧
      (∀ i u, Nat.card {x // (placement i).place x = u} = divisor B.degrees) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width B.kernelGrowth)) ∧
      (∀ i old, Nonempty ((eval : PreparedContraction N (M i) (placement i).place
        ((placement i).terminalRecords old).Address) ×
          AddressedEvaluation N (M i) (placement i).place
            ((placement i).terminalRecords old).Address ×
          RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) eval
            ((placement i).recordTransfer old) (fun _ => Unit) × OriginalPortRecords eval ×
          PLift (eval.BoundsFieldWidths B.kernelGrowth))) ∧
      (∀ i, (M i).energy ≤ N.energy / 4 + B.charge * (P : ℝ) ^ 2) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth * (W + 1) := by
  obtain ⟨I, fi, F, M, place, decode, decision, selections, value, positions, widths, maps, energy,
    bound, _⟩ := B.weighted_block_decision_with_grid v hn L N
  refine ⟨I, fi, F, M, place, decode, decision, ?_, value, positions, widths, maps, energy, bound⟩
  intro i
  obtain ⟨selected, words, _⟩ := selections i
  exact ⟨selected, words⟩

/-- The two private inputs decode to exactly one summand of the weighted block expansion. -/
theorem weighted_block_decoded (v : B.Valid) {n r : ℕ} (hn : 0 < n)
    (L : Level n B.degree (laneBits B.port r B.degrees)) (N : L.Network K) :
    let P := n * 2 ^ laneBits B.port r B.degrees
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.nextBases n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) →
        BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L (F i)),
      ∃ decoder : SelectionDecoder (B.SelectionTape n r) I,
      (∀ i, ∃ sel : B.BlockSelection v (placement i) N (M i), sel.words B = decoder.write i) ∧
      N.value = ∑ i, (M i).value ∧
      (∀ i u, Nat.card {x // (placement i).place x = u} = divisor B.degrees) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width B.kernelGrowth)) ∧
      (∀ i old, Nonempty ((eval : PreparedContraction N (M i) (placement i).place
        ((placement i).terminalRecords old).Address) ×
          AddressedEvaluation N (M i) (placement i).place
            ((placement i).terminalRecords old).Address ×
          RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) eval
            ((placement i).recordTransfer old) (fun _ => Unit) × OriginalPortRecords eval ×
          PLift (eval.BoundsFieldWidths B.kernelGrowth))) ∧
      (∀ i, (M i).energy ≤ N.energy / 4 + B.charge * (P : ℝ) ^ 2) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth * (W + 1) := by
  obtain ⟨I, fi, F, M, place, decoder, _, spec⟩ := B.weighted_block_decision v hn L N
  exact ⟨I, fi, F, M, place, decoder, spec⟩

/-- The weighted physical expansion retains each summand’s exact native selection data. -/
theorem weighted_block_selected (v : B.Valid) {n r : ℕ} (hn : 0 < n)
    (L : Level n B.degree (laneBits B.port r B.degrees)) (N : L.Network K) :
    let P := n * 2 ^ laneBits B.port r B.degrees
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.nextBases n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) →
        BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L (F i)),
      (∀ i, Nonempty (B.BlockSelection v (placement i) N (M i))) ∧ N.value = ∑ i, (M i).value ∧
      (∀ i u, Nat.card {x // (placement i).place x = u} = divisor B.degrees) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width B.kernelGrowth)) ∧
      (∀ i old, Nonempty ((eval : PreparedContraction N (M i) (placement i).place
        ((placement i).terminalRecords old).Address) ×
          AddressedEvaluation N (M i) (placement i).place
            ((placement i).terminalRecords old).Address ×
          RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) eval
            ((placement i).recordTransfer old) (fun _ => Unit) × OriginalPortRecords eval ×
          PLift (eval.BoundsFieldWidths B.kernelGrowth))) ∧
      (∀ i, (M i).energy ≤ N.energy / 4 + B.charge * (P : ℝ) ^ 2) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth * (W + 1) := by
  obtain ⟨I, fin, F, M, place, _, chosen, rest⟩ := B.weighted_block_decoded v hn L N
  exact ⟨I, fin, F, M, place, fun i => ⟨(chosen i).choose⟩, rest⟩

/-- The exact physical block retains one refresh map per output position and
all original half-port records from its first shrinking step. -/
theorem weighted_block_with_ports (v : B.Valid) {n r : ℕ} (hn : 0 < n)
    (L : Level n B.degree (laneBits B.port r B.degrees)) (N : L.Network K) :
    let P := n * 2 ^ laneBits B.port r B.degrees
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.nextBases n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) →
        BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L (F i)),
      N.value = ∑ i, (M i).value ∧
      (∀ i u, Nat.card {x // (placement i).place x = u} = divisor B.degrees) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width B.kernelGrowth)) ∧
      (∀ i old, Nonempty ((eval : PreparedContraction N (M i) (placement i).place
        ((placement i).terminalRecords old).Address) ×
          AddressedEvaluation N (M i) (placement i).place
            ((placement i).terminalRecords old).Address ×
          RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) eval
            ((placement i).recordTransfer old) (fun _ => Unit) × OriginalPortRecords eval ×
          PLift (eval.BoundsFieldWidths B.kernelGrowth))) ∧
      (∀ i, (M i).energy ≤ N.energy / 4 + B.charge * (P : ℝ) ^ 2) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth * (W + 1) := by
  obtain ⟨I, f, F, M, placement, _, rest⟩ := B.weighted_block_selected v hn L N
  exact ⟨I, f, F, M, placement, rest⟩

/-- The exact physical block with one covered refresh map at each output position. -/
theorem weighted_block_covered (v : B.Valid) {n r : ℕ} (hn : 0 < n)
    (L : Level n B.degree (laneBits B.port r B.degrees)) (N : L.Network K) :
    let P := n * 2 ^ laneBits B.port r B.degrees
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.nextBases n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) →
        BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L (F i)),
      N.value = ∑ i, (M i).value ∧
      (∀ i u, Nat.card {x // (placement i).place x = u} = divisor B.degrees) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width B.kernelGrowth)) ∧
      (∀ i old, Nonempty ((eval : PreparedContraction N (M i) (placement i).place
        ((placement i).terminalRecords old).Address) ×
          AddressedEvaluation N (M i) (placement i).place
            ((placement i).terminalRecords old).Address ×
          RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) eval
            ((placement i).recordTransfer old) (fun _ => Unit))) ∧
      (∀ i, (M i).energy ≤ N.energy / 4 + B.charge * (P : ℝ) ^ 2) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth * (W + 1) := by
  obtain ⟨I, fi, F, M, place, sum, fibers, fields, eval, energy, widths⟩ :=
    B.weighted_block_with_ports v hn L N
  refine ⟨I, fi, F, M, place, sum, fibers, fields, ?_, energy, widths⟩
  intro i old
  obtain ⟨prepared, addressed, covered, _, _⟩ := eval i old
  exact ⟨prepared, addressed, covered⟩

/-- An entire physical block, with the exact vertex multiplicities and the energy
and field bounds on each member of the same finite sum. -/
theorem weighted_block (v : B.Valid) {n r : ℕ} (hn : 0 < n)
    (L : Level n B.degree (laneBits B.port r B.degrees)) (N : L.Network K) :
    let P := n * 2 ^ laneBits B.port r B.degrees
    ∃ (I : Type) (_ : Fintype I) (F : I → Level (B.nextBases n) B.degree r)
      (M : (i : I) → (F i).Network K)
      (placement : (i : I) →
        BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L (F i)),
      N.value = ∑ i, (M i).value ∧
      (∀ i u, Nat.card {x // (placement i).place x = u} = divisor B.degrees) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width B.kernelGrowth)) ∧
      (∀ i old, Nonempty (AddressedEvaluation N (M i) (placement i).place
        ((placement i).terminalRecords old).Address ×
          PreparedContraction N (M i) (placement i).place
            ((placement i).terminalRecords old).Address)) ∧
      (∀ i, (M i).energy ≤ N.energy / 4 + B.charge * (P : ℝ) ^ 2) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth * (W + 1) := by
  obtain ⟨I, fi, F, M, place, value, fibers, fields, evaluate, energy, widths⟩ :=
    B.weighted_block_covered v hn L N
  refine ⟨I, fi, F, M, place, value, fibers, fields, ?_, energy, widths⟩
  intro i old
  obtain ⟨eval, addressed, _⟩ := evaluate i old
  exact ⟨addressed, eval⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
