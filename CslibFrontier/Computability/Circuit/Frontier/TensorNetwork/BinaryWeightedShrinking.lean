/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthOnlyShrinkStep

/-!
# Weighted shrinking on the numbered binary graph tree

At an internal node, split the incoming widths and tensors into the actual
shrinking geometry. Select a joint payload, put its packed tensors onto the
numbered child for its cheaper layout, and retain the subtree at that child.
The contraction identity and energy estimate refer to the same numbered networks.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry SixPartyLayout RotationMap PortRefresh Finset Compressor

variable {K D : Type} [Field K] {port d₀ pad suffix : ℕ}
    {ports : RotationMap (Fin (2 ^ port)) D} {slots : Slot D pad ≃ Fin d₀}

/-- The numbered expansion indexed bijectively by all legal physical guess rows. For every
child, its actual selected bases and payload lengths agree with those rows in descriptor order. -/
theorem weighted_shrink_indexed (S : ShrinkGrid K) (expands : S.ExpandsAll)
    {n j : ℕ} {js : List ℕ} (hn : 0 < n) (A : Level n (2 ^ j) (laneBits port suffix (j :: js)))
    (N : A.Network K) (tree : HasRoutingTree supplyNumbers ports slots (j :: js) A)
    (pos : ∀ e, 0 < slotCount (2 ^ (2 * 2 ^ j + 1) * 2 ^ j) (2 ^ j) (2 ^ js.headD port) e)
    {ρ C : ℝ} (rate : BundleOrder.PhysicalBound S.rate S.allowance ρ C (2 ^ j) (js.headD port)) :
    let nextN := n * 2 ^ tagBits (2 ^ j)
    let oldP := n * 2 ^ laneBits port suffix (j :: js)
    let count := ShrinkVertexStep.bundleCount n j (laneBits port suffix js) * (3 * quarter (2 ^ j))
    ∃ (I : Type) (_ : Fintype I)
      (B : I → Level nextN (2 ^ js.headD port) (laneBits port suffix js))
      (M : (i : I) → (B i).Network K)
      (placement : (i : I) → ShrinkVertexStep A (B i)) (idx : S.GuessIndex count I),
      (∃ (B₀ : Level nextN (2 ^ js.headD port) (laneBits port suffix js))
          (source : ShrinkVertexStep A B₀), ∀ t, idx.demand t =
            (ShrinkVertexStep.relativeBundleOrder source.geometry).demandAt
              (source.inputNetwork N).width (source.motifAt t)) ∧
      (∀ i, HasRoutingTree supplyNumbers ports slots js (B i)) ∧
      N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = 2 ^ (2 * 2 ^ j + 1) * 2 ^ j) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (S.kernelFactor (2 ^ j)))) ∧
      (∀ i, ∃ term : (placement i).geometry.PackedTerm ((placement i).inputNetwork N)
          (placement i).layout (2 ^ js.headD port) (cyclicTag (tagNumbers (tagBits (2 ^ j)))),
        M i = (placement i).outputNumbering.network term.network ∧
          term.order = ShrinkVertexStep.relativeBundleOrder (placement i).geometry ∧
          (placement i).layout = cheaperLayout term.width ∧
          ∃ data : S.SelectedGridTerm ((placement i).inputNetwork N) term, ∀ t,
            let m := (placement i).motifAt t
            term.order.demandAt ((placement i).inputNetwork N).width m = idx.demand t ∧
              data.direction m = idx.direction t ∧
              ∀ e, ((data.choice m).val e).val =
                ((idx.rows i) t).val (NativeAdmission.supplyOrder.symm e)) ∧
      (∀ i, (M i).energy ≤ ρ * N.energy + C * (oldP : ℝ) ^ 2) ∧
      (∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e ≤ (W + 1) * S.fieldFactor) ∧
      Nonempty I := by
  obtain ⟨I, fi, B, place, idx, _, trees, fibers, inhabited, expand⟩ :=
    weighted_shrink_widthOnly S expands hn A N.width tree pos rate
  obtain ⟨M, _, source, value, kernels, terms, energy, widths⟩ := expand N rfl
  exact ⟨I, fi, B, M, place, idx, source, trees, value, fibers, kernels, terms,
    energy, widths, inhabited⟩

/-- The finite expansion at a numbered graph node, including all vertex tensors,
arc widths, the selected vertex placement, and the routing certificate for each child. -/
theorem weighted_shrink_ordered (S : ShrinkGrid K) (expands : S.ExpandsAll)
    {n j : ℕ} {js : List ℕ} (hn : 0 < n) (A : Level n (2 ^ j) (laneBits port suffix (j :: js)))
    (N : A.Network K) (tree : HasRoutingTree supplyNumbers ports slots (j :: js) A)
    (pos : ∀ e, 0 < slotCount (2 ^ (2 * 2 ^ j + 1) * 2 ^ j) (2 ^ j) (2 ^ js.headD port) e)
    {ρ C : ℝ} (rate : BundleOrder.PhysicalBound S.rate S.allowance ρ C (2 ^ j) (js.headD port)) :
    let nextN := n * 2 ^ tagBits (2 ^ j)
    let oldP := n * 2 ^ laneBits port suffix (j :: js)
    ∃ (I : Type) (_ : Fintype I)
      (B : I → Level nextN (2 ^ js.headD port) (laneBits port suffix js))
      (M : (i : I) → (B i).Network K)
      (placement : (i : I) → ShrinkVertexStep A (B i)),
      (∀ i, HasRoutingTree supplyNumbers ports slots js (B i)) ∧
      N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = 2 ^ (2 * 2 ^ j + 1) * 2 ^ j) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (S.kernelFactor (2 ^ j)))) ∧
      (∀ i, ∃ term : (placement i).geometry.PackedTerm ((placement i).inputNetwork N)
          (placement i).layout (2 ^ js.headD port) (cyclicTag (tagNumbers (tagBits (2 ^ j)))),
        M i = (placement i).outputNumbering.network term.network ∧
          term.order = ShrinkVertexStep.relativeBundleOrder (placement i).geometry ∧
          (placement i).layout = cheaperLayout term.width ∧
          Nonempty (S.SelectedGridTerm ((placement i).inputNetwork N) term)) ∧
      (∀ i, (M i).energy ≤ ρ * N.energy + C * (oldP : ℝ) ^ 2) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e ≤ (W + 1) * S.fieldFactor := by
  obtain ⟨I, fi, B, M, step, idx, _, tree, sum, count, hist, terms, energy, width, _⟩ :=
    weighted_shrink_indexed S expands hn A N tree pos rate
  refine ⟨I, fi, B, M, step, tree, sum, count, hist, ?_, energy, width⟩
  intro i
  obtain ⟨term, same, ord, lay, data, _⟩ := terms i
  exact ⟨term, same, ord, lay, ⟨data⟩⟩

/-- The finite expansion at a numbered graph node, including all vertex tensors,
arc widths, the selected vertex placement, and the routing certificate for each child. -/
theorem weighted_shrink (S : ShrinkGrid K) (expands : S.ExpandsAll)
    {n j : ℕ} {js : List ℕ} (hn : 0 < n) (A : Level n (2 ^ j) (laneBits port suffix (j :: js)))
    (N : A.Network K) (tree : HasRoutingTree supplyNumbers ports slots (j :: js) A)
    (pos : ∀ e, 0 < slotCount (2 ^ (2 * 2 ^ j + 1) * 2 ^ j) (2 ^ j) (2 ^ js.headD port) e)
    {ρ C : ℝ} (rate : BundleOrder.PhysicalBound S.rate S.allowance ρ C (2 ^ j) (js.headD port)) :
    let nextN := n * 2 ^ tagBits (2 ^ j)
    let oldP := n * 2 ^ laneBits port suffix (j :: js)
    ∃ (I : Type) (_ : Fintype I)
      (B : I → Level nextN (2 ^ js.headD port) (laneBits port suffix js))
      (M : (i : I) → (B i).Network K)
      (placement : (i : I) → ShrinkVertexStep A (B i)),
      (∀ i, HasRoutingTree supplyNumbers ports slots js (B i)) ∧
      N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = 2 ^ (2 * 2 ^ j + 1) * 2 ^ j) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (S.kernelFactor (2 ^ j)))) ∧
      (∀ i, ∃ term : (placement i).geometry.PackedTerm ((placement i).inputNetwork N)
          (placement i).layout (2 ^ js.headD port) (cyclicTag (tagNumbers (tagBits (2 ^ j)))),
        M i = (placement i).outputNumbering.network term.network ∧
          Nonempty (S.SelectedGridTerm ((placement i).inputNetwork N) term)) ∧
      (∀ i, (M i).energy ≤ ρ * N.energy + C * (oldP : ℝ) ^ 2) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e ≤ (W + 1) * S.fieldFactor := by
  obtain ⟨I, fi, B, M, place, tree, value, count, hist, terms, energy, widths⟩ :=
    weighted_shrink_ordered S expands hn A N tree pos rate
  refine ⟨I, fi, B, M, place, tree, value, count, hist, ?_, energy, widths⟩
  intro i
  obtain ⟨term, same, _, _, grid⟩ := terms i
  exact ⟨term, same, grid⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
