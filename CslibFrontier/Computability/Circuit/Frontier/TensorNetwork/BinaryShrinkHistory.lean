/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthOnlyShrinkHistory

/-!
# Composing the weighted shrinking levels of one compressor block

A history chooses an actual joint expansion term at every shrinking node. Its
terminal graph still has the port bits reserved for refresh. The original
contraction is the sum of the terminal contractions. Every history satisfies
the iterated physical energy and maximum-width estimates.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry SixPartyLayout RotationMap PortRefresh Finset Compressor

/-- The default at the end of the list makes the first required degree uniform even
for a zero-length shrinking prefix. -/
theorem head_degree_list (f : ℕ → ℕ) (s : ℕ) :
    ((List.range s).map f).headD (f s) = f 0 := by
  cases s with
  | zero => rfl
  | succ s => rw [List.range_succ_eq_map]; rfl

/-- Successive physical degree estimates give the exact recursive degree list. -/
theorem admissible_degree_list {K : Type} (S : ShrinkGrid K) (ρ C : ℝ) (f : ℕ → ℕ) (s : ℕ)
    (step : ∀ i < s, let d := 2 ^ f i
                     let j := f (i + 1)
                     (∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d (2 ^ j) e) ∧
                       BundleOrder.PhysicalBound S.rate S.allowance ρ C d j) :
    AdmissibleDegrees S ρ C (f s) ((List.range s).map f) := by
  induction s generalizing f with
  | zero => trivial
  | succ s ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    let tail := f ∘ Nat.succ
    change _ ∧ _ ∧ AdmissibleDegrees S ρ C (tail s) ((List.range s).map tail)
    have head : ((List.range s).map (f ∘ Nat.succ)).headD (f (s + 1)) = f (0 + 1) :=
      head_degree_list tail s
    have h := step 0 (Nat.zero_lt_succ s)
    refine ⟨?_, ?_, ih tail (fun i hi => step (i + 1) (by omega))⟩
    · rw [head]; exact h.1
    · rw [head]; exact h.2

/-- Refresh absorbs the sole remaining port coordinate after the shrinking prefix. -/
theorem finalBases_eq (p : ℕ) (js : List ℕ) (n : ℕ) :
    finalBases p js n = beforeRefresh js n * 2 ^ p := by
  induction js generalizing n with
  | nil => rfl
  | cons j js ih => exact ih _

variable {K D : Type} [Field K] {port d₀ pad suffix : ℕ}
    {ports : RotationMap (Fin (2 ^ port)) D} {slots : Slot D pad ≃ Fin d₀}

/-- The recursive physical decoder selects the same histories that carry the weighted
contraction and the original port records. -/
theorem weighted_history_decisionTree (S : ShrinkGrid K) (expands : S.ExpandsAll) {ρ C : ℝ}
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hc : 0 ≤ C) (js : List ℕ)
    (degrees : AdmissibleDegrees S ρ C port js) {n : ℕ} (hn : 0 < n)
    (A : Level n (2 ^ js.headD port) (laneBits port suffix js)) (N : A.Network K)
    (tree : HasRoutingTree supplyNumbers ports slots js A) :
    let P := n * 2 ^ laneBits port suffix js
    ∃ (I : Type) (_ : Fintype I) (B : I → Level (beforeRefresh js n) (2 ^ port) (port + suffix))
      (M : (i : I) → (B i).Network K)
      (placement : (i : I) → ShrinkVertexHistory port suffix js A (B i))
      (codec : PayloadCodec (guessRows port suffix js n) I),
      ShrinkDecisionTree S port suffix js A N I B M placement codec ∧
      (∀ i, MatchesGuessTape S (placement i) N (M i) (codec.write i)) ∧
      (∀ i, HasRoutingTree supplyNumbers ports slots [] (B i)) ∧ N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = divisor js) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (S.kernelGrowth js))) ∧
      (∀ i old, Nonempty (AddressedEvaluation N (M i) (placement i).place
        ((placement i).terminalRecords old).Address ×
          (eval : PreparedContraction N (M i) (placement i).place
            ((placement i).terminalRecords old).Address) ×
          (js ≠ [] → OriginalPortRecords eval) ×
          PLift (eval.BoundsFieldWidths (S.kernelGrowth js)))) ∧
      (∀ i, (M i).energy ≤ ρ ^ js.length * N.energy + js.length * C * (P : ℝ) ^ 2) ∧
      (∀ W, (∀ e, N.width e ≤ W) → ∀ i e,
        (M i).width e + 1 ≤ (S.fieldFactor + 1) ^ js.length * (W + 1)) ∧
      Nonempty I := by
  obtain ⟨I, fi, B, place, codec, _, trees, fibers, inhabited, expand⟩ :=
    weighted_history_widthOnly S expands hr hr' hc js degrees hn A N.width tree
  obtain ⟨M, _, decision, matched, value, kernels, evaluations, energy, widths⟩ := expand N rfl
  exact ⟨I, fi, B, M, place, codec, decision, matched, trees, value, fibers,
    kernels, evaluations, energy, widths, inhabited⟩

/-- Encode the selected shrinking histories and retain the original port records
from the first shrinking step in every nonempty history. -/
theorem weighted_history_indexedPorts (S : ShrinkGrid K) (expands : S.ExpandsAll) {ρ C : ℝ}
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hc : 0 ≤ C) (js : List ℕ)
    (degrees : AdmissibleDegrees S ρ C port js) {n : ℕ} (hn : 0 < n)
    (A : Level n (2 ^ js.headD port) (laneBits port suffix js)) (N : A.Network K)
    (tree : HasRoutingTree supplyNumbers ports slots js A) :
    let P := n * 2 ^ laneBits port suffix js
    ∃ (I : Type) (_ : Fintype I) (B : I → Level (beforeRefresh js n) (2 ^ port) (port + suffix))
      (M : (i : I) → (B i).Network K)
      (placement : (i : I) → ShrinkVertexHistory port suffix js A (B i))
      (codec : PayloadCodec (guessRows port suffix js n) I),
      (∀ i, MatchesGuessTape S (placement i) N (M i) (codec.write i)) ∧
      (∀ i, HasRoutingTree supplyNumbers ports slots [] (B i)) ∧ N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = divisor js) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (S.kernelGrowth js))) ∧
      (∀ i old, Nonempty (AddressedEvaluation N (M i) (placement i).place
        ((placement i).terminalRecords old).Address ×
          (eval : PreparedContraction N (M i) (placement i).place
            ((placement i).terminalRecords old).Address) ×
          (js ≠ [] → OriginalPortRecords eval) ×
          PLift (eval.BoundsFieldWidths (S.kernelGrowth js)))) ∧
      (∀ i, (M i).energy ≤ ρ ^ js.length * N.energy + js.length * C * (P : ℝ) ^ 2) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e,
        (M i).width e + 1 ≤ (S.fieldFactor + 1) ^ js.length * (W + 1) := by
  obtain ⟨I, fi, B, M, place, codec, _, matched, leaves, sum, fibers, kernels, evaluations,
    energy, widths, _⟩ :=
    weighted_history_decisionTree S expands hr hr' hc js degrees hn A N tree
  exact ⟨I, fi, B, M, place, codec, matched, leaves, sum, fibers, kernels, evaluations,
    energy, widths⟩

/-- A complete shrinking block has a unique fixed-length payload tape for every history.
Every prefix gives the actual selected motif widths for that numbered child. -/
theorem weighted_history_indexed (S : ShrinkGrid K) (expands : S.ExpandsAll) {ρ C : ℝ}
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hc : 0 ≤ C) (js : List ℕ)
    (degrees : AdmissibleDegrees S ρ C port js) {n : ℕ} (hn : 0 < n)
    (A : Level n (2 ^ js.headD port) (laneBits port suffix js)) (N : A.Network K)
    (tree : HasRoutingTree supplyNumbers ports slots js A) :
    let P := n * 2 ^ laneBits port suffix js
    ∃ (I : Type) (_ : Fintype I) (B : I → Level (beforeRefresh js n) (2 ^ port) (port + suffix))
      (M : (i : I) → (B i).Network K)
      (placement : (i : I) → ShrinkVertexHistory port suffix js A (B i))
      (codec : PayloadCodec (guessRows port suffix js n) I),
      (∀ i, MatchesGuessTape S (placement i) N (M i) (codec.write i)) ∧
      (∀ i, HasRoutingTree supplyNumbers ports slots [] (B i)) ∧ N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = divisor js) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (S.kernelGrowth js))) ∧
      (∀ i old, Nonempty (AddressedEvaluation N (M i) (placement i).place
        ((placement i).terminalRecords old).Address ×
          PreparedContraction N (M i) (placement i).place
            ((placement i).terminalRecords old).Address)) ∧
      (∀ i, (M i).energy ≤ ρ ^ js.length * N.energy + js.length * C * (P : ℝ) ^ 2) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e,
        (M i).width e + 1 ≤ (S.fieldFactor + 1) ^ js.length * (W + 1) := by
  obtain ⟨I, fi, B, M, place, codec, tape, leaves, sum, fibers, widths, eval, energy, bound⟩ :=
    weighted_history_indexedPorts S expands hr hr' hc js degrees hn A N tree
  refine ⟨I, fi, B, M, place, codec, tape, leaves, sum, fibers, widths, ?_, energy, bound⟩
  intro i old
  obtain ⟨addressed, prepared, _, _⟩ := eval i old
  exact ⟨addressed, prepared⟩

/-- Expand the actual tensor networks all the way down to the port-refresh leaves.
Each selected layout is retained with its exact vertex fiber count and the
energy and width bounds of its terminal network. -/
theorem weighted_history (S : ShrinkGrid K) (expands : S.ExpandsAll) {ρ C : ℝ}
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hc : 0 ≤ C) (js : List ℕ)
    (degrees : AdmissibleDegrees S ρ C port js) {n : ℕ} (hn : 0 < n)
    (A : Level n (2 ^ js.headD port) (laneBits port suffix js)) (N : A.Network K)
    (tree : HasRoutingTree supplyNumbers ports slots js A) :
    let P := n * 2 ^ laneBits port suffix js
    ∃ (I : Type) (_ : Fintype I) (B : I → Level (beforeRefresh js n) (2 ^ port) (port + suffix))
      (M : (i : I) → (B i).Network K)
      (placement : (i : I) → ShrinkVertexHistory port suffix js A (B i)),
      (∀ i, HasRoutingTree supplyNumbers ports slots [] (B i)) ∧ N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (placement i).place u = v} = divisor js) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (S.kernelGrowth js))) ∧
      (∀ i old, Nonempty (AddressedEvaluation N (M i) (placement i).place
        ((placement i).terminalRecords old).Address ×
          PreparedContraction N (M i) (placement i).place
            ((placement i).terminalRecords old).Address)) ∧
      (∀ i, (M i).energy ≤ ρ ^ js.length * N.energy + js.length * C * (P : ℝ) ^ 2) ∧
      ∀ W, (∀ e, N.width e ≤ W) → ∀ i e,
        (M i).width e + 1 ≤ (S.fieldFactor + 1) ^ js.length * (W + 1) := by
  obtain ⟨I, fi, B, M, place, _, _, leaves, sum, fibers, widths, eval, energy, bound⟩ :=
    weighted_history_indexed S expands hr hr' hc js degrees hn A N tree
  exact ⟨I, fi, B, M, place, leaves, sum, fibers, widths, eval, energy, bound⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
