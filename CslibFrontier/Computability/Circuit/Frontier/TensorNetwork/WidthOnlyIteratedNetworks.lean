/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIteratedNetworks

/-!
# A fixed plan for iterated block expansions

`widthIteration` chooses a single plan for a root level and an assignment of input widths.
Using the same plan in `weighted_iteration_decision_of_widths` lets the decoder and the
local tensor computation refer to the same index and history for every tensor assignment.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

open Geometry Finset Compressor

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (B : BlockTables K D)

/-- The width-level datum of the iterated weighted expansion at the root level `L` and the
input widths `w`. It depends on no tensor value. -/
noncomputable def widthIteration (v : B.Valid) (r t : ℕ) {n : ℕ} (hn : 0 < n)
    (L : Level n B.degree (B.inputLanes r t)) (w : Arc n B.degree (B.inputLanes r t) → ℕ) :
    B.WidthIteration r t L :=
  (B.exists_widthIteration_selects v r t hn L w).choose

/-- The fixed width-level datum selects the weighted expansion of every input network with the
given widths. -/
theorem widthIteration_selects (v : B.Valid) (r t : ℕ) {n : ℕ} (hn : 0 < n)
    (L : Level n B.degree (B.inputLanes r t)) (w : Arc n B.degree (B.inputLanes r t) → ℕ) :
    (B.widthIteration v r t hn L w).Selects v w :=
  (B.exists_widthIteration_selects v r t hn L w).choose_spec

/-- `weighted_iteration_decision_with_grid` with the index, terminal levels, histories and
decoder fixed by the network's widths: they are the fields of `widthIteration` at `N.width`. -/
theorem weighted_iteration_decision_of_widths (v : B.Valid) (r t : ℕ)
    {n : ℕ} (hn : 0 < n) (L : Level n B.degree (B.inputLanes r t)) (N : L.Network K) :
    let plan := B.widthIteration v r t hn L N.width
    ∃ M : (i : plan.Index) → (plan.final i).Network K,
      B.IterationDecision v r t L N plan.Index plan.final M plan.paths plan.decoder ∧
      (∀ i, (plan.paths i).MatchesGridWords B v N (M i) (plan.decoder.write i)) ∧
      N.value = ∑ i, (M i).value ∧
      (∀ i v, Nat.card {u // (plan.paths i).place u = v} = divisor B.degrees ^ t) ∧
      (∀ i, Nonempty (KernelWidthHistory N.width (M i).width (B.kernelGrowth ^ t))) ∧
      (∀ i old, Nonempty ((eval : PreparedContraction N (M i) (plan.paths i).place
        ((plan.paths i).terminalRecords old).Address) ×
          AddressedEvaluation N (M i) (plan.paths i).place
            ((plan.paths i).terminalRecords old).Address ×
          RefreshNumbering.Coverage (degree := B.degree) (graph := B.graph) eval
            ((plan.paths i).recordTransfer old) (plan.paths i).refreshOrigins ×
          (0 < t → OriginalPortRecords eval) ×
          PLift (eval.BoundsFieldWidths (B.kernelGrowth ^ t)))) ∧
      (∀ i, EnergyPath (divisor B.degrees) B.charge t (n * 2 ^ B.inputLanes r t : ℕ)
        N.energy (B.outputBases t n * 2 ^ r : ℕ) (M i).energy) ∧
      (∀ W, (∀ e, N.width e ≤ W) → ∀ i e, (M i).width e + 1 ≤ B.fieldGrowth ^ t * (W + 1)) ∧
      Nonempty plan.Index ∧
      ∀ i, (M i).width = plan.finalWidth i := by
  have selects := B.widthIteration_selects v r t hn L N.width
  obtain ⟨M, widths, decision, grid, value, kernels, evaluations, energy, bound⟩ :=
    selects.expand N rfl
  exact ⟨M, decision, grid, value, selects.card, kernels, evaluations, energy, bound,
    selects.nonempty, widths⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
