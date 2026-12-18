/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/
module
-- upstream: candidate
public import CslibFrontier.Computability.LogSpaceDerandomization.NormalizedAtomRows.ReserveOutput
import CslibFrontier.Computability.LogSpaceDerandomization.RoutedBinAgreement

/-!
# Actual finite output from lower-child rooted errors

This discharges the conditional cost premise of `ReserveOutput` using bounded normalized
lower-child rooted moments on their own source and full terminal rank. The finite sufficient
allocation displays its vertex width, call-count, bin, rate and density costs.
There is no environment-cardinality or minimum-atom-probability payment.
It does not prove recursive accuracy, copy routing, parameter/workspace growth or RL=L.
The finite geometric, routing and cutoff hypotheses are supplied in `ReserveOutputContext`
(extending `ResidualStage`), with the independent raw, preparation and maximum families in
`ReserveOutputChildren`. Their named constructions are defined in `StageContext` and
`OutputContext`; the error premise and output bound remain explicit in the theorem statement.
The output constant is chosen after HP, ζ, scale and the positive floor, before the
prime, environment width, horizon, prefix length or child families. Child accuracies may
therefore be chosen using that constant without depending circularly on those families.
This uniformity concerns the final output coefficient only; the displayed allocation and
walk lengths still retain their P, rate, bin and finite-horizon factors.
The underlying row/normalization assembly is adapted from Samuel Schlesinger.
-/
public section
noncomputable section
namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.NormalizedMoments
open Matrix
open Finset Cslib Cslib.Probability Cslib.RowCompression
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {P J : ℕ} [Fact P.Prime]

/-- Actual bounded normalized children pay the conditional reserve from their own rooted
row moments. Usage-to-rank transport, midpoint/reset transport and both ranges are derived.
The integrated allocation retains explicit vertex, call-count and source-rate costs. -/
theorem actual_conditionalChildCost_le_of_root_budgets
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (s : ResidualStage HP P J) (children : ReserveOutputChildren HP P J)
    (j : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hroot : ∀ i r, (i, r) ∈ s.errorCalls →
      rootDistPow 4 P r.source.rate
        (fun σ x => r.source.retains s.channelsV σ x)
        (fun σ y => r.terminal.retains s.channelsV σ y)
        (fun σ => s.estimated children (j + 1) i σ r)
        (fun σ => s.canonical i σ r) ≤
      (δ / (1 + (Fintype.card (ZMod P) : ℝ) ^ 2 / ((P : ℝ) * rate s.sourceExponent) *
        s.costCoefficient)) /
        (1 + (4 * (max (2 * HP.Q HP.toHierarchyParams.atomCap)
          (2 * max s.bins.densityCap 16)) ^ ((3 : ℝ) / 4)) ^ 4 *
          ((P : ℝ) * r.source.rate)) /
        (1 + #s.errorCalls)) :
    rowNormPow 4 P (rate s.sourceExponent) s.sourceMask s.terminalMask
      (fun _ => s.cost children j) ≤ δ := by
  let CA := 2 * HP.Q HP.toHierarchyParams.atomCap
  let CB := 2 * max s.bins.densityCap 16
  let B := max CA CB
  have hCA : 0 ≤ CA := by positivity
  have hCB : 0 ≤ CB := by dsimp only [CB]; positivity
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hbounded (i : ℕ) (v : ℝ) : s.bounded i v ∈ Set.Icc 0 (max s.bins.densityCap 16) :=
    s.bins.bounded_mem_Icc s.cutoffs i v
  have hmin (k : ℕ) (A : FrameChannel P 4 1) (y : ZMod P) :
      coordinate s.direction
        ⟨s.roles.terminal, min (rate s.terminalExponent) (rate k), s.terminalSuffix⟩ A y →
      coordinate s.direction
        (gridChannel s.roles.terminal k s.terminalSuffix) A y := by
    rw [min_comm]
    exact coordinate_min_grid s.direction s.roles.terminal s.terminalSuffix
      k s.terminalExponent A y
  have key (i : ℕ) (r : HierarchyTask.Request HP.k (Fin J) (ZMod P))
      (hc : (i, r) ∈ s.errorCalls) : 0 < r.source.rate ∧
      (∀ σ y, r.usage.retains s.channelsV σ y → r.terminal.retains s.channelsV σ y) ∧
      ∀ σ, s.canonical i σ r = canonicalRequestChild HP s.direction id s.kernel (s.bounded i)
        (s.bins.preparationCutoff i) s.cutoffs.requestGate s.cutoffs.requestRank r σ := by
    simp only [ResidualStage.errorCalls, HierarchyTask.residualErrorCalls, mem_union, mem_biUnion,
      mem_insert, mem_singleton, Prod.mk.injEq] at hc
    rcases hc with ⟨_, _, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨by first | exact rate_pos s.sourceExponent | exact rate_pos s.midpointExponent,
        fun σ y => ?_, fun σ => ?_⟩
    all_goals first
      | exact id
      | exact hmin (s.bins.binExponent i) _ y
      | exact hmin s.midpointExponent _ y
      | exact denseChild_congr_cutoff s.direction id _ s.kernel _ _
          (s.bins.preparationCutoff i) s.cutoffs.requestGate s.cutoffs.requestRank
          (fun x y => (boundedRoutedBinCutoff_div_eq (fun k => rate_pos (s.bins.binExponent k))
            (s.kernel_nonneg x y) (s.kernel_cap x y) i).symm) σ
      | simp only [ResidualStage.canonical, HierarchyTask.rawRequests]
        rw [HierarchyTask.correctionAtomTask_last HP.k_pos]
        rfl
  rw [← rowNormPow_congr_masks s.source_retains_iff s.terminal_retains_iff]
  refine HierarchyTask.conditionalChildCost_le_of_root_budgets (B := B) s.channelsV
    s.bins.activeBins s.level s.source s.midpoint s.terminal s.bins.rates
    hCA hCB hP (rate_pos s.sourceExponent) hδ (s.estimated children (j + 1)) s.canonical
    (fun i r hc => (key i r hc).1) ?_ ?_ ?_
  · intro i r hc σ x y
    constructor
    · exact incomingChildren_mem_Icc HP s.direction id s.correctionRank (s.bounded i)
        (s.bins.densityCap_nonneg.trans (le_max_left s.bins.densityCap 16))
        (hbounded i) (children.raw (j + 1) i) (children.prep (j + 1) i)
        (children.maximum (j + 1) i) r σ x y
    · rw [(key i r hc).2.2 σ]
      exact canonicalRequestChild_mem_Icc HP s.direction id s.kernel (s.bounded i)
        (s.bins.preparationCutoff i) s.cutoffs.requestGate s.cutoffs.requestRank
        (by positivity) (hbounded i) s.cutoffs.requestGate_mem_Icc r σ x y
  · intro i r _ σ x y hy
    exact ⟨incomingChildren_zero_off_usage HP s.direction id s.correctionRank (s.bounded i)
      (children.raw (j + 1) i) (children.prep (j + 1) i) (children.maximum (j + 1) i) r σ x y hy,
      canonicalRequestChild_zero_off_usage HP s.direction id s.kernel (s.cutoff i)
        (s.bins.preparationCutoff i) s.cutoffs.requestGate s.cutoffs.requestRank r σ x y hy⟩
  · intro i r hc
    exact (rowNormPow_mono_terminal (mul_pos hP (key i r hc).1).le
      (key i r hc).2.1 (fun σ x y => s.estimated children (j + 1) i σ r x y ^ (4⁻¹ : ℝ) -
        s.canonical i σ r x y ^ (4⁻¹ : ℝ))).trans (hroot i r hc)

/-- Actual finite output from explicit per-request rooted-error budgets on bounded
normalized children. The lower-child conditional cost reserve is discharged. The allocation
is finite and conservative; recursive accuracy and parameter/workspace closure remain open. -/
theorem actualEstimatedResidual_output_from_root_budgets
    (HP : FourthRootHierarchyParams 16 1 16 32 8)
    {ζ scale floor : ℝ} (hζ : 0 < ζ) (hs : 0 < scale) (hmargin : scale ≤ HP.η)
    (hsmall : ζ ≤ scale / 2) (hcapscale : scale ≤ HP.toHierarchyParams.atomCap / 10000)
    (hfloor : 0 < floor) (hfloors : floor ≤ scale) (hfloor1 : floor ≤ 1) (hfloorθ : floor ≤ HP.θ) :
    ∃ Cbound : ℝ, 0 ≤ Cbound ∧
    ∀ (P J : ℕ) [Fact P.Prime] (ctx : ReserveOutputContext HP P J)
    (children : ReserveOutputChildren HP P J) (ε : ℝ), 0 < ε →
    let amplification := ctx.amplification ζ
    let tolerance := ctx.tolerance ε
    (∀ j < ctx.prefixLength, ∀ i r,
      (i, r) ∈ ctx.errorCalls →
      rootDistPow 4 P r.source.rate
        (fun σ x => r.source.retains ctx.channelsV σ x)
        (fun σ y => r.terminal.retains ctx.channelsV σ y)
        (fun σ => ctx.estimated children (j + 1) i σ r) (fun σ => ctx.canonical i σ r) ≤
      ((tolerance ^ 4 / (1 + (rate ctx.terminalExponent)⁻¹ ^ 4 + amplification)) /
        (1 + (Fintype.card (ZMod P) : ℝ) ^ 2 / ((P : ℝ) * rate ctx.sourceExponent) *
          ctx.costCoefficient)) /
        (1 + (4 * (max (2 * HP.Q HP.toHierarchyParams.atomCap)
          (2 * max ctx.bins.densityCap 16)) ^ ((3 : ℝ) / 4)) ^ 4 *
          ((P : ℝ) * r.source.rate)) /
        (1 + #ctx.errorCalls)) →
    rowNormPow 4 P (rate ctx.sourceExponent) ctx.sourceMask ctx.usageMask
      (fun σ x y => actualNormalizedCompatible HP ζ floor ctx.roles.terminal
        (side P ctx.usageExponent) ctx.direction ctx.terminalSuffix ctx.terminalExponent
        ctx.prefixLength (ctx.increment children ζ ε) (fun _ _ _ _ => 0) σ x y ^ (4⁻¹ : ℝ) -
        genuineNormalizedRecipe HP ctx.roles.source ctx.roles.terminal
          (side P ctx.sourceExponent) (side P ctx.usageExponent) ctx.direction ctx.sourceSuffix
          ctx.terminalSuffix ctx.terminalExponent ctx.residual σ x y ^ (4⁻¹ : ℝ)) ≤
      Cbound * ε ^ 4 := by
  obtain ⟨Cbound, hCbound, hout⟩ := actualEstimatedResidual_output_from_cost_reserves
    HP hζ hs hmargin hsmall hcapscale hfloor hfloors hfloor1 hfloorθ
  refine ⟨Cbound, hCbound, fun P J _ ctx children ε hε hroot =>
    hout P J ctx children ε hε fun j hj =>
      actual_conditionalChildCost_le_of_root_budgets ctx.toResidualStage children j
        (by dsimp only [ReserveOutputContext.amplification]; positivity) (hroot j hj)⟩

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.NormalizedMoments
