/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorRank.ThreeWayCut.Coefficient
import CslibFrontier.Computability.Circuit.Frontier.TensorRank.ThreeWayCut.SampleSpace
import CslibFrontier.Computability.Circuit.Frontier.TensorRank.ThreeWayCut.QuotientColoring
import CslibFrontier.Computability.Circuit.Frontier.TensorRank.ThreeWayCut.BadCountPointwise
import CslibFrontier.Computability.Circuit.Frontier.TensorRank.ThreeWayCut.DegreeThreeCap
import CslibFrontier.Computability.Circuit.Frontier.Layouts.CappedCompression
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.Straddle
import CslibFrontier.Foundations.Probability.SecondMoment
import CslibFrontier.Foundations.Probability.UnionBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Global balanced `3`-way cut of connected subcubic multigraphs

Combines weight-capped multigraph compression (`CappedCompression`), the `Z₃`-symmetric planar
Gaussian quotient coloring, and local Chebyshev concentration (`WeightedSecondMoment`) to prove
`exists_balanced_threeWayCut`.

## Main results

* `Cslib.Circuits.Frontier.TensorRank.exists_balanced_threeWayCut`: simultaneous `1 / 3`-balance on
  `A ⊆ V` and `(2 / 3) · threeWayCapCoefficient · β₁(G)` bound on all three pairwise edge cuts.
-/

public section

open MeasureTheory ProbabilityTheory Real Set

namespace Cslib.Circuits.Frontier.TensorRank

open Cslib.Circuits.Frontier.Gaussian Cslib.Circuits.Frontier.Multigraph

/-! ### Parameter selection and the global balanced `3`-way cut theorem -/

private theorem exists_threeWay_params {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ (q : ℝ) (R : ℕ) (ρ₀ η : ℝ) (M : ℕ),
      0 ≤ ρ₀ ∧ ρ₀ < 1 ∧
      ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R ∧
      0 < η ∧ 1 ≤ M ∧
      capAt ρ₀ ≤ threeWayCapCoefficient + ξ / 4 ∧
      16 / (M : ℝ) + η ≤ ξ / 4 := by
  set g : ℝ := 2 * √2 / 3
  have hsqrt_lo : (7 : ℝ) / 5 < √2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt_hi : √2 < (3 : ℝ) / 2 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
    ((by unfold capAt straddleBound; fun_prop : Continuous capAt).continuousAt (x := g))
    (ξ / 4) (by positivity)
  set ε := min δ (1 / 4) / 2
  have hε : 0 < ε := by positivity
  have hcap_le : capAt (g - ε) ≤ threeWayCapCoefficient + ξ / 4 := by
    have hd := hclose (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε]
      dsimp only [ε]
      linarith [min_le_left δ (1 / 4)])
    rw [Real.dist_eq, capAt_limit] at hd
    linarith [(abs_lt.mp hd).2]
  obtain ⟨q, R, _, hρ_raw⟩ := exists_decay_radius_degree (by norm_num : 2 ≤ 3)
    (ρ := g - ε) (by norm_num [vertexCorrelation, g]; linarith)
  set M : ℕ := ⌈128 / ξ⌉₊ + 1
  have hM_ge : 128 / ξ ≤ (M : ℝ) := by push_cast [M]; linarith [Nat.le_ceil (128 / ξ)]
  have h16M : 16 / (M : ℝ) ≤ ξ / 8 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < M)]
    linarith only [(div_le_iff₀ hξ).1 hM_ge]
  refine ⟨q, R, g - ε, ξ / 8, M, by dsimp only [g, ε]; linarith [min_le_right δ (1 / 4)],
    by dsimp only [g]; linarith, by norm_num at hρ_raw; linarith, by positivity, by omega,
    hcap_le, by linarith only [h16M]⟩

/-- Expected total bichromatic edge count of the `Z₃` Gaussian coloring on any finite loopless
subcubic multigraph `Q`, bounded by `capAt ρ₀ · |Q₃| + 2 · |Q₁₂|`. -/
private theorem sum_measureReal_cutAnyEvent_le {W F : Type*} [Fintype W] [Fintype F]
    {Q : Multigraph W F} (hloop : Q.Loopless) (hdeg : Q.MaxDegreeLE 3)
    {q : ℝ} {R : ℕ} {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    (hρ : ρ₀ ≤ 2 * q / (1 + q ^ 2) - 3 * (2 * q ^ 2) ^ R) :
    ∑ e : F, (Measure.pi fun _ : W => blockMeasure).real (cutAnyEvent Q q R e) ≤
      capAt ρ₀ * ((Finset.univ.filter fun B : W => (Q.incidenceSet B).ncard = 3).card : ℝ) +
        2 * ((Finset.univ.filter fun B : W =>
          1 ≤ (Q.incidenceSet B).ncard ∧ (Q.incidenceSet B).ncard ≤ 2).card : ℝ) := by
  classical
  set P := Measure.pi fun _ : W => blockMeasure
  have hbad_int (B : W) : Integrable (fun ω => (badCount Q q R ω B : ℝ)) P :=
    integrable_badCount hdeg q R B
  have hsum_bad : ∑ e : F, P.real (cutAnyEvent Q q R e) ≤
      ∑ B : W, ∫ ω, (badCount Q q R ω B : ℝ) ∂P := by
    rw [← integral_sum_indicator_one Finset.univ fun e _ => measurableSet_cutAnyEvent Q q R e,
      ← integral_finsetSum _ fun B _ => hbad_int B]
    refine integral_mono
      (integrable_finsetSum _ fun e _ => (integrable_const 1).indicator
        (measurableSet_cutAnyEvent Q q R e))
      (integrable_finsetSum _ fun B _ => hbad_int B) fun ω => ?_
    simp only [indicator_apply, Pi.one_apply, Finset.sum_boole]
    exact_mod_cast sum_cutAny_le_sum_badCount hloop q R ω
  have hB_bound (B : W) : ∫ ω, (badCount Q q R ω B : ℝ) ∂P ≤
      (if (Q.incidenceSet B).ncard = 3 then capAt ρ₀ else 0) +
        (if 1 ≤ (Q.incidenceSet B).ncard ∧ (Q.incidenceSet B).ncard ≤ 2 then 2 else 0) := by
    by_cases h3 : (Q.incidenceSet B).ncard = 3
    · simp only [h3, ↓reduceIte, show ¬(1 ≤ 3 ∧ 3 ≤ 2) by omega, add_zero]
      exact integral_badCount_le_capAt hloop hdeg hρ₀ hρ h3
    · simp only [h3, ↓reduceIte, zero_add]
      have hdeg_le : ∫ ω, (badCount Q q R ω B : ℝ) ∂P ≤ ((Q.incidenceSet B).ncard : ℝ) :=
        (integral_mono (hbad_int B) (integrable_const ((Q.incidenceSet B).ncard : ℝ)) fun ω => by
          unfold badCount
          rw [Set.toFinite_toFinset]
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq
            (Set.ncard_eq_toFinset_card' _).symm).trans_eq (by simp)
      have := hdeg B
      refine hdeg_le.trans ?_
      split_ifs <;> exact_mod_cast (by omega : (Q.incidenceSet B).ncard ≤ _)
  refine (hsum_bad.trans (Finset.sum_le_sum fun B _ => hB_bound B)).trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Balanced `3`-way cut of a connected subcubic multigraph.** For every `ξ > 0` there is
a constant `C₀ : ℕ` such that every finite connected multigraph `G` of maximum degree at
most `3` and every subset `A ⊆ V` admit a vertex `3`-coloring `col : V → Fin 3` balancing `A` up to
`ξ |V| + C₀` on all three parts while keeping all three pairwise edge cuts at most
`(2 / 3) · threeWayCapCoefficient · β₁(G) + ξ |V| + C₀`. -/
theorem exists_balanced_threeWayCut {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C₀ : ℕ, ∀ {V E : Type*} [Finite V] [Finite E] (G : Multigraph V E),
      G.toSimpleGraph.Connected → G.MaxDegreeLE 3 →
      ∀ A : Set V, ∃ col : V → Fin 3,
        (∀ c : Fin 3,
          |((A ∩ {v | col v = c}).ncard : ℝ) - 1 / 3 * (A.ncard : ℝ)| ≤
            ξ * Nat.card V + C₀) ∧
        (∀ c : Fin 3,
          ((G.edgeCut {v | col v = c} ∩ G.edgeCut {v | col v = c + 1}).ncard : ℝ) ≤
            2 / 3 * threeWayCapCoefficient * (G.cycleRank : ℝ) + ξ * Nat.card V + C₀) := by
  obtain ⟨q, R, ρ₀, η, M, hρ₀, hρ_lt, hρ, hη, hM1, hcap_le, hslack⟩ :=
    exists_threeWay_params hξ
  set D_blk := vertexOverlap 3 R
  set D_edg := vertexOverlap 3 (R + 1)
  set B_conc : ℝ := 3 * (M : ℝ) ^ 2 * D_blk + 9 * D_edg
  set C₀ : ℕ := max M ⌈B_conc / η ^ 2⌉₊
  refine ⟨C₀, fun {V E} _ _ G hconn hdeg A => ?_⟩
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  by_cases hsmall : Nat.card V ≤ C₀
  · -- Small-graph regime `|V| ≤ C₀`: the constant coloring `fun _ => 0` has `0` cut edges.
    refine ⟨fun _ => 0, fun c => ?_, fun c => ?_⟩
    · have h1 : ((A ∩ {v | (0 : Fin 3) = c}).ncard : ℝ) ≤ A.ncard :=
        Nat.cast_le.mpr (ncard_le_ncard inter_subset_left)
      have h2 : (A.ncard : ℝ) ≤ C₀ := Nat.cast_le.mpr ((ncard_le_card A).trans hsmall)
      rw [abs_sub_le_iff]
      constructor <;> linarith [show (0 : ℝ) ≤ ξ * Nat.card V by positivity]
    · rw [show G.edgeCut {v : V | (0 : Fin 3) = c} = ∅ by ext e; simp [Multigraph.mem_edgeCut]]
      simp only [empty_inter, ncard_empty, Nat.cast_zero]
      have := threeWayCapCoefficient_pos
      positivity
  · -- Large-graph regime `C₀ < |V|`: compress with unit vertex weight and run `Z₃` Gaussian cut.
    push Not at hsmall
    have hM_lt_V : M < Nat.card V := (le_max_left _ _).trans_lt hsmall
    obtain ⟨cmp, hsat⟩ := CappedCompression.exists_saturated (G := G) (w := fun _ => 1)
      (d := 3) (M := M) hdeg fun _ => hM1
    set Q := cmp.quotient
    set h : ℝ := (Nat.card V : ℝ)
    have hh_pos : 0 < h := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hM_lt_V)
    set P := Measure.pi fun _ : cmp.blocks => blockMeasure
    -- Expected pairwise cut bound for each `c : Fin 3`.
    have hexp_cutPair (c : Fin 3) :
        ∑ e : cmp.external, P.real (cutPairEvent Q q R c e) ≤
          2 / 3 * threeWayCapCoefficient * (G.cycleRank : ℝ) +
            (ξ / 2 + 16 / (M : ℝ)) * h := by
      set Q12 := Finset.univ.filter fun B : cmp.blocks =>
        1 ≤ (Q.incidenceSet B).ncard ∧ (Q.incidenceSet B).ncard ≤ 2
      set Q3 := Finset.univ.filter fun B : cmp.blocks => (Q.incidenceSet B).ncard = 3
      simp_rw [P, measureReal_cutPairEvent_eq_third, ← Finset.mul_sum]
      have hcutAny := sum_measureReal_cutAnyEvent_le cmp.quotient_loopless cmp.quotient_maxDegreeLE
        hρ₀ hρ
      have hQ12 : (Q12.card : ℝ) ≤ 8 * h / M := by
        have hM : M * Q12.card ≤ 8 * Nat.card V := by
          simpa [Q12, Q, Nat.card_eq_fintype_card] using hsat.mul_card_deg_one_two_le
        rw [le_div_iff₀ (by positivity)]
        dsimp only [h]
        exact_mod_cast (by linarith : Q12.card * M ≤ 8 * Nat.card V)
      have hQ3 : (Q3.card : ℝ) ≤ 2 * (G.cycleRank : ℝ) + (Q12.card : ℝ) := by
        have h12 : (Finset.univ.filter fun B : cmp.blocks => (Q.incidenceSet B).ncard = 1).card ≤
            Q12.card := Finset.card_le_card fun B hB => by
          simp only [Q12, Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢; omega
        exact_mod_cast (cmp.card_deg_three_le_of_connected hconn).trans
          (Nat.add_le_add_left h12 _)
      have hβ : (G.cycleRank : ℝ) ≤ 3 * h := by
        have hcard := G.card_le_mul_card hdeg
        let : Nonempty V := hconn.nonempty
        have hV : 0 < Nat.card V := Nat.card_pos
        have hrank : G.cycleRank ≤ 3 * Nat.card V := by
          rw [G.cycleRank_eq_card_add_one_sub hconn]
          omega
        dsimp only [h]
        exact_mod_cast hrank
      have hcap_nonneg : 0 ≤ capAt ρ₀ := by
        unfold capAt straddleBound
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 3 / (2 * π))
          (arccos_nonneg ((1 + 3 * ρ₀) / 4)),
          sqrt_le_one.mpr (show (1 + ρ₀) / 2 ≤ 1 by linarith)]
      have h16 : (ξ / 2 + 16 / (M : ℝ)) * h = ξ / 2 * h + 2 * (8 * h / M) := by ring
      nlinarith only [hcutAny, hQ12, hQ3, hβ, hcap_nonneg, capAt_le_three ρ₀, hcap_le, h16, hξ,
        Nat.cast_nonneg (α := ℝ) G.cycleRank, Nat.cast_nonneg (α := ℝ) Q12.card]
    -- Apply `WeightedSecondMoment` to the `6` local block/edge sums.
    set thr : ℝ := η * h
    let aWt (B : cmp.blocks) : ℝ :=
      (((Finset.univ.filter (· ∈ A)).filter fun v => cmp.blockOf v = B).card : ℝ)
    have haWt_le (B : cmp.blocks) : aWt B ≤ M := by
      have hcard : (Finset.univ.filter fun v => cmp.blockOf v = B).card = cmp.blockWeight B := by
        simpa using (cmp.sum_blockWeight_eq {B}).symm
      exact Nat.cast_le.mpr <| (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
        (hcard.trans_le (cmp.blockWeight_le B))
    have hfiber (p : cmp.blocks → Prop) [DecidablePred p] :
        ((A ∩ {v | p (cmp.blockOf v)}).ncard : ℝ) =
          ∑ B : cmp.blocks, aWt B * (if p B then 1 else 0) := by
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, aWt, ← Nat.cast_sum]
      rw [Finset.sum_card_fiberwise_eq_card_filter, ← ncard_coe_finset]
      congr 2; ext v; simp
    let colEvent (c : Fin 3) (B : cmp.blocks) : Set (cmp.blocks → BlockSample) :=
      {ω | blockColor Q q R ω B = c}
    let devA (c : Fin 3) := weightedDeviation P Finset.univ aWt (colEvent c) thr
    let devCut (c : Fin 3) := weightedDeviation P Finset.univ 1 (cutPairEvent Q q R c) thr
    have hdevA (c : Fin 3) : P.real (devA c) ≤ h * (M : ℝ) ^ 2 * D_blk / thr ^ 2 :=
      (measureReal_weightedDeviation_le _ (fun B _ => measurableSet_blockColor_eq Q q R B c)
        (fun _ _ => Nat.cast_nonneg _) (fun B _ => haWt_le B) _
        (fun B _ ω₁ ω₂ h12 => by simp only [mem_ofPred_eq, dependsOn_blockColor Q q R B h12])
        (fun B _ => card_not_disjoint_closedBall_le cmp.quotient_maxDegreeLE (by norm_num) R B)
        (by positivity)).trans (by
          gcongr; rw [Finset.card_univ, Fintype.card_coe]; exact Nat.cast_le.mpr cmp.card_blocks_le)
    have hdevCut (c : Fin 3) : P.real (devCut c) ≤ 3 * h * 1 ^ 2 * D_edg / thr ^ 2 :=
      (measureReal_weightedDeviation_le _ (fun e _ => measurableSet_cutPairEvent Q q R c e)
        (fun _ _ => zero_le_one) (fun _ _ => le_rfl) _ (fun e _ => dependsOn_cutPairEvent Q q R c e)
        (fun e _ => card_not_disjoint_closedBall_src_le cmp.quotient_maxDegreeLE (R + 1) e)
        (by positivity)).trans (by
          gcongr
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; dsimp only [h]
          exact_mod_cast (Q.card_le_mul_card cmp.quotient_maxDegreeLE).trans
            (Nat.mul_le_mul_left 3 (by simpa using cmp.card_blocks_le)))
    obtain ⟨ω, hω⟩ := exists_forall_notMem_of_sum_le (s := Finset.univ) (A := Sum.elim devA devCut)
      (b := Sum.elim (fun _ => h * (M : ℝ) ^ 2 * D_blk / thr ^ 2)
        (fun _ => 3 * h * 1 ^ 2 * D_edg / thr ^ 2))
      (by rintro (c | c) -; exacts [hdevA c, hdevCut c]) (by
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have ha : B_conc / η ^ 2 < h :=
          (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr ((le_max_right _ _).trans_lt hsmall))
        calc _ = B_conc * h / thr ^ 2 := by dsimp [B_conc]; ring
          _ < 1 := mul_div_mul_sq_lt_one hη.ne' hh_pos ha)
    have hslack_h : (ξ / 2 + 16 / (M : ℝ)) * h + thr ≤ ξ * h + (C₀ : ℝ) := by
      dsimp only [thr]; nlinarith only [hslack, hξ, hh_pos, Nat.cast_nonneg (α := ℝ) C₀]
    -- Lift `blockColor Q q R ω` to `col : V → Fin 3` along `cmp.blockOf`.
    refine ⟨fun v => blockColor Q q R ω (cmp.blockOf v), fun c => ?_, fun c => ?_⟩
    · have hgood := hω (.inl c) (Finset.mem_univ _)
      simp only [Sum.elim_inl, devA, weightedDeviation, colEvent, P, mem_ofPred_eq, not_le,
        indicator_apply, Pi.one_apply, measureReal_blockColor_eq_one_third, ← Finset.sum_mul]
        at hgood
      rw [← hfiber (fun B => blockColor Q q R ω B = c), mul_comm _ (1 / 3 : ℝ),
        show ∑ B : cmp.blocks, aWt B = (A.ncard : ℝ) by
          simpa using (hfiber (fun _ => True)).symm] at hgood
      exact hgood.le.trans (by
        linarith only [hslack_h, show 0 ≤ (ξ / 2 + 16 / (M : ℝ)) * h by positivity])
    · have hgood := hω (.inr c) (Finset.mem_univ _)
      simp only [Sum.elim_inr, devCut, weightedDeviation, Pi.one_apply, one_mul] at hgood
      have hcut_lt := ncard_lt_of_not_le_abs hgood
      have hset_eq : Q.edgeCut {B | blockColor Q q R ω B = c} ∩
          Q.edgeCut {B | blockColor Q q R ω B = c + 1} =
          {e : cmp.external | ω ∈ cutPairEvent Q q R c e} := by
        ext e
        exact (by decide : ∀ c a b : Fin 3,
          (¬(a = c ↔ b = c) ∧ ¬(a = c + 1 ↔ b = c + 1)) ↔
            (a = c ∧ b = c + 1 ∨ a = c + 1 ∧ b = c)) c _ _
      change ((G.edgeCut (cmp.blockOf ⁻¹' {B | blockColor Q q R ω B = c}) ∩
        G.edgeCut (cmp.blockOf ⁻¹' {B | blockColor Q q R ω B = c + 1})).ncard : ℝ) ≤ _
      rw [cmp.ncard_crossEdges_preimage, hset_eq]
      linarith only [hcut_lt, hexp_cutPair c, hslack_h]

end Cslib.Circuits.Frontier.TensorRank
