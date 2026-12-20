/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.SiteApproximation
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogisticDifference
public import Mathlib.MeasureTheory.Integral.Layercake
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierRecovery

/-!
# Prices in the pair law of two site flags

A one-dimensional supplier list whose threshold ranks are the upper tails of a real random
variable has value equal to its expectation by [OpenAI2026HamiltonianPermanent, Equation (10.1)].
For the two-site list the variable is the maximum of the two biased site coordinates.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.2][OpenAI2026HamiltonianPermanent]
-/

public section

open MeasureTheory Set Filter Topology

namespace Cslib.SubspaceExpr.AdditiveSupplierValue

open Cslib.SubspaceExpr.SupplierValue

variable {K Y : Type} [Field K] [TopologicalSpace Y] {C : SiteCone Y}
  (V : AdditiveSupplierValue K C)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integral_clamp_eq_interval_tail {f : Ω → ℝ} (hf : Integrable f μ)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ x, min (2 * T) (max 0 (f x + T)) ∂μ) =
      ∫ s in (-T)..T, μ.real {x | s < f x} := by
  let g := fun x => min (2 * T) (max 0 (f x + T))
  have hg : Integrable g μ :=
    (integrable_const _).inf ((integrable_const _).sup (hf.add (integrable_const T)))
  have h := hg.integral_eq_integral_Ioc_meas_le
    (.of_forall fun x => le_min (show 0 ≤ 2 * T by linarith) (le_max_left _ _))
    (.of_forall fun x => min_le_left _ _)
  have hset (s : ℝ) (hs : s ∈ Ioc 0 (2 * T)) :
      {x | s ≤ g x} = {x | s ≤ f x + T} := by
    ext x
    simp only [mem_ofPred_eq, g, le_min_iff, hs.2, true_and, le_max_iff, not_le.mpr hs.1,
      false_or]
  change (∫ x, g x ∂μ) = _
  rw [h]
  have htail : (∫ s in Ioc 0 (2 * T), μ.real {x | s ≤ f x + T}) =
      ∫ s in (0 : ℝ)..(2 * T), μ.real {x | s - T < f x} := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    apply integral_congr_ae
    filter_upwards [meas_le_ae_eq_meas_lt μ (volume.restrict (Ioc 0 (2 * T))) (fun x => f x + T)]
      with s hs
    have he : {x | s - T < f x} = {x | s < f x + T} := by ext x; exact sub_lt_iff_lt_add
    rw [he]
    exact congrArg ENNReal.toReal hs
  rw [setIntegral_congr_fun measurableSet_Ioc (fun s hs => congrArg μ.real (hset s hs)), htail]
  simpa only [zero_sub, show 2 * T - T = T by ring] using
    intervalIntegral.integral_comp_sub_right (a := 0) (b := 2 * T) (fun s => μ.real {x | s < f x}) T

/-- If the threshold ranks of a one-dimensional supplier list are the tails of an integrable
variable, equation (10.1) identifies the value with its mean. The variable may have atoms. -/
theorem val_eq_integral_of_rank_tail {σ : Type} [Fintype σ] (A : σ → Submodule K (Unit → K))
    (lab : σ → Y × ℝ) {f : Ω → ℝ} (hf : Integrable f μ)
    (htail : ∀ s, V.rank A (lower lab s) = μ.real {x | s < f x})
    (hhi : Tendsto (fun s => V.rootVal A lab s - s) atTop (𝓝 0))
    (hlo : Tendsto (V.rootVal A lab) atBot (𝓝 (V.val A lab))) :
    V.val A lab = ∫ x, f x ∂μ := by
  let tail := fun s => μ.real {x | s < f x}
  have hanti : Antitone tail := fun a b hab => measureReal_mono
    (fun x (h : b < f x) => hab.trans_lt h)
  have hrec := (V.tendsto_recovery_of_tendsto_rootVal A lab (by simpa using hhi) hlo).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_unit, Nat.cast_one, htail] at hrec
  let clip := fun (n : ℕ) (x : Ω) => min (2 * (n : ℝ)) (max 0 (f x + n)) - n
  have hclip (n : ℕ) : Integrable (clip n) μ := by
    exact ((integrable_const _).inf ((integrable_const _).sup
      (hf.add (integrable_const _)))).sub (integrable_const _)
  have hlim : Tendsto (fun n => ∫ x, clip n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |f x|)
      (fun n => (hclip n).aestronglyMeasurable) hf.abs
    · intro n
      exact .of_forall fun x => by
        rw [Real.norm_eq_abs, abs_le]
        dsimp only [clip]
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
        constructor <;> cases le_total 0 (f x + n) <;> cases le_total (2 * (n : ℝ)) (f x + n) <;>
          grind [le_abs_self, neg_abs_le, abs_nonneg]
    · exact .of_forall fun x => tendsto_const_nhds.congr' (by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |f x|] with n hn
        dsimp only [clip]
        rw [max_eq_right (by linarith [neg_abs_le (f x)]),
          min_eq_right (by linarith [le_abs_self (f x)])]
        ring)
  apply tendsto_nhds_unique hrec
  refine hlim.congr fun n => ?_
  change (∫ x, min (2 * (n : ℝ)) (max 0 (f x + n)) - n ∂μ) =
    (∫ s in (0 : ℝ)..n, tail s) - ∫ s in (-(n : ℝ))..0, (1 - tail s)
  have hi : Integrable (fun x => min (2 * (n : ℝ)) (max 0 (f x + n))) μ :=
    (integrable_const _).inf ((integrable_const _).sup (hf.add (integrable_const _)))
  rw [integral_sub hi (integrable_const (n : ℝ)), integral_const,
    integral_clamp_eq_interval_tail hf (Nat.cast_nonneg n),
    intervalIntegral.integral_sub intervalIntegrable_const hanti.intervalIntegrable,
    ← intervalIntegral.integral_add_adjacent_intervals (a := -(n : ℝ)) (b := 0) (c := n)
      hanti.intervalIntegrable hanti.intervalIntegrable]
  simp [tail]
  ring

/-- Two full lines in the one-dimensional target of the perfect pairing. -/
abbrev pairLines (K : Type) [Field K] : Unit ⊕ Unit → Submodule K (Unit → K) :=
  Sum.elim (fun _ => ⊤) (fun _ => ⊤)

/-- The first and second labels in the two-supplier list. -/
abbrev pairLabels (j k : Y × ℝ) : Unit ⊕ Unit → Y × ℝ :=
  Sum.elim (fun _ => j) (fun _ => k)

/-- In a realization of the pair law, the mass where either coordinate exceeds its threshold
is the rank of the two corresponding suppliers. -/
@[expose] def IsSitePairLaw (y z : Y) (μ : Measure (ℝ × ℝ)) : Prop :=
  ∀ a b : ℝ, V.rank (pairLines K) (pairLabels (y, -a) (z, -b)) =
    μ.real {x | a < x.1 ∨ b < x.2}

/-- In the pair law, the value of the biased two-line list is the expectation of the maximum
of its biased coordinates. -/
theorem IsSitePairLaw.val_eq_integral_max {y z : Y} {ν : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure ν] (hν : V.IsSitePairLaw y z ν)
    (hx : Integrable Prod.fst ν) (hy : Integrable Prod.snd ν) (b : ℝ)
    (hhi : Tendsto (fun s => V.rootVal (pairLines K) (pairLabels (y, b) (z, 0)) s - s)
      atTop (𝓝 0))
    (hlo : Tendsto (V.rootVal (pairLines K) (pairLabels (y, b) (z, 0))) atBot
      (𝓝 (V.val (pairLines K) (pairLabels (y, b) (z, 0))))) :
    V.val (pairLines K) (pairLabels (y, b) (z, 0)) = ∫ x, max (x.1 + b) x.2 ∂ν := by
  apply V.val_eq_integral_of_rank_tail _ _ ((hx.add (integrable_const b)).sup hy) _ hhi hlo
  intro s
  have he : lower (pairLabels (y, b) (z, 0)) s = pairLabels (y, -(s - b)) (z, -s) := by
    funext i
    cases i <;> simp [pairLabels, lower, neg_sub]
  rw [he, hν (s - b) s]
  congr 1
  ext x
  simp [lt_max_iff, sub_lt_iff_lt_add]

/-- The biased two-line exterior price determines the entire difference law for a centered
second coordinate. The perfect-pairing price has scale equal to the distance between sites. -/
theorem IsSitePairLaw.map_sub_eq_scaledMeasure {y z : Y} {ν : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure ν] (hν : V.IsSitePairLaw y z ν)
    (hx : Integrable Prod.fst ν) (hy : Integrable Prod.snd ν) (hmean : ∫ x, x.2 ∂ν = 0)
    {r : ℝ} (hr : 0 < r)
    (hprice : ∀ b, V.val (pairLines K) (pairLabels (y, b) (z, 0)) = r * Real.softplus (b / r))
    (hhi : ∀ b : ℝ, Tendsto (fun s => V.rootVal (pairLines K) (pairLabels (y, b) (z, 0)) s - s)
      atTop (𝓝 0))
    (hlo : ∀ b : ℝ, Tendsto (V.rootVal (pairLines K) (pairLabels (y, b) (z, 0))) atBot
      (𝓝 (V.val (pairLines K) (pairLabels (y, b) (z, 0))))) :
    ν.map (fun x => x.1 - x.2) = Logistic.scaledMeasure r := by
  let diff := fun x : ℝ × ℝ => x.1 - x.2
  have hm : Measurable diff := measurable_fst.sub measurable_snd
  apply Logistic.eq_scaledMeasure_of_posPart_price _ hr
  intro b
  rw [integral_map hm.aemeasurable (by fun_prop), ← hprice, hν.val_eq_integral_max V hx hy b
    (hhi b) (hlo b)]
  have hpt (x : ℝ × ℝ) : max 0 (diff x + b) = max (x.1 + b) x.2 - x.2 := by
    dsimp only [diff]
    grind
  simp_rw [hpt]
  have hmax : Integrable (fun x : ℝ × ℝ => max (x.1 + b) x.2) ν :=
    (hx.add (integrable_const b)).sup hy
  rw [integral_sub hmax hy, hmean, sub_zero]

section Metric

open Finset UniformSpace Cslib.Order

variable {y z : Y} {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
variable (hν : V.IsSitePairLaw y z ν)
variable (hx : ∀ t, V.toDimCalculus.dim (PPExpr.atom (y, -t)) = (ν.map Prod.fst).real (Ioi t))
variable (hz : ∀ t, V.toDimCalculus.dim (PPExpr.atom (z, -t)) = (ν.map Prod.snd).real (Ioi t))

include hν hx hz

private theorem pairDim_eq_joint_mass {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    {k l m n : ℕ} (hk : k < m + 1) (hl : l < n + 1) :
    (siteFlag y a m ⟨a, ha⟩).pairDim (siteFlag z b n ⟨b, hb⟩) V.toDimCalculus k l =
      ν.real (Prod.fst ⁻¹' gridCut a k ∩ Prod.snd ⁻¹' gridCut b l) := by
  cases k with
  | zero =>
    rw [Flag.pairDim_comm, Flag.pairDim_zero_right]
    cases l with
    | zero => simpa [Flag.thr, siteFlag, siteThreshold, gridCut] using V.dim_top
    | succ l =>
      rw [V.dim_siteFlag_thr z hb (by omega), hz,
        map_measureReal_apply measurable_snd measurableSet_Ioi]
      simp [gridCut]
  | succ k =>
    cases l with
    | zero =>
      rw [Flag.pairDim_zero_right, V.dim_siteFlag_thr y ha (by omega), hx,
        map_measureReal_apply measurable_fst measurableSet_Ioi]
      simp [gridCut]
    | succ l =>
      rw [V.pairDim_siteFlag_eq_dim_inf y z ha hb (by omega) (by omega), gridCut, gridCut]
      have h := V.toDimCalculus.dim_add_add_dim_inf
        (PPExpr.atom (y, -a (k + 1))) (PPExpr.atom (z, -b (l + 1)))
      rw [V.dim_add_atom_atom, hν (a (k + 1)) (b (l + 1)), hx, hz,
        map_measureReal_apply measurable_fst measurableSet_Ioi,
        map_measureReal_apply measurable_snd measurableSet_Ioi] at h
      have hu := measureReal_union_add_inter (μ := ν)
        (s := Prod.fst ⁻¹' Ioi (a (k + 1))) (measurable_snd measurableSet_Ioi :
          MeasurableSet (Prod.snd ⁻¹' Ioi (b (l + 1))))
      change ν.real {x | a (k + 1) < x.1 ∨ b (l + 1) < x.2} + _ = _ at hu
      linarith

/-- The pairing on two finite site grids is the mixed moment of their rounded coordinates. -/
theorem IsSitePairLaw.pairing_eq_integral {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    (m n : ℕ) :
    (siteFlag y a m ⟨a, ha⟩).pairing (siteFlag z b n ⟨b, hb⟩) V.toDimCalculus =
      ∫ x, gridValue a m x.1 * gridValue b n x.2 ∂ν := by
  rw [Flag.pairing, integral_gridSample_mul ν Prod.fst Prod.snd measurable_fst measurable_snd
    a b a b m n]
  refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
  have hk' := mem_range.mp hk
  have hl' := mem_range.mp hl
  rw [delta_siteFlag y a hk' ⟨a, ha⟩, delta_siteFlag z b hl' ⟨b, hb⟩,
    pairDim_eq_joint_mass V hν hx hz ha hb hk' hl']
  rfl

/-- The squared distance on a finite pair of site grids is the second moment of the
difference between the rounded coordinates. -/
theorem IsSitePairLaw.sqDist_eq_integral {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    (m n : ℕ) :
    (siteFlag y a m ⟨a, ha⟩).sqDist (siteFlag z b n ⟨b, hb⟩) V.toDimCalculus =
      ∫ x, (gridValue a m x.1 - gridValue b n x.2) ^ 2 ∂ν := by
  let f := gridValue a m
  let g := gridValue b n
  have hf := memLp_gridSample (ν.map Prod.fst) a a m
  have hg := memLp_gridSample (ν.map Prod.snd) b b n
  have hx' : MemLp (fun x : ℝ × ℝ => f x.1) 2 ν := hf.comp_of_map measurable_fst.aemeasurable
  have hz' : MemLp (fun x : ℝ × ℝ => g x.2) 2 ν := hg.comp_of_map measurable_snd.aemeasurable
  have hp (u v : ℝ × ℝ → ℝ) (hu : MemLp u 2 ν) (hv : MemLp v 2 ν) :
      Integrable (fun p => u p * v p) ν := hu.integrable_mul hv
  rw [Flag.sqDist, V.pairing_siteFlag_eq_integral y _ hx ha ha m m,
    V.pairing_siteFlag_eq_integral z _ hz hb hb n n, hν.pairing_eq_integral V hx hz ha hb]
  have hfm : AEStronglyMeasurable (fun x => f x * f x) (ν.map Prod.fst) :=
    hf.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun x => g x * g x) (ν.map Prod.snd) :=
    hg.aestronglyMeasurable.mul hg.aestronglyMeasurable
  change (∫ x, f x * f x ∂ν.map Prod.fst) + (∫ x, g x * g x ∂ν.map Prod.snd) -
    2 * (∫ p, f p.1 * g p.2 ∂ν) = _
  rw [integral_map measurable_fst.aemeasurable hfm, integral_map measurable_snd.aemeasurable hgm]
  change (∫ p, f p.1 * f p.1 ∂ν) + (∫ p, g p.2 * g p.2 ∂ν) -
    2 * (∫ p, f p.1 * g p.2 ∂ν) = _
  have hs : Integrable (fun p : ℝ × ℝ => f p.1 * f p.1 + g p.2 * g p.2) ν :=
    (hp _ _ hx' hx').add (hp _ _ hz' hz')
  rw [← integral_add (hp _ _ hx' hx') (hp _ _ hz' hz'), ← integral_const_mul,
    ← integral_sub hs ((hp _ _ hx' hz').const_mul 2)]
  exact integral_congr_ae (.of_forall fun p => by dsimp [f, g]; ring)

/-- In the metric completion the squared distance is the second moment of the unrounded
coordinate difference. Finite second moments of the two marginals suffice. -/
theorem IsSitePairLaw.dist_siteLimit_sq (hx₂ : MemLp Prod.fst 2 ν) (hz₂ : MemLp Prod.snd 2 ν) :
    dist (V.siteLimit y) (V.siteLimit z) ^ 2 = ∫ x, (x.1 - x.2) ^ 2 ∂ν := by
  let g := fun n => gridValue (siteMesh n) (2 * n * (n + 1))
  have hxlim : Tendsto (V.siteApprox y) atTop (𝓝 (V.siteLimit y)) := by
    apply tendsto_nhds_limUnder
    apply V.exists_siteFlag_limit y _ hx
    exact (memLp_map_measure_iff (by fun_prop) measurable_fst.aemeasurable).2 hx₂
  have hzlim : Tendsto (V.siteApprox z) atTop (𝓝 (V.siteLimit z)) := by
    apply tendsto_nhds_limUnder
    apply V.exists_siteFlag_limit z _ hz
    exact (memLp_map_measure_iff (by fun_prop) measurable_snd.aemeasurable).2 hz₂
  have hlim : Tendsto (fun n => ∫ x, (g n x.1 - g n x.2) ^ 2 ∂ν) atTop
      (𝓝 (∫ x, (x.1 - x.2) ^ 2 ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun p => 4 * (p.1 ^ 2 + p.2 ^ 2 + 2))
    · intro n
      have h₁ : MemLp (fun p : ℝ × ℝ => g n p.1) 2 ν :=
        (memLp_gridSample (ν.map Prod.fst) _ _ _).comp_of_map measurable_fst.aemeasurable
      have h₂ : MemLp (fun p : ℝ × ℝ => g n p.2) 2 ν :=
        (memLp_gridSample (ν.map Prod.snd) _ _ _).comp_of_map measurable_snd.aemeasurable
      exact (h₁.sub h₂).integrable_sq.aestronglyMeasurable
    · exact ((hx₂.integrable_sq.add hz₂.integrable_sq).add (integrable_const 2)).const_mul 4
    · intro n
      exact .of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hb (x : ℝ) : g n x ^ 2 ≤ 2 * (x ^ 2 + 1) := by
          have hs := mul_self_le_mul_self (abs_nonneg _) (abs_gridValue_mesh n x)
          change |g n x| * |g n x| ≤ _ at hs
          nlinarith [sq_abs (g n x), sq_abs x, sq_nonneg (|x| - 1)]
        nlinarith [hb p.1, hb p.2, sq_nonneg (g n p.1 + g n p.2)]
    · exact .of_forall fun p =>
        ((tendsto_gridValue_mesh p.1).sub (tendsto_gridValue_mesh p.2)).pow 2
  apply tendsto_nhds_unique ((hxlim.dist hzlim).pow 2)
  refine hlim.congr fun n => ?_
  rw [siteApprox, siteApprox, Completion.dist_eq, FlagSpace.dist_def,
    Real.sq_sqrt (Flag.sqDist_nonneg _ _)]
  exact (hν.sqDist_eq_integral V hx hz (monotone_siteMesh n) (monotone_siteMesh n) _ _).symm

/-- In a pair law with scaled logistic marginals the distance of the continuum flags equals
the perfect-pairing scale times the standard logistic root mean square. -/
theorem IsSitePairLaw.dist_siteLimit_of_price {r u v : ℝ} (hr : 0 < r)
    (hfst : ν.map Prod.fst = Logistic.scaledMeasure u)
    (hsnd : ν.map Prod.snd = Logistic.scaledMeasure v)
    (hprice : ∀ b, V.val (pairLines K) (pairLabels (y, b) (z, 0)) = r * Real.softplus (b / r))
    (hhi : ∀ b : ℝ, Tendsto (fun s => V.rootVal (pairLines K) (pairLabels (y, b) (z, 0)) s - s)
      atTop (𝓝 0))
    (hlo : ∀ b : ℝ, Tendsto (V.rootVal (pairLines K) (pairLabels (y, b) (z, 0))) atBot
      (𝓝 (V.val (pairLines K) (pairLabels (y, b) (z, 0))))) :
    dist (V.siteLimit y) (V.siteLimit z) = √(∫ x, x ^ 2 ∂Logistic.measure) * r := by
  have h₁ : MemLp (fun x : ℝ => x) 2 (ν.map Prod.fst) := hfst ▸ Logistic.memLp_scaled_id _
  have h₂ : MemLp (fun x : ℝ => x) 2 (ν.map Prod.snd) := hsnd ▸ Logistic.memLp_scaled_id _
  have hf : MemLp Prod.fst 2 ν := h₁.comp_of_map measurable_fst.aemeasurable
  have hg : MemLp Prod.snd 2 ν := h₂.comp_of_map measurable_snd.aemeasurable
  have hmean : (∫ p, p.2 ∂ν) = 0 := by
    have h := integral_map (f := fun x : ℝ => x) measurable_snd.aemeasurable
      (μ := ν) (by fun_prop)
    rwa [hsnd, Logistic.integral_scaled_id, eq_comm] at h
  have hdiff := hν.map_sub_eq_scaledMeasure V (hf.integrable one_le_two) (hg.integrable one_le_two)
    hmean hr hprice hhi hlo
  have he : (∫ x, (x.1 - x.2) ^ 2 ∂ν) = r ^ 2 * ∫ x, x ^ 2 ∂Logistic.measure := by
    rw [← integral_map (f := fun x : ℝ => x ^ 2)
      (φ := fun p : ℝ × ℝ => p.1 - p.2) (by fun_prop) (by fun_prop), hdiff,
      Logistic.scaledMeasure, integral_map (by fun_prop) (by fun_prop)]
    simp [mul_pow, integral_const_mul]
  rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (V.siteLimit y) (V.siteLimit z)),
    hν.dist_siteLimit_sq V hx hz hf hg, he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le,
    mul_comm]

end Metric

end Cslib.SubspaceExpr.AdditiveSupplierValue
