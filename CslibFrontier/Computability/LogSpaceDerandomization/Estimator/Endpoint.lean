/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Estimates
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RewardBound
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Induction
import CslibFrontier.Computability.LogSpaceDerandomization.RootMetric.Conditioning
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# The estimate of the reward at one vertex

For a base matrix with at most `2 ^ L` vertices, the estimator budget is linear in `L` and the
field size is exponential in `L`. At the primary copy of a vertex in the final stage, the reward
estimate is within `1 / 32` of the solution of `(1 - S) q = e` in at least three quarters of the
environments that retain this copy. The conditioning argument uses the fourth-moment bound of
this estimator with fixed tolerances.

## Main results

* `exists_start_estimate`: the estimates at a vertex.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Sections 7–8 for the estimator and Section 12.2, Lemma 12.2, for conditioning at one vertex
  (preprint, not peer reviewed).
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability Cslib.LogSpaceEstimation
open scoped BigOperators

/-- The task of the reward at a vertex. -/
@[expose] def startTask (P L : ℕ) : VecTask P := ⟨0, L, [], L, .reward⟩

/-- The constants of the estimator, as functions of the logarithm `L`. -/
structure StartParams where
  /-- The loss of precision per rank. -/
  A : ℕ
  /-- The steps of a walk per unit of slack. -/
  walk : ℕ
  /-- The compression floor parameter is two to the negative of this exponent. -/
  ηBits : ℕ
  /-- The second signal is scaled by two to the negative of this exponent. -/
  ζBits : ℕ
  /-- The bins of a stage are not wider than the stage by more than this exponent. -/
  pad : ℕ
  /-- The budget, up to the factor `8 L`. -/
  budget : ℕ
  /-- The logarithm of the field, up to the factor `L`. -/
  field : ℕ

/-- The dyadic floor parameter of the compression. -/
@[expose] noncomputable def StartParams.η (c : StartParams) : ℝ := (2 ^ c.ηBits)⁻¹

/-- The dyadic scale of the second signal. -/
@[expose] noncomputable def StartParams.ζ (c : StartParams) : ℝ := (2 ^ c.ζBits)⁻¹

/-- The parameters of the estimator. -/
@[expose] noncomputable def StartParams.toParams (c : StartParams) (L : ℕ) : EstimatorParams where
  A := c.A
  walk := c.walk
  η := c.η
  ζ := c.ζ
  roof := (1 + c.budget) * L
  pad := c.pad

open Classical in
/-- The constants give a `1 / 32` start estimate on at least three quarters of the retaining
environments, for each primary start copy of each admissible hierarchy. The base potential is
in the unit interval with nonnegative reward, and the prime is in the specified dyadic interval. -/
@[expose] def StartParams.Valid (HP : FourthRootHierarchyParams 16 1 16 32 8)
    (c : StartParams) : Prop :=
  ∀ (L P : ℕ) [Fact P.Prime] (B : HierarchyBase HP), 3 ≤ L → B.n ≤ 2 ^ L →
    2 ^ (c.field * L) < P → P ≤ 2 ^ (c.field * L + 1) →
    ∃ (h0 : B.size 0 ≤ P) (hL : B.size L ≤ P), ∀ (q e : Fin (B.size 0) → ℝ),
      (1 - B.matrix) *ᵥ q = e → 0 ≤ q → q ≤ 1 → 0 ≤ e → ∀ x : Fin (B.size 0),
      let z := B.embed P L hL (primary B x L)
      let R : Finset (Environment P 3) := {σ | (startTask P L).frame.X (copyBase P HP) σ z}
      R.Nonempty ∧ (#{σ ∈ R | 1 / 32 < |q x - (estimates (c.toParams L) B
        (Function.extend (B.embed P 0 h0) e 0) (8 * c.budget * L)).vec (startTask P L) σ z|} : ℝ) ≤
          1 / 4 * #R

/-- The right hand side is at most one if the solution is in the unit interval. -/
private theorem le_one_of_sub_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    {S : Matrix V V ℝ} (hS : ∀ x y, 0 ≤ S x y) {q e : V → ℝ} (hq : (1 - S) *ᵥ q = e) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : e ≤ 1 := by
  rw [← hq, sub_mulVec, one_mulVec]
  exact (sub_le_self _ fun a => sum_nonneg fun b _ => mul_nonneg (hS a b) (hq0 b)).trans hq1

open Classical in
/-- **The estimate at one vertex.** For constants `c` that depend on the hierarchy parameters only:
let `3 ≤ L`, let `S` be a strictly upper triangular, nonnegative, substochastic matrix with at most
`2 ^ L` vertices, let `P` be a prime with `2 ^ (c.field * L) < P ≤ 2 ^ (c.field * L + 1)`, and let
`(1 - S) q = e` with `0 ≤ q ≤ 1` and `0 ≤ e`. Then the vertices of the stages `0` and `L` fit into
the field, and for every vertex `x` some environment retains its primary copy at stage `L`, and at
most a quarter of the environments that retain it have an estimate, at the budget
`8 * c.budget * L`, that differs from `q x` by more than `1 / 32`. -/
theorem exists_start_estimate (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    ∃ c : StartParams, c.Valid HP := by
  obtain ⟨pad, ζBits, ηBits, Cb, A, _, hCb, _, htr⟩ := exists_trusted (HP := HP)
  obtain ⟨walk, hwalk⟩ := exists_contraction_pow_le 3
    (show (0 : ℝ) < ((2 * 256 : ℝ)⁻¹) ^ 4 by norm_num)
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt Cb (by norm_num : (1 : ℝ) < 2)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, HP.m + 1 ≤ 2 ^ r := ⟨HP.m + 1, Nat.lt_two_pow_self.le⟩
  set D : ℕ := 100 + r + 4 * b + 4 * A + 4 * A * stageLag HP.k
  set c : StartParams := ⟨A, walk, ηBits, ζBits, pad, D, 2 + D + r⟩
  refine ⟨c, fun L P _ B h3 hn hP hP' => ?_⟩
  change 2 ^ ((2 + D + r) * L) < P at hP
  change P ≤ 2 ^ ((2 + D + r) * L + 1) at hP'
  have hsize (l : ℕ) (hl : l ≤ L) : B.size l ≤ P := by
    calc B.size l ≤ 2 ^ L * (2 ^ r) ^ l := Nat.mul_le_mul hn (Nat.pow_le_pow_left hr l)
      _ ≤ 2 ^ ((2 + D + r) * L) := by
          rw [← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.mul_le_mul_left r hl])
      _ ≤ P := hP.le
  refine ⟨hsize 0 (Nat.zero_le _), hsize L le_rfl, fun q e hq hq0 hq1 he0 x => ?_⟩
  intro z R
  have he1 := le_one_of_sub_mulVec_eq B.nonneg hq hq0 hq1
  have hroof : 2 ^ ((1 + D) * L) ≤ P :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right L (by omega))).trans hP.le
  let Hz : Horizon P := ⟨(1 + D) * L, 0, hroof, (Fact.out : P.Prime).pos⟩
  have hfit : B.Fits Hz L := ⟨hsize L le_rfl, Nat.le_mul_of_pos_left L (by omega)⟩
  set e₀ : ZMod P → ℝ := Function.extend (B.embed P 0 (hsize 0 (Nat.zero_le _))) e 0
  set M : ℕ := 8 * D * L
  have he₀ (y : ZMod P) : e₀ y ∈ Set.Icc 0 1 := by
    by_cases hy : ∃ a, B.embed P 0 (hsize 0 (Nat.zero_le _)) a = y
    · obtain ⟨a, rfl⟩ := hy
      rw [show e₀ _ = e a from (B.embed P 0 _).injective.extend_apply _ _ _]
      exact ⟨he0 a, he1 a⟩
    · rw [show e₀ y = 0 from Function.extend_apply' _ _ _ hy]
      exact ⟨le_rfl, zero_le_one⟩
  have hbase : copyBase P HP ≠ 0 := by
    intro h
    have h1 := Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).1 h)
    have h2 : 2 ^ r ≤ 2 ^ ((2 + D + r) * L) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    omega
  have hready : (startTask P L).Ready (c.toParams L) B Hz M :=
    ⟨hbase, le_rfl, hfit, le_rfl, le_of_eq (show 8 * L + 8 * D * L = 8 * ((1 + D) * L) by ring),
      fun _ hi => by simp [startTask] at hi⟩
  have htrust := (htr P B e₀ Hz (c.toParams L) rfl rfl rfl le_rfl hwalk he₀
    (fun l hl y => rewardVec_mem_Icc hl _ hq hq0 hq1 he0 y) M).vec _ hready
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hdens : (R.dens : ℝ) = gridMass P L := by
    have h := density (P := P) (0 : Fin 3) (side P L) (side_le P _)
      (CopyPadding.identifier (copyBase P HP) [] z)
    rw [gridMass, ← h]
    congr 2
    ext σ
    simp only [R, mem_filter, mem_univ, true_and]
    exact Iff.rfl
  have hpos : (0 : ℝ) < R.dens := hdens ▸ gridMass_pos L
  have hne : R.Nonempty := Finset.dens_pos.1 (by exact_mod_cast hpos)
  refine ⟨hne, ?_⟩
  have hcard : (0 : ℝ) < #R := by exact_mod_cast hne.card_pos
  have hfar := sub_rewardVec_mem_Icc hfit (hsize 0 (Nat.zero_le _)) hq hq0 hq1 x
  have hbias : (B.n : ℝ) * ((2 : ℝ) ^ 3)⁻¹ ^ L ≤ 1 / 64 := by
    have h1 : (B.n : ℝ) ≤ 2 ^ L := by exact_mod_cast hn
    calc (B.n : ℝ) * ((2 : ℝ) ^ 3)⁻¹ ^ L ≤ (2 : ℝ) ^ L * ((2 : ℝ) ^ 3)⁻¹ ^ L := by gcongr
      _ = ((4 : ℝ)⁻¹) ^ L := by
          rw [← mul_pow]
          norm_num
      _ ≤ 4⁻¹ ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h3
      _ = 1 / 64 := by norm_num
  set w : ZMod P → ℝ := (startTask P L).truth B e₀
  set E := (estimates (c.toParams L) B e₀ M).vec (startTask P L)
  have htail := retained_vertex_tail_le (p := 4) (N := (P : ℝ)) (u := rate L)
    (X := (startTask P L).frame.X (copyBase P HP)) (mul_pos hP0 (rate_pos L))
    (fun σ y => w y - E σ y) z hne (η := 1 / 64) (by norm_num)
  have hsub : #{σ ∈ R | 1 / 32 < |q x - E σ z|} ≤ #{σ ∈ R | 1 / 64 < |w z - E σ z|} := by
    refine card_le_card fun σ hσ => ?_
    obtain ⟨hσR, hσ'⟩ := mem_filter.1 hσ
    have h2 : |q x - w z| ≤ 1 / 64 := (abs_of_nonneg hfar.1).trans_le (hfar.2.trans hbias)
    exact mem_filter.2 ⟨hσR, by linarith [abs_sub_le (q x) (w z) (E σ z)]⟩
  have hallow : (P : ℝ) * (Cb * allowance A M ((startTask P L).rank HP.k) L L) ^ 4 ≤
      1 / 4 * (1 / 64) ^ 4 := by
    have hPr : (P : ℝ) ≤ (2 : ℝ) ^ ((2 + D + r) * L + 1) := by exact_mod_cast hP'
    have hCbp : 0 < Cb := by linarith
    have hrank : (startTask P L).rank HP.k = 1 + stageLag HP.k * L := rfl
    have hM : (M : ℝ) = 8 * D * L := by
      simp only [M]
      push_cast
      ring
    have hD : (D : ℝ) = 100 + r + 4 * b + 4 * A + 4 * A * stageLag HP.k := by
      simp only [D]
      push_cast
      ring
    have hexp : (((2 + D + r) * L + 1 : ℕ) : ℝ) + 4 * (b + (2 * (L : ℝ) + 2 * L +
        A * ((startTask P L).rank HP.k : ℕ) - M / 16)) ≤ -26 := by
      rw [hrank, hM]
      push_cast
      rw [show (2 + (D : ℝ) + r) * L + 1 + 4 * (b + (2 * L + 2 * L +
        A * (1 + stageLag HP.k * L) - 8 * D * L / 16)) = (2 + r - D) * L + 1 + 4 * b + 16 * L +
        4 * A + 4 * A * stageLag HP.k * L by ring, hD]
      cast_nlinarith
    rw [allowance_eq]
    generalize ((2 + D + r) * L + 1 : ℕ) = k₁ at hPr hexp
    generalize 2 * (L : ℝ) + 2 * L + A * ((startTask P L).rank HP.k : ℕ) - M / 16 = e at hexp ⊢
    real_log [hPr, hb.le]
  have hratio : (P : ℝ) * rate L / R.dens ≤ P := by
    rw [div_le_iff₀ hpos, hdens]
    exact mul_le_mul_of_nonneg_left (rate_le_gridMass L) hP0.le
  have hfin : (#{σ ∈ R | 1 / 64 < |w z - E σ z|} : ℝ) / #R ≤ 1 / 4 := by
    refine htail.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    exact (mul_le_mul hratio htrust (vertexNormPow_nonneg
      (mul_pos hP0 (rate_pos L)).le _) hP0.le).trans hallow
  rw [div_le_iff₀ hcard] at hfin
  exact (Nat.cast_le.2 hsub).trans hfin

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
