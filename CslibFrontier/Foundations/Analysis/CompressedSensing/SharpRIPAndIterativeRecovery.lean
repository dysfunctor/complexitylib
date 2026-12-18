/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence
public import CslibFrontier.Init
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp `1 / √2` RIP Theorem, Exact `1 / √2` Counterexamples, IHT, and CoSaMP

Strictly zero-`Complex` (`assert_not_exists Complex`) resolution of the sharp `δ_{2s} = 1 / √2`
Restricted Isometry Property (RIP) threshold and greedy iterative sparse recovery on `Fin N → ℝ`:

1. **RIP restricted-adjoint operator bounds:** monotonicity (`HasRIP.mono`), off-diagonal
   restricted-adjoint contraction (`HasRIP.restricted_adj_sub_le`), and adjoint noise amplification
   (`HasRIP.restricted_adj_noise_le`) ([FoucartRauhut2013]).
2. **Sparse polytope decomposition (`exists_sparse_polytope_convex_comb`):** convex decomposition
   of `{v : Fin N → ℝ | l1Norm v ≤ k β ∧ ∀ j, |v j| ≤ β}` (`B₁(k β) ∩ B_∞(β)`) into `k`-sparse
   `{0, β, -β}` vertices ([CaiZhang2014], Lemma 1.1).
3. **Sharp `δ_{2s} < 1 / √2` robust NSP and Basis Pursuit recovery:** `ℓ₂`-robust NSP
   (`cai_zhang_rip_robustNSP`) via skew polarization at `c = √2 - 1`, yielding exact uniform Basis
   Pursuit recovery (`cai_zhang_exact_basisPursuit`), the noiseless `t = 2` case of [CaiZhang2014],
   Theorem 2.1, and instance-optimal stable/noisy `ℓ₂` and `ℓ₁` recovery
   (`cai_zhang_noisy_basisPursuit_l2`). The noisy result is after that theorem and is not its
   `t = 2` case: it has the same threshold but different error constants, and only the `ℓ₂`
   constraint with radius equal to the noise bound.
4. **Exact `δ_{2s} = 1 / √2` and `1 / √2 + ε` counterexamples:** explicit `(4s - 1) × (4s)`
   Helmert-coupled matrices (`daviesGribonvalMatrix`, `daviesGribonvalShifted`) demonstrating
   non-unique Basis Pursuit recovery at exact `δ_{2s} = 1 / √2`
   (`daviesGribonvalMatrix_sharp_failure`) and strict `ℓ₁`-norm failure at `δ_{2s} ≤ 1 / √2 + ε`
   for every `s ≥ 1` and `ε > 0` (`daviesGribonvalPerturbed_strict_failure`)
   ([DaviesGribonval2009], [CaiZhang2014], Theorem 2.2).
5. **Iterative Hard Thresholding (`IHT`) and `CoSaMP` finite-step contraction:** noncomputable
   specifications (`hardThreshold`, `ihtStep`, `ihtIter`, `cosampStep`, `cosampIter`) with explicit
   geometric contraction for strictly `s`-sparse signals under `δ_{3s} < 1 / 2`
   (`ihtIter_contraction`; [BlumensathDavies2009], [FoucartRauhut2013]) and
   `2 δ_{4s}² + 3 δ_{4s} < 1` (`cosampIter_contraction`; [NeedellTropp2009], [FoucartRauhut2013]).

## Design notes

* `hardThreshold`, `ihtStep`, `ihtIter`, `cosampStep`, and `cosampIter` are `noncomputable`
  mathematical specifications over `ℝ` built on `topSupport` and `leastSquaresOnSupport`, not
  executable algorithms or runtime bounds.
* `ihtIter_contraction` and `cosampIter_contraction` establish explicit finite-step contraction
  bounds for strictly `s`-sparse target signals under bounded additive measurement noise (rather
  than compressible signals with an additional tail error term `σ_s(x)₁`). The RIP thresholds
  `δ_{3s} < 1 / 2` and `2 δ_{4s}² + 3 δ_{4s} < 1` strictly improve on the original constants in
  [BlumensathDavies2009] and [NeedellTropp2009].

## Main definitions

* `Cslib.CompressedSensing.caiZhangRho`, `Cslib.CompressedSensing.caiZhangTau`: explicit
  `ℓ₂`-robust NSP contraction and stability parameters for `δ < 1 / √2`.
* `Cslib.CompressedSensing.daviesGribonvalShifted`,
  `Cslib.CompressedSensing.daviesGribonvalMatrix`: `(4s - 1) × (4s)` Helmert-coupled
  counterexample matrices.
* `Cslib.CompressedSensing.hardThreshold`, `Cslib.CompressedSensing.ihtStep`,
  `Cslib.CompressedSensing.ihtIter`: hard thresholding and `IHT` iteration specification.
* `Cslib.CompressedSensing.cosampStep`, `Cslib.CompressedSensing.cosampIter`,
  `Cslib.CompressedSensing.cosampRho`, `Cslib.CompressedSensing.cosampNoiseStep`: `CoSaMP`
  iteration specification and contraction/noise parameters.

## Main results

* `Cslib.CompressedSensing.HasRIP.mono`, `Cslib.CompressedSensing.HasRIP.restricted_adj_sub_le`,
  `Cslib.CompressedSensing.HasRIP.restricted_adj_noise_le`: RIP monotonicity and restricted-adjoint
  perturbation/noise bounds ([FoucartRauhut2013]).
* `Cslib.CompressedSensing.exists_sparse_polytope_convex_comb`: sparse polytope decomposition
  ([CaiZhang2014], Lemma 1.1).
* `Cslib.CompressedSensing.cai_zhang_rip_robustNSP`,
  `Cslib.CompressedSensing.cai_zhang_exact_basisPursuit`: sharp `δ_{2s} < 1 / √2` robust NSP, and
  the exact Basis Pursuit recovery it implies ([CaiZhang2014], Theorem 2.1, noiseless, `t = 2`).
* `Cslib.CompressedSensing.cai_zhang_noisy_basisPursuit_l2`: stable and noisy Basis Pursuit
  recovery for `δ_{2s} < 1 / √2`, after [CaiZhang2014], Theorem 2.1, with different error constants.
* `Cslib.CompressedSensing.daviesGribonvalMatrix_sharp_failure`,
  `Cslib.CompressedSensing.daviesGribonvalPerturbed_strict_failure`: exact `1 / √2` and
  `1 / √2 + ε` sharpness counterexamples ([DaviesGribonval2009], [CaiZhang2014], Theorem 2.2).
* `Cslib.CompressedSensing.ihtIter_contraction`: `IHT` finite-step geometric contraction for
  strictly `s`-sparse signals under `δ_{3s} < 1 / 2` ([BlumensathDavies2009], [FoucartRauhut2013]).
* `Cslib.CompressedSensing.cosampIter_contraction`: `CoSaMP` finite-step geometric contraction for
  strictly `s`-sparse signals under `2 δ_{4s}² + 3 δ_{4s} < 1` ([NeedellTropp2009],
  [FoucartRauhut2013]).

## References

* [BlumensathDavies2009]
* [CaiZhang2014]
* [DaviesGribonval2009]
* [FoucartRauhut2013]
* [NeedellTropp2009]
-/

assert_not_exists Complex

public section

namespace Cslib.CompressedSensing

open Finset
open scoped BigOperators

/-! ### 0. Private vector and norm plumbing -/

private lemma l2NormSq_neg {N : ℕ} (x : Fin N → ℝ) : l2NormSq (-x) = l2NormSq x := by
  simp only [l2NormSq, Pi.neg_apply, neg_sq]

private lemma l2NormSq_smul {N : ℕ} (c : ℝ) (x : Fin N → ℝ) :
    l2NormSq (c • x) = c ^ 2 * l2NormSq x := by
  simp only [l2NormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

private lemma mulVec_adjoint {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (w : Fin N → ℝ) (e : Fin m → ℝ) :
    ∑ j : Fin N, w j * A.transpose.mulVec e j = ∑ i : Fin m, A.mulVec w i * e i := by
  sum_ring [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

private lemma sum_restrictSupport_mul {N : ℕ} (S : Finset (Fin N)) (x y : Fin N → ℝ) :
    ∑ j : Fin N, restrictSupport S x j * y j = ∑ j ∈ S, x j * y j := by
  simp only [restrictSupport]
  have h : ∀ j : Fin N, (if j ∈ S then x j else 0) * y j = if j ∈ S then x j * y j else 0 := by
    intro j
    split_ifs <;> ring
  simp_rw [h, Finset.sum_ite_mem, Finset.univ_inter]

private lemma l2NormSq_add_disjoint {N : ℕ} {x y : Fin N → ℝ}
    (hdisj : ∀ j : Fin N, x j * y j = 0) :
    l2NormSq (x + y) = l2NormSq x + l2NormSq y := by
  simp only [l2NormSq, Pi.add_apply]
  have h : ∀ j : Fin N, (x j + y j) ^ 2 = x j ^ 2 + y j ^ 2 := fun j => by
    have hj := hdisj j
    nlinarith
  simp_rw [h, Finset.sum_add_distrib]

private lemma l2Norm_mono_subset {N : ℕ} {S T : Finset (Fin N)} (hST : S ⊆ T) (x : Fin N → ℝ) :
    l2Norm (restrictSupport S x) ≤ l2Norm (restrictSupport T x) := by
  rw [l2Norm, l2Norm]
  refine Real.sqrt_le_sqrt ?_
  rw [l2NormSq_restrictSupport_eq, l2NormSq_restrictSupport_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ => sq_nonneg _

/-! ### 1. Basic RIP monotonicity and restricted-adjoint perturbation lemmas -/

/-- Monotonicity of the Restricted Isometry Property in sparsity order and RIP constant. -/
theorem HasRIP.mono {m N s₁ s₂ : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ₁ δ₂ : ℝ}
    (hrip : HasRIP A s₂ δ₁) (hs : s₁ ≤ s₂) (hδ : δ₁ ≤ δ₂) :
    HasRIP A s₁ δ₂ := by
  obtain ⟨hδ₁, hbound⟩ := hrip
  refine ⟨hδ₁.trans hδ, fun x ⟨S, hS, h0⟩ => ?_⟩
  obtain ⟨hlo, hhi⟩ := hbound x ⟨S, hS.trans hs, h0⟩
  have hnn : 0 ≤ l2NormSq x := l2NormSq_nonneg x
  constructor <;> nlinarith

private lemma l2NormSq_polarization {N : ℕ} (u v : Fin N → ℝ) :
    l2NormSq (u + v) - l2NormSq (u - v) = 4 * ∑ j : Fin N, u j * v j ∧
      l2NormSq (u + v) + l2NormSq (u - v) = 2 * (l2NormSq u + l2NormSq v) := by
  constructor
  · sum_ring [l2NormSq, Pi.add_apply, Pi.sub_apply]
  · sum_ring [l2NormSq, Pi.add_apply, Pi.sub_apply]

private lemma inner_sub_mulVec_eq_restrict {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (S : Finset (Fin N)) (u : Fin N → ℝ) (t : ℝ) :
    let w := restrictSupport S (u - A.transpose.mulVec (A.mulVec u))
    let v := t • w
    ∑ j : Fin N, u j * v j - ∑ i : Fin m, A.mulVec u i * A.mulVec v i = t * l2NormSq w := by
  intro w v
  have h2 : ∑ i : Fin m, A.mulVec u i * A.mulVec v i =
      ∑ j : Fin N, v j * A.transpose.mulVec (A.mulVec u) j := by
    rw [mulVec_adjoint]
    sum_ring
  have h3 : l2NormSq w = ∑ j : Fin N, w j * (u - A.transpose.mulVec (A.mulVec u)) j := by
    rw [l2NormSq_restrictSupport_eq, sum_restrictSupport_mul]
    sum_ring
  rw [h2, h3]
  sum_ring [v, Pi.smul_apply, Pi.sub_apply]

/-- **RIP restricted-adjoint contraction** ([FoucartRauhut2013]): `‖(u - Aᵀ A u)_S‖₂ ≤ δ ‖u‖₂`
when `S ∪ supp(u)` fits inside a set `W` of size `≤ K`. -/
theorem HasRIP.restricted_adj_sub_le {m N K : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ : ℝ}
    (hrip : HasRIP A K δ) (S : Finset (Fin N)) (u : Fin N → ℝ)
    (hcard : ∃ W : Finset (Fin N), W.card ≤ K ∧ S ⊆ W ∧ ∀ j : Fin N, j ∉ W → u j = 0) :
    l2Norm (restrictSupport S (u - A.transpose.mulVec (A.mulVec u))) ≤ δ * l2Norm u := by
  obtain ⟨hδ, hripB⟩ := hrip
  obtain ⟨W, hWK, hSW, huW⟩ := hcard
  set w := restrictSupport S (u - A.transpose.mulVec (A.mulVec u))
  have hwW : ∀ j : Fin N, j ∉ W → w j = 0 := fun j hj => by
    have hjS : j ∉ S := fun h => hj (hSW h)
    simp only [w, restrictSupport, hjS, ↓reduceIte]
  by_cases hw0 : l2Norm w = 0
  · rw [hw0]
    exact mul_nonneg hδ (l2Norm_nonneg u)
  by_cases hu0 : l2Norm u = 0
  · have hu_eq : u = 0 := (l2Norm_eq_zero_iff u).mp hu0
    have hw_eq : w = 0 := funext fun j => by
      simp only [w, hu_eq, Matrix.mulVec_zero, sub_self, restrictSupport, Pi.zero_apply, ite_self]
    rw [hw_eq, (l2Norm_eq_zero_iff 0).mpr rfl]
    exact mul_nonneg hδ (l2Norm_nonneg u)
  have hw_pos : 0 < l2Norm w := lt_of_le_of_ne (l2Norm_nonneg w) (Ne.symm hw0)
  have hu_pos : 0 < l2Norm u := lt_of_le_of_ne (l2Norm_nonneg u) (Ne.symm hu0)
  let t : ℝ := l2Norm u / l2Norm w
  let v : Fin N → ℝ := t • w
  have hv_normSq : l2NormSq v = l2NormSq u := by
    rw [l2NormSq_smul]
    simp only [t, div_pow, l2Norm_sq]
    have hwnz : l2NormSq w ≠ 0 := fun h => hw0 (by rw [l2Norm, h, Real.sqrt_zero])
    field_simp [hwnz]
  have hsp_add : IsSparse K (u + v) :=
    ⟨W, hWK, fun j hj => by simp only [v, Pi.add_apply, Pi.smul_apply, huW j hj, hwW j hj,
      smul_zero, add_zero]⟩
  have hsp_sub : IsSparse K (u - v) :=
    ⟨W, hWK, fun j hj => by simp only [v, Pi.sub_apply, Pi.smul_apply, huW j hj, hwW j hj,
      smul_zero, sub_zero]⟩
  have hlo := (hripB (u + v) hsp_add).1
  have hhi := (hripB (u - v) hsp_sub).2
  obtain ⟨hpol_x, hpol_sum⟩ := l2NormSq_polarization u v
  have hpol_Ax := (l2NormSq_polarization (A.mulVec u) (A.mulVec v)).1
  rw [← Matrix.mulVec_add, ← Matrix.mulVec_sub] at hpol_Ax
  have hinner_diff := inner_sub_mulVec_eq_restrict A S u t
  have hbound4 : 4 * (t * l2NormSq w) ≤ 4 * δ * l2NormSq u := by nlinarith
  have htw : t * l2NormSq w = l2Norm u * l2Norm w := by
    simp only [t, ← l2Norm_sq w]
    field_simp [hw_pos.ne']
  rw [htw, ← l2Norm_sq u] at hbound4
  nlinarith

/-- **RIP restricted-adjoint noise bound** ([FoucartRauhut2013]): `‖(Aᵀ e)_S‖₂ ≤ √(1 + δ) ‖e‖₂`
for `S.card ≤ K`. -/
theorem HasRIP.restricted_adj_noise_le {m N K : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ : ℝ}
    (hrip : HasRIP A K δ) {S : Finset (Fin N)} (hS : S.card ≤ K) (e : Fin m → ℝ) :
    l2Norm (restrictSupport S (A.transpose.mulVec e)) ≤ Real.sqrt (1 + δ) * l2Norm e := by
  obtain ⟨hδ, hripB⟩ := hrip
  set w := restrictSupport S (A.transpose.mulVec e)
  have hwsp : IsSparse K w := ⟨S, hS, fun j hj => by simp only [w, restrictSupport, hj, ↓reduceIte]⟩
  have hAw : l2Norm (A.mulVec w) ≤ Real.sqrt (1 + δ) * l2Norm w := by
    rw [l2Norm, l2Norm, ← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 1 + δ)]
    exact Real.sqrt_le_sqrt (hripB w hwsp).2
  have hsq : l2NormSq w = ∑ i : Fin m, A.mulVec w i * e i := by
    rw [← mulVec_adjoint, sum_restrictSupport_mul, l2NormSq_restrictSupport_eq]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hcs : l2NormSq w ≤ l2Norm (A.mulVec w) * l2Norm e := by
    rw [hsq]
    exact (le_abs_self _).trans (abs_sum_mul_le_sqrt Finset.univ (A.mulVec w) e)
  have hle : l2Norm w ^ 2 ≤ (Real.sqrt (1 + δ) * l2Norm e) * l2Norm w := by
    rw [l2Norm_sq]
    nlinarith [l2Norm_nonneg e]
  by_cases hw0 : l2Norm w = 0
  · rw [hw0]
    exact mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg e)
  · have hw_pos : 0 < l2Norm w := lt_of_le_of_ne (l2Norm_nonneg w) (Ne.symm hw0)
    nlinarith

/-! ### 2. Cai–Zhang sparse convex representation of the polytope `B₁(k β) ∩ B_∞(β)` -/

private lemma abs_add_signed_step {x t : ℝ} (ht : 0 ≤ t) :
    |x + t * (if 0 ≤ x then (1 : ℝ) else -1)| = |x| + t := by
  split_ifs with h
  · rw [mul_one, abs_of_nonneg h, abs_of_nonneg (by linarith)]
  · rw [abs_of_neg (not_le.mp h), abs_of_neg (by linarith)]
    ring

private lemma abs_sub_signed_step {x t : ℝ} (ht : t ≤ |x|) :
    |x - t * (if 0 ≤ x then (1 : ℝ) else -1)| = |x| - t := by
  split_ifs with h
  · rw [abs_of_nonneg h] at ht ⊢
    rw [mul_one, abs_of_nonneg (by linarith)]
  · rw [abs_of_neg (not_le.mp h)] at ht ⊢
    rw [abs_of_nonpos (by linarith)]
    ring

private lemma l1Norm_eq_two_add_rest {N : ℕ} {i j : Fin N} (hij : i ≠ j) (w : Fin N → ℝ) :
    l1Norm w = |w i| + |w j| + ∑ r ∈ (Finset.univ.erase i).erase j, |w r| := by
  have h1 := (Finset.add_sum_erase Finset.univ (fun r => |w r|) (Finset.mem_univ i)).symm
  have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have h2 := (Finset.add_sum_erase (Finset.univ.erase i) (fun r => |w r|) hjmem).symm
  rw [l1Norm, h1, h2]
  ring

private lemma l1Norm_pair_update_eq {N : ℕ} {i j : Fin N} (hij : i ≠ j) {v v₁ : Fin N → ℝ}
    (hrest : ∀ r : Fin N, r ≠ i → r ≠ j → v₁ r = v r)
    (hsum : |v₁ i| + |v₁ j| = |v i| + |v j|) :
    l1Norm v₁ = l1Norm v := by
  rw [l1Norm_eq_two_add_rest hij v₁, l1Norm_eq_two_add_rest hij v, hsum]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
  have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1
  rw [hrest r hri hrj]

/-- Single pair-rounding step reducing the fractional coordinate count while preserving `ℓ₁` norm,
coordinatewise `ℓ_∞` bound, and support inside `D`. -/
private lemma pair_round_step {N : ℕ} {β : ℝ} (D : Finset (Fin N))
    (v : Fin N → ℝ) (hsupp : ∀ j : Fin N, j ∉ D → v j = 0)
    (hlinf : ∀ j : Fin N, |v j| ≤ β)
    {i j : Fin N} (hij : i ≠ j)
    (hi0 : 0 < |v i|) (hiβ : |v i| < β) (hj0 : 0 < |v j|) (hjβ : |v j| < β) :
    ∃ (v₁ : Fin N → ℝ) (t : ℝ), 0 < t ∧
      (∀ r : Fin N, r ≠ i → r ≠ j → v₁ r = v r) ∧
      v₁ i = v i + t * (if 0 ≤ v i then 1 else -1) ∧
      v₁ j = v j - t * (if 0 ≤ v j then 1 else -1) ∧
      (∀ r : Fin N, r ∉ D → v₁ r = 0) ∧
      l1Norm v₁ = l1Norm v ∧
      (∀ r : Fin N, |v₁ r| ≤ β) ∧
      (∀ r : Fin N, 0 < |v₁ r| → |v₁ r| < β → 0 < |v r| ∧ |v r| < β) ∧
      (|v₁ i| = β ∨ v₁ j = 0) := by
  let t : ℝ := min (β - |v i|) |v j|
  have ht_pos : 0 < t := lt_min (by linarith) hj0
  have ht_le1 : t ≤ β - |v i| := min_le_left _ _
  have ht_le2 : t ≤ |v j| := min_le_right _ _
  let v₁ : Fin N → ℝ := fun r =>
    if r = i then v i + t * (if 0 ≤ v i then 1 else -1)
    else if r = j then v j - t * (if 0 ≤ v j then 1 else -1) else v r
  have hv₁i : |v₁ i| = |v i| + t := by
    simp only [v₁, ↓reduceIte]
    exact abs_add_signed_step ht_pos.le
  have hv₁j : |v₁ j| = |v j| - t := by
    simp only [v₁, ite_eq_right hij.symm, ↓reduceIte]
    exact abs_sub_signed_step ht_le2
  have hiD : i ∈ D := by
    by_contra h
    rw [hsupp i h, abs_zero] at hi0
    exact lt_irrefl 0 hi0
  have hjD : j ∈ D := by
    by_contra h
    rw [hsupp j h, abs_zero] at hj0
    exact lt_irrefl 0 hj0
  have hv₁rest : ∀ r : Fin N, r ≠ i → r ≠ j → v₁ r = v r := fun r hri hrj => by
    simp only [v₁, ite_eq_right hri, ite_eq_right hrj]
  refine ⟨v₁, t, ht_pos, hv₁rest, by simp only [v₁, ↓reduceIte],
    by simp only [v₁, ite_eq_right hij.symm, ↓reduceIte],
    fun r hr => by
      rw [hv₁rest r (fun h => hr (h ▸ hiD)) (fun h => hr (h ▸ hjD)), hsupp r hr],
    l1Norm_pair_update_eq hij hv₁rest (by linarith), ?_, ?_, ?_⟩
  · intro r
    by_cases hri : r = i
    · subst hri
      linarith [hv₁i]
    · by_cases hrj : r = j
      · subst hrj
        linarith [hv₁j]
      · simp only [v₁, ite_eq_right hri, ite_eq_right hrj]
        exact hlinf r
  · intro r hr0 hrβ
    by_cases hri : r = i
    · subst hri
      exact ⟨hi0, hiβ⟩
    · by_cases hrj : r = j
      · subst hrj
        exact ⟨hj0, hjβ⟩
      · simp only [v₁, ite_eq_right hri, ite_eq_right hrj] at hr0 hrβ
        exact ⟨hr0, hrβ⟩
  · rcases le_total (β - |v i|) |v j| with hle | hle
    · left
      rw [hv₁i]
      simp only [t, min_eq_left hle]
      ring
    · right
      exact abs_eq_zero.mp (by rw [hv₁j, show t = |v j| from min_eq_right hle, sub_self])

private lemma card_frac_lt_of_drop {N : ℕ} {β : ℝ} {w v' : Fin N → ℝ} {i j : Fin N}
    (hiF : i ∈ Finset.univ.filter fun r : Fin N => 0 < |w r| ∧ |w r| < β)
    (hjF : j ∈ Finset.univ.filter fun r : Fin N => 0 < |w r| ∧ |w r| < β)
    (hsub : ∀ r : Fin N, 0 < |v' r| → |v' r| < β → 0 < |w r| ∧ |w r| < β)
    (hdrop : |v' i| = β ∨ v' j = 0) :
    (Finset.univ.filter fun r : Fin N => 0 < |v' r| ∧ |v' r| < β).card <
      (Finset.univ.filter fun r : Fin N => 0 < |w r| ∧ |w r| < β).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro r hr
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hsub r h1 h2⟩
  · intro heq
    rcases hdrop with hd | hd
    · have hi' : i ∈ Finset.univ.filter fun r : Fin N => 0 < |v' r| ∧ |v' r| < β := heq ▸ hiF
      linarith [(Finset.mem_filter.mp hi').2.2]
    · have hj' : j ∈ Finset.univ.filter fun r : Fin N => 0 < |v' r| ∧ |v' r| < β := heq ▸ hjF
      have h0 := (Finset.mem_filter.mp hj').2.1
      rw [hd, abs_zero] at h0
      exact lt_irrefl 0 h0

private lemma sparse_polytope_vertex_ok {N k : ℕ} {β : ℝ} (hβpos : 0 < β)
    (D : Finset (Fin N)) (w : Fin N → ℝ) (hwD : ∀ j : Fin N, j ∉ D → w j = 0)
    (hval : ∀ j : Fin N, w j = 0 ∨ w j = β ∨ w j = -β)
    (hcard : (Finset.univ.filter fun j : Fin N => |w j| = β).card ≤ k) :
    IsSparse k w ∧ (∀ j : Fin N, j ∉ D → w j = 0) ∧
      (∀ j : Fin N, w j = 0 ∨ w j = β ∨ w j = -β) ∧ l2NormSq w ≤ (k : ℝ) * β ^ 2 := by
  classical
  set E := Finset.univ.filter fun j : Fin N => |w j| = β
  have hsp : IsSparse k w := by
    refine ⟨E, hcard, fun j hj => ?_⟩
    rcases hval j with h0 | h1 | h2
    · exact h0
    · exfalso
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [h1, abs_of_pos hβpos]⟩)
    · exfalso
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [h2, abs_neg, abs_of_pos hβpos]⟩)
  have hl2 : l2NormSq w ≤ (k : ℝ) * β ^ 2 := by
    have hterm : ∀ j : Fin N, w j ^ 2 = if j ∈ E then β ^ 2 else 0 := fun j => by
      by_cases hj : j ∈ E
      · rw [ite_eq_left hj, ← sq_abs, (Finset.mem_filter.mp hj).2]
      · rw [ite_eq_right hj]
        rcases hval j with h0 | h1 | h2
        · rw [h0]
          ring
        · exfalso
          exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [h1, abs_of_pos hβpos]⟩)
        · exfalso
          exact hj (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, by rw [h2, abs_neg, abs_of_pos hβpos]⟩)
    simp only [l2NormSq, hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul]
    have hck : (E.card : ℝ) ≤ (k : ℝ) := by cast_linarith
    exact mul_le_mul_of_nonneg_right hck (sq_nonneg β)
  exact ⟨hsp, hwD, hval, hl2⟩

private lemma eq_zero_or_pm_of_not_frac {β x : ℝ} (hβpos : 0 < β) (hle : |x| ≤ β)
    (hnot : ¬ (0 < |x| ∧ |x| < β)) : x = 0 ∨ x = β ∨ x = -β := by
  rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
  · exact Or.inl (abs_eq_zero.mp h0.symm)
  · rcases eq_or_lt_of_le hle with hβeq | hlt
    · rcases (abs_eq hβpos.le).mp hβeq with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
    · exact absurd ⟨hpos, hlt⟩ hnot

private lemma polytope_card_one_vertices {N k : ℕ} {β : ℝ} (hβpos : 0 < β)
    (D : Finset (Fin N)) (w : Fin N → ℝ) {j₀ : Fin N}
    (hj₀D : j₀ ∈ D) (hj₀notE : j₀ ∉ Finset.univ.filter fun j : Fin N => |w j| = β)
    (hEcard_lt : (Finset.univ.filter fun j : Fin N => |w j| = β).card < k)
    (hwD : ∀ j : Fin N, j ∉ D → w j = 0)
    (hother_val : ∀ r : Fin N, r ≠ j₀ → w r = 0 ∨ w r = β ∨ w r = -β) :
    let u₁ : Fin N → ℝ := fun r => if r = j₀ then (if 0 ≤ w j₀ then β else -β) else w r
    let u₂ : Fin N → ℝ := fun r => if r = j₀ then 0 else w r
    (IsSparse k u₁ ∧ (∀ j, j ∉ D → u₁ j = 0) ∧
        (∀ j, u₁ j = 0 ∨ u₁ j = β ∨ u₁ j = -β) ∧ l2NormSq u₁ ≤ (k : ℝ) * β ^ 2) ∧
      (IsSparse k u₂ ∧ (∀ j, j ∉ D → u₂ j = 0) ∧
        (∀ j, u₂ j = 0 ∨ u₂ j = β ∨ u₂ j = -β) ∧ l2NormSq u₂ ≤ (k : ℝ) * β ^ 2) := by
  classical
  set E := Finset.univ.filter fun j : Fin N => |w j| = β
  intro u₁ u₂
  refine ⟨sparse_polytope_vertex_ok (k := k) hβpos D u₁ ?_ ?_ ?_,
    sparse_polytope_vertex_ok (k := k) hβpos D u₂ ?_ ?_ ?_⟩
  · intro r hr
    simp only [u₁, ite_eq_right (show r ≠ j₀ from fun h => hr (h ▸ hj₀D)), hwD r hr]
  · intro r
    by_cases hr : r = j₀
    · subst hr
      simp only [u₁, ↓reduceIte]
      split_ifs <;> tauto
    · simp only [u₁, ite_eq_right hr]
      exact hother_val r hr
  · have hsub : (Finset.univ.filter fun j : Fin N => |u₁ j| = β) ⊆ insert j₀ E := by
      intro r hr
      by_cases hr0 : r = j₀
      · exact Finset.mem_insert.mpr (Or.inl hr0)
      · have heq := (Finset.mem_filter.mp hr).2
        simp only [u₁, ite_eq_right hr0] at heq
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩))
    finset_card
  · intro r hr
    by_cases hr0 : r = j₀
    · subst hr0
      simp only [u₂, ↓reduceIte]
    · simp only [u₂, ite_eq_right hr0, hwD r hr]
  · intro r
    by_cases hr : r = j₀
    · subst hr
      left
      simp only [u₂, ↓reduceIte]
    · simp only [u₂, ite_eq_right hr]
      exact hother_val r hr
  · refine (Finset.card_le_card (t := E) fun r hr => ?_).trans (Nat.le_of_lt hEcard_lt)
    have heq := (Finset.mem_filter.mp hr).2
    by_cases hr0 : r = j₀
    · subst hr0
      simp only [u₂, ↓reduceIte, abs_zero] at heq
      linarith
    · simp only [u₂, ite_eq_right hr0] at heq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩

private lemma exists_sparse_polytope_card_one {N k : ℕ} {β : ℝ} (hβpos : 0 < β)
    (D : Finset (Fin N)) (w : Fin N → ℝ)
    (hm1 : (Finset.univ.filter fun j : Fin N => 0 < |w j| ∧ |w j| < β).card = 1)
    (hwD : ∀ j : Fin N, j ∉ D → w j = 0) (hwl1 : l1Norm w ≤ (k : ℝ) * β)
    (hwlinf : ∀ j : Fin N, |w j| ≤ β) :
    ∃ (L : ℕ) (lam : Fin L → ℝ) (u : Fin L → Fin N → ℝ),
      (∀ ℓ, 0 ≤ lam ℓ) ∧ (∑ ℓ : Fin L, lam ℓ) = 1 ∧ (∑ ℓ : Fin L, lam ℓ • u ℓ) = w ∧
      ∀ ℓ : Fin L, IsSparse k (u ℓ) ∧ (∀ j : Fin N, j ∉ D → u ℓ j = 0) ∧
        (∀ j : Fin N, u ℓ j = 0 ∨ u ℓ j = β ∨ u ℓ j = -β) ∧ l2NormSq (u ℓ) ≤ (k : ℝ) * β ^ 2 := by
  classical
  set F := Finset.univ.filter fun j : Fin N => 0 < |w j| ∧ |w j| < β
  set E := Finset.univ.filter fun j : Fin N => |w j| = β
  obtain ⟨j₀, hj₀eq⟩ := Finset.card_eq_one.mp hm1
  have hj₀F : j₀ ∈ F := by
    rw [hj₀eq]
    exact Finset.mem_singleton_self j₀
  obtain ⟨hj₀pos, hj₀lt⟩ := (Finset.mem_filter.mp hj₀F).2
  have hj₀D : j₀ ∈ D := by
    by_contra h
    rw [hwD j₀ h, abs_zero] at hj₀pos
    exact lt_irrefl 0 hj₀pos
  have hj₀notE : j₀ ∉ E := fun h => by
    have := (Finset.mem_filter.mp h).2
    linarith
  have hEcard_lt : E.card < k := by
    have hE_sum : (E.card : ℝ) * β = ∑ j ∈ E, |w j| := by
      rw [Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2, Finset.sum_const,
        nsmul_eq_mul]
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r => |w r|)
      (Finset.subset_univ (insert j₀ E)) fun _ _ _ => abs_nonneg _
    rw [Finset.sum_insert hj₀notE, ← l1Norm] at hsum
    cast_nlinarith [hE_sum, hwl1, hj₀pos]
  have hother_val : ∀ r : Fin N, r ≠ j₀ → w r = 0 ∨ w r = β ∨ w r = -β := fun r hr =>
    eq_zero_or_pm_of_not_frac hβpos (hwlinf r) fun hf =>
      hr (Finset.mem_singleton.mp (hj₀eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hf⟩))
  obtain ⟨hu₁_ok, hu₂_ok⟩ :=
    polytope_card_one_vertices hβpos D w hj₀D hj₀notE hEcard_lt hwD hother_val
  let s₀ : ℝ := if 0 ≤ w j₀ then β else -β
  let θ : ℝ := |w j₀| / β
  let u₁ : Fin N → ℝ := fun r => if r = j₀ then s₀ else w r
  let u₂ : Fin N → ℝ := fun r => if r = j₀ then 0 else w r
  refine ⟨2, ![θ, 1 - θ], ![u₁, u₂], ?_, ?_, ?_, ?_⟩
  · intro ℓ
    match ℓ with
    | ⟨0, _⟩ => exact div_nonneg (abs_nonneg _) hβpos.le
    | ⟨1, _⟩ =>
      change 0 ≤ 1 - θ
      linarith [(div_le_one hβpos).mpr hj₀lt.le]
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [Fin.sum_univ_two]
    funext r
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, u₁, u₂]
    by_cases hr : r = j₀
    · subst hr
      simp only [↓reduceIte, mul_zero, add_zero, θ, s₀]
      split_ifs with h0
      · rw [abs_of_nonneg h0, div_mul_cancel₀ _ hβpos.ne']
      · rw [abs_of_neg (not_le.mp h0), div_mul_eq_mul_div, mul_neg, neg_mul, neg_neg,
          mul_div_cancel_right₀ _ hβpos.ne']
    · simp only [ite_eq_right hr]
      ring
  · intro ℓ
    match ℓ with
    | ⟨0, _⟩ => exact hu₁_ok
    | ⟨1, _⟩ => exact hu₂_ok

private lemma convex_comb_merge {N : ℕ} {P : (Fin N → ℝ) → Prop} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : 0 ≤ 1 - θ) {v₁ v₂ w : Fin N → ℝ} (hcomb : θ • v₁ + (1 - θ) • v₂ = w)
    {L₁ L₂ : ℕ} {lam₁ : Fin L₁ → ℝ} {u₁ : Fin L₁ → Fin N → ℝ}
    {lam₂ : Fin L₂ → ℝ} {u₂ : Fin L₂ → Fin N → ℝ}
    (hlam₁0 : ∀ ℓ, 0 ≤ lam₁ ℓ) (hlam₁1 : ∑ ℓ, lam₁ ℓ = 1) (hu₁sum : ∑ ℓ, lam₁ ℓ • u₁ ℓ = v₁)
    (hu₁ok : ∀ ℓ, P (u₁ ℓ))
    (hlam₂0 : ∀ ℓ, 0 ≤ lam₂ ℓ) (hlam₂1 : ∑ ℓ, lam₂ ℓ = 1) (hu₂sum : ∑ ℓ, lam₂ ℓ • u₂ ℓ = v₂)
    (hu₂ok : ∀ ℓ, P (u₂ ℓ)) :
    ∃ (L : ℕ) (lam : Fin L → ℝ) (u : Fin L → Fin N → ℝ),
      (∀ ℓ, 0 ≤ lam ℓ) ∧ (∑ ℓ, lam ℓ) = 1 ∧ (∑ ℓ, lam ℓ • u ℓ) = w ∧ ∀ ℓ, P (u ℓ) := by
  let lam' : Fin (L₁ + L₂) → ℝ := Fin.addCases (fun ℓ => θ * lam₁ ℓ) (fun ℓ => (1 - θ) * lam₂ ℓ)
  let u' : Fin (L₁ + L₂) → Fin N → ℝ := Fin.addCases u₁ u₂
  refine ⟨L₁ + L₂, lam', u', ?_, ?_, ?_, ?_⟩
  · intro ℓ
    cases ℓ using Fin.addCases with
    | left ℓ₁ =>
      simp only [lam', Fin.addCases_left]
      exact mul_nonneg hθ0 (hlam₁0 ℓ₁)
    | right ℓ₂ =>
      simp only [lam', Fin.addCases_right]
      exact mul_nonneg hθ1 (hlam₂0 ℓ₂)
  · rw [Fin.sum_univ_add]
    simp only [lam', Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hlam₁1, hlam₂1]
    ring
  · rw [Fin.sum_univ_add]
    simp only [lam', u', Fin.addCases_left, Fin.addCases_right]
    have h1 : ∑ ℓ : Fin L₁, (θ * lam₁ ℓ) • u₁ ℓ = θ • v₁ := by
      rw [← hu₁sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun ℓ _ => mul_smul _ _ _
    have h2 : ∑ ℓ : Fin L₂, ((1 - θ) * lam₂ ℓ) • u₂ ℓ = (1 - θ) • v₂ := by
      rw [← hu₂sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun ℓ _ => mul_smul _ _ _
    rw [h1, h2, hcomb]
  · intro ℓ
    cases ℓ using Fin.addCases with
    | left ℓ₁ =>
      simp only [u', Fin.addCases_left]
      exact hu₁ok ℓ₁
    | right ℓ₂ =>
      simp only [u', Fin.addCases_right]
      exact hu₂ok ℓ₂

private lemma exists_sparse_polytope_card_zero {N k : ℕ} {β : ℝ} (hβpos : 0 < β)
    (D : Finset (Fin N)) (w : Fin N → ℝ)
    (hm0 : (Finset.univ.filter fun j : Fin N => 0 < |w j| ∧ |w j| < β).card = 0)
    (hwD : ∀ j : Fin N, j ∉ D → w j = 0) (hwl1 : l1Norm w ≤ (k : ℝ) * β)
    (hwlinf : ∀ j : Fin N, |w j| ≤ β) :
    ∃ (L : ℕ) (lam : Fin L → ℝ) (u : Fin L → Fin N → ℝ),
      (∀ ℓ, 0 ≤ lam ℓ) ∧ (∑ ℓ : Fin L, lam ℓ) = 1 ∧ (∑ ℓ : Fin L, lam ℓ • u ℓ) = w ∧
      ∀ ℓ : Fin L, IsSparse k (u ℓ) ∧ (∀ j : Fin N, j ∉ D → u ℓ j = 0) ∧
        (∀ j : Fin N, u ℓ j = 0 ∨ u ℓ j = β ∨ u ℓ j = -β) ∧ l2NormSq (u ℓ) ≤ (k : ℝ) * β ^ 2 := by
  classical
  set F := Finset.univ.filter fun j : Fin N => 0 < |w j| ∧ |w j| < β
  set E := Finset.univ.filter fun j : Fin N => |w j| = β
  have hF0 : F = ∅ := Finset.card_eq_zero.mp hm0
  have hval : ∀ j : Fin N, w j = 0 ∨ w j = β ∨ w j = -β := fun j =>
    eq_zero_or_pm_of_not_frac hβpos (hwlinf j) fun hf =>
      Finset.notMem_empty j (hF0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hf⟩)
  have hEcard : E.card ≤ k := by
    have hE_sum : (E.card : ℝ) * β = ∑ j ∈ E, |w j| := by
      rw [Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2, Finset.sum_const,
        nsmul_eq_mul]
    have hle : (E.card : ℝ) * β ≤ (k : ℝ) * β := hE_sum ▸
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
        fun _ _ _ => abs_nonneg _).trans hwl1
    cast_nlinarith [hle, hβpos]
  exact ⟨1, fun _ => 1, fun _ => w, fun _ => zero_le_one,
    by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_one],
    by simp only [one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin],
    fun _ => sparse_polytope_vertex_ok hβpos D w hwD hval hEcard⟩

private lemma exists_sparse_polytope_pos {N k : ℕ} {β : ℝ} (hβpos : 0 < β)
    (D : Finset (Fin N)) (m : ℕ) (w : Fin N → ℝ)
    (hm : (Finset.univ.filter fun j : Fin N => 0 < |w j| ∧ |w j| < β).card = m)
    (hwD : ∀ j : Fin N, j ∉ D → w j = 0) (hwl1 : l1Norm w ≤ (k : ℝ) * β)
    (hwlinf : ∀ j : Fin N, |w j| ≤ β) :
    ∃ (L : ℕ) (lam : Fin L → ℝ) (u : Fin L → Fin N → ℝ),
      (∀ ℓ, 0 ≤ lam ℓ) ∧ (∑ ℓ : Fin L, lam ℓ) = 1 ∧ (∑ ℓ : Fin L, lam ℓ • u ℓ) = w ∧
      ∀ ℓ : Fin L, IsSparse k (u ℓ) ∧ (∀ j : Fin N, j ∉ D → u ℓ j = 0) ∧
        (∀ j : Fin N, u ℓ j = 0 ∨ u ℓ j = β ∨ u ℓ j = -β) ∧ l2NormSq (u ℓ) ≤ (k : ℝ) * β ^ 2 := by
  classical
  induction m using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    by_cases hm0 : m = 0
    · exact exists_sparse_polytope_card_zero hβpos D w (hm.trans hm0) hwD hwl1 hwlinf
    · by_cases hm1 : m = 1
      · exact exists_sparse_polytope_card_one hβpos D w (hm.trans hm1) hwD hwl1 hwlinf
      · set F := Finset.univ.filter fun j : Fin N => 0 < |w j| ∧ |w j| < β
        obtain ⟨i, hiF, j, hjF, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
        obtain ⟨hi0, hiβ⟩ := (Finset.mem_filter.mp hiF).2
        obtain ⟨hj0, hjβ⟩ := (Finset.mem_filter.mp hjF).2
        obtain ⟨v₁, t₁, ht₁pos, hv₁rest, hv₁i, hv₁j, hv₁D, hv₁l1, hv₁linf, hv₁sub, hv₁drop⟩ :=
          pair_round_step D w hwD hwlinf hij hi0 hiβ hj0 hjβ
        obtain ⟨v₂, t₂, ht₂pos, hv₂rest, hv₂j, hv₂i, hv₂D, hv₂l1, hv₂linf, hv₂sub, hv₂drop⟩ :=
          pair_round_step D w hwD hwlinf hij.symm hj0 hjβ hi0 hiβ
        obtain ⟨L₁, lam₁, u₁, hlam₁0, hlam₁1, hu₁sum, hu₁ok⟩ :=
          ih _ (hm ▸ card_frac_lt_of_drop hiF hjF hv₁sub hv₁drop) v₁ rfl hv₁D
            (hv₁l1.trans_le hwl1) hv₁linf
        obtain ⟨L₂, lam₂, u₂, hlam₂0, hlam₂1, hu₂sum, hu₂ok⟩ :=
          ih _ (hm ▸ card_frac_lt_of_drop hjF hiF hv₂sub hv₂drop) v₂ rfl hv₂D
            (hv₂l1.trans_le hwl1) hv₂linf
        let θ : ℝ := t₂ / (t₁ + t₂)
        have ht_sum_pos : 0 < t₁ + t₂ := by linarith
        have h1mθ : 1 - θ = t₁ / (t₁ + t₂) := by
          simp only [θ]
          field_simp [ht_sum_pos.ne']
          ring
        have hcomb : θ • v₁ + (1 - θ) • v₂ = w := funext fun r => by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1mθ, θ]
          by_cases hri : r = i
          · subst hri
            rw [hv₁i, hv₂i]
            field_simp [ht_sum_pos.ne']
            ring
          · by_cases hrj : r = j
            · subst hrj
              rw [hv₁j, hv₂j]
              field_simp [ht_sum_pos.ne']
              ring
            · rw [hv₁rest r hri hrj, hv₂rest r hrj hri]
              field_simp [ht_sum_pos.ne']
              ring
        exact convex_comb_merge
          (P := fun u => IsSparse k u ∧ (∀ j, j ∉ D → u j = 0) ∧
            (∀ j, u j = 0 ∨ u j = β ∨ u j = -β) ∧ l2NormSq u ≤ (k : ℝ) * β ^ 2)
          (div_nonneg ht₂pos.le ht_sum_pos.le)
          (h1mθ ▸ div_nonneg ht₁pos.le ht_sum_pos.le) hcomb hlam₁0 hlam₁1 hu₁sum hu₁ok
          hlam₂0 hlam₂1 hu₂sum hu₂ok

/-- **Sparse polytope decomposition** ([CaiZhang2014], Lemma 1.1): every vector `v` supported in
`D` with `l1Norm v ≤ k * β` and coordinatewise bound `|v j| ≤ β` (`B₁(k β) ∩ B_∞(β)`) is a
convex combination of `k`-sparse `{0, β, -β}` vertices supported in `D`, each with squared `ℓ₂`
norm at most `k * β²`. -/
theorem exists_sparse_polytope_convex_comb {N k : ℕ} {β : ℝ}
    (D : Finset (Fin N)) (v : Fin N → ℝ) (hsupp : ∀ j : Fin N, j ∉ D → v j = 0)
    (hl1 : l1Norm v ≤ (k : ℝ) * β) (hlinf : ∀ j : Fin N, |v j| ≤ β) :
    ∃ (L : ℕ) (lam : Fin L → ℝ) (u : Fin L → Fin N → ℝ),
      (∀ ℓ, 0 ≤ lam ℓ) ∧
      (∑ ℓ : Fin L, lam ℓ) = 1 ∧
      (∑ ℓ : Fin L, lam ℓ • u ℓ) = v ∧
      ∀ ℓ : Fin L,
        IsSparse k (u ℓ) ∧
          (∀ j : Fin N, j ∉ D → u ℓ j = 0) ∧
          (∀ j : Fin N, u ℓ j = 0 ∨ u ℓ j = β ∨ u ℓ j = -β) ∧
          l2NormSq (u ℓ) ≤ (k : ℝ) * β ^ 2 := by
  by_cases hv0 : v = 0
  · refine ⟨1, fun _ => 1, fun _ => 0, fun _ => zero_le_one,
      by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_one],
      by simp only [one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hv0],
      fun _ => ⟨⟨∅, Nat.zero_le k, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ => Or.inl rfl, ?_⟩⟩
    simp only [l2NormSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    positivity
  · have hβpos : 0 < β := by
      have hex : ∃ j : Fin N, v j ≠ 0 := by
        by_contra h
        push Not at h
        exact hv0 (funext h)
      obtain ⟨j, hj⟩ := hex
      exact lt_of_lt_of_le (abs_pos.mpr hj) (hlinf j)
    exact exists_sparse_polytope_pos hβpos D _ v rfl hsupp hl1 hlinf

/-! ### 3. Cai–Zhang sharp `δ_{2s} < 1 / √2` robust NSP and Basis Pursuit theorem -/

/-- Cai–Zhang contraction parameter `ρ(δ) = √(√2 δ / (4 - 3√2 δ)) ∈ [0, 1)` for `δ < 1 / √2`. -/
@[expose] noncomputable def caiZhangRho (δ : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt 2 * δ / (4 - 3 * Real.sqrt 2 * δ))

/-- Cai–Zhang stability parameter `τ(δ) = 4√(1 + δ) / (4 - 3√2 δ)`. -/
@[expose] noncomputable def caiZhangTau (δ : ℝ) : ℝ :=
  4 * Real.sqrt (1 + δ) / (4 - 3 * Real.sqrt 2 * δ)

private lemma quadratic_root_bound {a b c x : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hquad : a * x ^ 2 ≤ b * x + c) :
    x ≤ b / a + Real.sqrt (c / a) := by
  by_contra hlt
  push Not at hlt
  set r := Real.sqrt (c / a)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have h1 : b / a + r < x := hlt
  have h2 : a * x - b > a * r := by
    have : a * (b / a + r) = b + a * r := by field_simp [ha.ne']
    nlinarith
  have h3 : a * x ^ 2 - b * x = x * (a * x - b) := by ring
  have h4 : (b / a + r) * (a * r) < x * (a * x - b) := by
    have hmul : (b / a + r) * (a * r) ≤ x * (a * r) :=
      mul_le_mul_of_nonneg_right h1.le (mul_nonneg ha.le hr)
    have hmul2 : x * (a * r) < x * (a * x - b) := by
      have hxpos : 0 < x := lt_of_le_of_lt (add_nonneg (div_nonneg hb ha.le) hr) h1
      exact mul_lt_mul_of_pos_left h2 hxpos
    linarith
  have h5 : (b / a + r) * (a * r) = b * r + a * r ^ 2 := by field_simp [ha.ne']
  have h6 : a * r ^ 2 = c := by
    rw [Real.sq_sqrt (div_nonneg hc ha.le)]
    field_simp [ha.ne']
  have hbr : 0 ≤ b * r := mul_nonneg hb hr
  linarith

private lemma cai_zhang_zero_tail_case {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ : ℝ}
    (hrip : HasRIP A (2 * s) δ) (hδ : δ < 1 / Real.sqrt 2)
    (v : Fin N → ℝ) (S : Finset (Fin N)) (hS : S.card ≤ s)
    (hl1h : l1Norm (restrictSupport Sᶜ v) = 0) :
    l2Norm (restrictSupport S v) ≤
      caiZhangRho δ / Real.sqrt s * l1Norm (restrictSupport Sᶜ v) +
        caiZhangTau δ * l2Norm (A.mulVec v) := by
  have hδ0 : 0 ≤ δ := hrip.1
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2δ : Real.sqrt 2 * δ < 1 := by linarith [(lt_div_iff₀ hrt2).mp hδ]
  have hden : 0 < 4 - 3 * Real.sqrt 2 * δ := by linarith
  set x₀ := restrictSupport S v
  set h := restrictSupport Sᶜ v
  have hh0 : h = 0 := (l1Norm_eq_zero_iff h).mp hl1h
  have hv_eq : v = x₀ := funext fun j => by
    by_cases hj : j ∈ S
    · simp only [x₀, restrictSupport, hj, ↓reduceIte]
    · have h0 := congrFun hh0 j
      simp only [h, restrictSupport, Finset.mem_compl, hj, not_false_eq_true, ↓reduceIte,
        Pi.zero_apply] at h0
      simp only [x₀, restrictSupport, hj, ↓reduceIte, h0]
  have hx₀_sp : IsSparse (2 * s) x₀ :=
    ⟨S, by omega, fun j hj => by simp only [x₀, restrictSupport, hj, ↓reduceIte]⟩
  have hrip_lo : (1 - δ) * l2NormSq x₀ ≤ l2NormSq (A.mulVec v) := by
    have h1 := (hrip.2 x₀ hx₀_sp).1
    rw [show A.mulVec x₀ = A.mulVec v by rw [hv_eq]] at h1
    exact h1
  have h1mδ : 0 < 1 - δ := by
    have hlt1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith [hδ.trans ((div_lt_one hrt2).mpr hlt1)]
  have htau_ge : 1 ≤ (1 - δ) * (caiZhangTau δ) ^ 2 := by
    rw [caiZhangTau, div_pow, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + δ),
      mul_div_assoc', one_le_div (sq_pos_of_pos hden)]
    have : 34 * δ ≤ 24 * Real.sqrt 2 := by nlinarith
    nlinarith
  have hsq : l2Norm x₀ ^ 2 ≤ (caiZhangTau δ * l2Norm (A.mulVec v)) ^ 2 := by
    rw [l2Norm_sq, mul_pow, l2Norm_sq]
    nlinarith [l2NormSq_nonneg x₀, mul_le_mul_of_nonneg_right hrip_lo (sq_nonneg (caiZhangTau δ))]
  have hτ0 : 0 ≤ caiZhangTau δ := div_nonneg (by positivity) hden.le
  have hle : l2Norm x₀ ≤ caiZhangTau δ * l2Norm (A.mulVec v) := by
    nlinarith [l2Norm_nonneg x₀, mul_nonneg hτ0 (l2Norm_nonneg (A.mulVec v))]
  have h1st : 0 ≤ caiZhangRho δ / Real.sqrt s * l1Norm h :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (l1Norm_nonneg h)
  linarith

private lemma skew_polar_constants :
    let c : ℝ := Real.sqrt 2 - 1
    1 - c ^ 4 = 2 * c * (1 + c ^ 2) ∧
      0 < 1 - c ^ 4 ∧
      (1 + c ^ 4) / (1 - c ^ 4) = 3 * Real.sqrt 2 / 4 ∧
      2 * c ^ 2 / (1 - c ^ 4) = Real.sqrt 2 / 4 := by
  intro c
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc_eq : 1 - c ^ 2 = 2 * c := by
    simp only [c]
    nlinarith [hrt2_sq]
  have h1mc4 : 1 - c ^ 4 = 2 * c * (1 + c ^ 2) := by
    rw [show 1 - c ^ 4 = (1 - c ^ 2) * (1 + c ^ 2) by ring, hc_eq]
  have h1mc4_pos : 0 < 1 - c ^ 4 := by
    have hcpos : 0 < c := by
      simp only [c]
      nlinarith [hrt2_sq, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [h1mc4]
    positivity
  refine ⟨h1mc4, h1mc4_pos, ?_, ?_⟩
  · rw [div_eq_div_iff h1mc4_pos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
    simp only [c]
    nlinarith [hrt2_sq]
  · rw [div_eq_div_iff h1mc4_pos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
    simp only [c]
    nlinarith [hrt2_sq]

private lemma skew_polar_mulVec_identity {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (z₀ w : Fin N → ℝ) :
    let c : ℝ := Real.sqrt 2 - 1
    l2NormSq (A.mulVec (z₀ + c • w)) - c ^ 2 * l2NormSq (A.mulVec (c • z₀ - w)) =
      (1 - c ^ 4) * ∑ i : Fin m, A.mulVec z₀ i * A.mulVec (z₀ + w) i := by
  intro c
  have h1mc4 := skew_polar_constants.1
  simp only [l2NormSq, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc (A.mulVec z₀ i + c * A.mulVec w i) ^ 2 - c ^ 2 * (c * A.mulVec z₀ i - A.mulVec w i) ^ 2
      = (1 - c ^ 4) * (A.mulVec z₀ i) ^ 2 +
          2 * c * (1 + c ^ 2) * (A.mulVec z₀ i * A.mulVec w i) := by ring
    _ = (1 - c ^ 4) * (A.mulVec z₀ i * (A.mulVec z₀ i + A.mulVec w i)) := by
        rw [← h1mc4]
        ring

private lemma cai_zhang_skew_polar_norms {N : ℕ} {S D₁ D₂ : Finset (Fin N)} {z₀ w : Fin N → ℝ}
    (c : ℝ) (hD₂_eq : D₂ = Sᶜ \ D₁)
    (hz₀_supp : ∀ j : Fin N, j ∉ S ∪ D₁ → z₀ j = 0)
    (hwD₂ : ∀ j : Fin N, j ∉ D₂ → w j = 0) :
    l2NormSq (z₀ + c • w) = l2NormSq z₀ + c ^ 2 * l2NormSq w ∧
      l2NormSq (c • z₀ - w) = c ^ 2 * l2NormSq z₀ + l2NormSq w := by
  have hdisj : ∀ j : Fin N, z₀ j * w j = 0 := fun j => by
    by_cases hj : j ∈ D₂
    · rw [hD₂_eq] at hj
      have hj1 : j ∉ S ∪ D₁ := fun hu => by
        rcases Finset.mem_union.mp hu with hjS | hjD₁
        · exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hj).1) hjS
        · exact (Finset.mem_sdiff.mp hj).2 hjD₁
      rw [hz₀_supp j hj1, zero_mul]
    · rw [hwD₂ j hj, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [l2NormSq_add_disjoint (fun j => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_comm (z₀ j) c, mul_assoc, hdisj j, mul_zero]), l2NormSq_smul]
  · rw [sub_eq_add_neg, l2NormSq_add_disjoint (fun j => by
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      rw [mul_neg, mul_assoc, hdisj j, mul_zero, neg_zero]), l2NormSq_smul, l2NormSq_neg]

private lemma cai_zhang_skew_polar_vertex {m N s k : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ α : ℝ}
    (hrip : HasRIP A (2 * s) δ) {S D₁ D₂ : Finset (Fin N)} {z₀ w : Fin N → ℝ}
    (hD₂_eq : D₂ = Sᶜ \ D₁) (hk_le : k ≤ s)
    (hcard_SD : (S ∪ D₁).card + k ≤ 2 * s)
    (hz₀_supp : ∀ j : Fin N, j ∉ S ∪ D₁ → z₀ j = 0)
    (hw_sp : IsSparse k w) (hwD₂ : ∀ j : Fin N, j ∉ D₂ → w j = 0)
    (hwl2 : l2NormSq w ≤ (k : ℝ) * α ^ 2) :
    (1 - 3 * Real.sqrt 2 / 4 * δ) * l2NormSq z₀ - (Real.sqrt 2 / 4 * δ) * ((s : ℝ) * α ^ 2) ≤
      ∑ i : Fin m, A.mulVec z₀ i * A.mulVec (z₀ + w) i := by
  classical
  let c : ℝ := Real.sqrt 2 - 1
  obtain ⟨_, h1mc4_pos, hratio1, hratio2⟩ := skew_polar_constants
  obtain ⟨Sw, hSw_card, hSw_0⟩ := hw_sp
  let W := (S ∪ D₁) ∪ (Sw ∩ D₂)
  have hW_card : W.card ≤ 2 * s := by
    dsimp only [W]
    finset_card
  have hw_W : ∀ j : Fin N, j ∉ W → w j = 0 := fun j hj => by
    by_cases hjD₂ : j ∈ D₂
    · exact hSw_0 j fun h => hj (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hjD₂⟩))
    · exact hwD₂ j hjD₂
  have hz₀_W : ∀ j : Fin N, j ∉ W → z₀ j = 0 := fun j hj =>
    hz₀_supp j fun h => hj (Finset.mem_union_left _ h)
  have hsp1 : IsSparse (2 * s) (z₀ + c • w) :=
    ⟨W, hW_card, fun j hj => by
      simp only [Pi.add_apply, Pi.smul_apply, hz₀_W j hj, hw_W j hj, smul_zero, add_zero]⟩
  have hsp2 : IsSparse (2 * s) (c • z₀ - w) :=
    ⟨W, hW_card, fun j hj => by
      simp only [Pi.sub_apply, Pi.smul_apply, hz₀_W j hj, hw_W j hj, smul_zero, sub_zero]⟩
  obtain ⟨hnorm1, hnorm2⟩ := cai_zhang_skew_polar_norms c hD₂_eq hz₀_supp hwD₂
  have hlo := (hrip.2 (z₀ + c • w) hsp1).1
  rw [hnorm1] at hlo
  have hhi := (hrip.2 (c • z₀ - w) hsp2).2
  rw [hnorm2] at hhi
  have hhi_mul := mul_le_mul_of_nonneg_left hhi (sq_nonneg c)
  have hks : (k : ℝ) ≤ (s : ℝ) := by cast_linarith
  have hwl2_s : l2NormSq w ≤ (s : ℝ) * α ^ 2 :=
    hwl2.trans (mul_le_mul_of_nonneg_right hks (sq_nonneg α))
  have hdiff2 : (1 - c ^ 4 - δ * (1 + c ^ 4)) * l2NormSq z₀ - 2 * δ * c ^ 2 * ((s : ℝ) * α ^ 2) ≤
      (1 - c ^ 4) * ∑ i : Fin m, A.mulVec z₀ i * A.mulVec (z₀ + w) i := by
    have hmul := mul_le_mul_of_nonneg_left hwl2_s
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hrip.1) (sq_nonneg c))
    have halg : (1 - δ) * (l2NormSq z₀ + c ^ 2 * l2NormSq w) -
        c ^ 2 * ((1 + δ) * (c ^ 2 * l2NormSq z₀ + l2NormSq w)) =
        (1 - c ^ 4 - δ * (1 + c ^ 4)) * l2NormSq z₀ - 2 * δ * c ^ 2 * l2NormSq w := by ring
    linarith [skew_polar_mulVec_identity A z₀ w]
  have hdiv : ((1 - c ^ 4 - δ * (1 + c ^ 4)) * l2NormSq z₀ -
        2 * δ * c ^ 2 * ((s : ℝ) * α ^ 2)) / (1 - c ^ 4) ≤
      ∑ i : Fin m, A.mulVec z₀ i * A.mulVec (z₀ + w) i :=
    (div_le_iff₀ h1mc4_pos).mpr (by linarith)
  have hlhs : ((1 - c ^ 4 - δ * (1 + c ^ 4)) * l2NormSq z₀ -
        2 * δ * c ^ 2 * ((s : ℝ) * α ^ 2)) / (1 - c ^ 4) =
      (1 - 3 * Real.sqrt 2 / 4 * δ) * l2NormSq z₀ -
        (Real.sqrt 2 / 4 * δ) * ((s : ℝ) * α ^ 2) := by
    rw [sub_div, mul_div_right_comm, sub_div, div_self h1mc4_pos.ne', mul_div_assoc, hratio1]
    rw [show 2 * δ * c ^ 2 * ((s : ℝ) * α ^ 2) / (1 - c ^ 4) =
      (2 * c ^ 2 / (1 - c ^ 4)) * δ * ((s : ℝ) * α ^ 2) by ring, hratio2]
    ring
  linarith

private lemma cai_zhang_convex_avg_inner {m N L : ℕ} {A : Matrix (Fin m) (Fin N) ℝ}
    {z₀ h₂ v : Fin N → ℝ} {lam : Fin L → ℝ} {w : Fin L → Fin N → ℝ} {B : ℝ}
    (hv_eq : z₀ + h₂ = v) (hlam0 : ∀ ℓ, 0 ≤ lam ℓ) (hlam1 : ∑ ℓ, lam ℓ = 1)
    (hwsum : ∑ ℓ, lam ℓ • w ℓ = h₂)
    (hstep : ∀ ℓ, B ≤ ∑ i : Fin m, A.mulVec z₀ i * A.mulVec (z₀ + w ℓ) i) :
    B ≤ ∑ i : Fin m, A.mulVec z₀ i * A.mulVec v i := by
  have h1 : ∑ ℓ : Fin L, lam ℓ * B = B := by
    rw [← Finset.sum_mul, hlam1, one_mul]
  have hAv : ∑ ℓ : Fin L, lam ℓ • A.mulVec (z₀ + w ℓ) = A.mulVec v := by
    have hlin : ∑ ℓ : Fin L, lam ℓ • A.mulVec (z₀ + w ℓ) =
        A.mulVec (∑ ℓ : Fin L, lam ℓ • (z₀ + w ℓ)) := funext fun i => by
      sum_ring [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
    rw [hlin]
    congr 1
    have hsumz : ∑ ℓ : Fin L, lam ℓ • (z₀ + w ℓ) = z₀ + h₂ := funext fun j => by
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, ← Finset.sum_mul, hlam1, one_mul]
      have hwj := congrFun hwsum j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hwj
      rw [hwj]
    rw [hsumz, hv_eq]
  have h2 : ∑ ℓ : Fin L, lam ℓ * ∑ i : Fin m, A.mulVec z₀ i * A.mulVec (z₀ + w ℓ) i =
      ∑ i : Fin m, A.mulVec z₀ i * A.mulVec v i := by
    calc ∑ ℓ : Fin L, lam ℓ * ∑ i : Fin m, A.mulVec z₀ i * A.mulVec (z₀ + w ℓ) i
        = ∑ i : Fin m, A.mulVec z₀ i * (∑ ℓ : Fin L, lam ℓ • A.mulVec (z₀ + w ℓ)) i := by
          sum_ring [Finset.sum_apply, Pi.smul_apply]
      _ = ∑ i : Fin m, A.mulVec z₀ i * A.mulVec v i := by rw [hAv]
  rw [← h1, ← h2]
  exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hstep ℓ) (hlam0 ℓ)

private lemma cai_zhang_finish_quad {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ : ℝ}
    (hs : 1 ≤ s) (hrip : HasRIP A (2 * s) δ) (hδ : δ < 1 / Real.sqrt 2)
    {v z₀ h : Fin N → ℝ} (hz₀_sp2s : IsSparse (2 * s) z₀)
    (havg : (1 - 3 * Real.sqrt 2 / 4 * δ) * l2NormSq z₀ -
        (Real.sqrt 2 / 4 * δ) * ((s : ℝ) * (l1Norm h / (s : ℝ)) ^ 2) ≤
      ∑ i : Fin m, A.mulVec z₀ i * A.mulVec v i) :
    l2Norm z₀ ≤ caiZhangRho δ / Real.sqrt s * l1Norm h + caiZhangTau δ * l2Norm (A.mulVec v) := by
  have hδ0 : 0 ≤ δ := hrip.1
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsqrt_s : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2δ : Real.sqrt 2 * δ < 1 := by linarith [(lt_div_iff₀ hrt2).mp hδ]
  have hden : 0 < 4 - 3 * Real.sqrt 2 * δ := by linarith
  have hcs : ∑ i : Fin m, A.mulVec z₀ i * A.mulVec v i ≤
      Real.sqrt (1 + δ) * l2Norm (A.mulVec v) * l2Norm z₀ := by
    have h1 : ∑ i : Fin m, A.mulVec z₀ i * A.mulVec v i ≤
        l2Norm (A.mulVec z₀) * l2Norm (A.mulVec v) :=
      (le_abs_self _).trans (abs_sum_mul_le_sqrt Finset.univ _ _)
    have hAz₀ : l2Norm (A.mulVec z₀) ≤ Real.sqrt (1 + δ) * l2Norm z₀ := by
      rw [l2Norm, l2Norm, ← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 1 + δ)]
      exact Real.sqrt_le_sqrt (hrip.2 z₀ hz₀_sp2s).2
    linarith [mul_le_mul_of_nonneg_right hAz₀ (l2Norm_nonneg (A.mulVec v))]
  have hquad : (1 - 3 * Real.sqrt 2 / 4 * δ) * l2Norm z₀ ^ 2 ≤
      (Real.sqrt (1 + δ) * l2Norm (A.mulVec v)) * l2Norm z₀ +
        (Real.sqrt 2 / 4 * δ) * ((s : ℝ) * (l1Norm h / (s : ℝ)) ^ 2) := by
    rw [l2Norm_sq]
    linarith
  have hroot := quadratic_root_bound (a := 1 - 3 * Real.sqrt 2 / 4 * δ)
    (b := Real.sqrt (1 + δ) * l2Norm (A.mulVec v))
    (c := (Real.sqrt 2 / 4 * δ) * ((s : ℝ) * (l1Norm h / (s : ℝ)) ^ 2))
    (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _)) (by positivity) hquad
  have hterm1 : Real.sqrt (1 + δ) * l2Norm (A.mulVec v) / (1 - 3 * Real.sqrt 2 / 4 * δ) =
      caiZhangTau δ * l2Norm (A.mulVec v) := by
    rw [caiZhangTau, show 1 - 3 * Real.sqrt 2 / 4 * δ = (4 - 3 * Real.sqrt 2 * δ) / 4 by ring]
    field_simp [hden.ne']
  have hterm2 : Real.sqrt ((Real.sqrt 2 / 4 * δ) * ((s : ℝ) * (l1Norm h / (s : ℝ)) ^ 2) /
        (1 - 3 * Real.sqrt 2 / 4 * δ)) =
      caiZhangRho δ / Real.sqrt s * l1Norm h := by
    have hinside : (Real.sqrt 2 / 4 * δ) * ((s : ℝ) * (l1Norm h / (s : ℝ)) ^ 2) /
          (1 - 3 * Real.sqrt 2 / 4 * δ) =
        (Real.sqrt 2 * δ / (4 - 3 * Real.sqrt 2 * δ)) * (l1Norm h / Real.sqrt s) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hs_pos.le,
        show 1 - 3 * Real.sqrt 2 / 4 * δ = (4 - 3 * Real.sqrt 2 * δ) / 4 by ring]
      field_simp [hs_pos.ne', hden.ne']
    rw [hinside, Real.sqrt_mul (div_nonneg (by positivity) hden.le),
      Real.sqrt_sq (div_nonneg (l1Norm_nonneg h) hsqrt_s.le), caiZhangRho]
    ring
  rw [hterm1, hterm2] at hroot
  linarith

private lemma cai_zhang_tail_split {N s : ℕ} (hs : 1 ≤ s) (v : Fin N → ℝ) (S : Finset (Fin N))
    (hα_pos : 0 < l1Norm (restrictSupport Sᶜ v) / (s : ℝ)) :
    let h := restrictSupport Sᶜ v
    let α := l1Norm h / (s : ℝ)
    let D₁ : Finset (Fin N) := Sᶜ.filter fun j => α < |h j|
    let D₂ : Finset (Fin N) := Sᶜ \ D₁
    let h₁ := restrictSupport D₁ h
    let h₂ := restrictSupport D₂ h
    D₁.card < s ∧
      l1Norm h₂ ≤ ((s - D₁.card : ℕ) : ℝ) * α ∧
      (∀ j : Fin N, |h₂ j| ≤ α) ∧
      (restrictSupport S v + h₁) + h₂ = v ∧
      l2Norm (restrictSupport S v) ≤ l2Norm (restrictSupport S v + h₁) := by
  classical
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  intro h α D₁ D₂ h₁ h₂
  have hD₁_sub : D₁ ⊆ Sᶜ := Finset.filter_subset _ _
  have hl1_eq : l1Norm h = (s : ℝ) * α := by
    simp only [α]
    field_simp [hs_pos.ne']
  have hD₁_lt : D₁.card < s := by
    by_cases hD₁e : D₁ = ∅
    · rw [hD₁e, Finset.card_empty]
      omega
    · have hstrict : (D₁.card : ℝ) * α < ∑ j ∈ D₁, |h j| :=
        (by simp only [Finset.sum_const, nsmul_eq_mul] : (D₁.card : ℝ) * α = ∑ _ ∈ D₁, α) ▸
          Finset.sum_lt_sum_of_nonempty (Finset.ne_empty_iff_nonempty.mp hD₁e)
            fun j hj => (Finset.mem_filter.mp hj).2
      have hle : ∑ j ∈ D₁, |h j| ≤ l1Norm h :=
        Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => |h j|) (Finset.subset_univ D₁)
          fun _ _ _ => abs_nonneg _
      cast_nlinarith [hstrict, hle, hl1_eq, hα_pos]
  have hD₁_sum : (D₁.card : ℝ) * α ≤ l1Norm h₁ := by
    rw [l1Norm_restrictSupport_eq]
    calc (D₁.card : ℝ) * α = ∑ _ ∈ D₁, α := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ D₁, |h j| := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.le
  have hl1_split : l1Norm h₁ + l1Norm h₂ = l1Norm h := by
    rw [l1Norm_restrictSupport_eq, l1Norm_restrictSupport_eq,
      ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hD₁_sub,
      ← l1Norm_restrictSupport_eq Sᶜ h]
    exact Finset.sum_congr rfl fun j _ => by
      by_cases hj : j ∈ Sᶜ <;> simp only [restrictSupport, hj, ↓reduceIte, h]
  have hh₂_l1 : l1Norm h₂ ≤ ((s - D₁.card : ℕ) : ℝ) * α := by
    rw [Nat.cast_sub (Nat.le_of_lt hD₁_lt)]
    nlinarith
  have hh₂_linf : ∀ j : Fin N, |h₂ j| ≤ α := fun j => by
    by_cases hj : j ∈ D₂
    · simp only [h₂, restrictSupport, hj, ↓reduceIte]
      by_contra hgt
      push Not at hgt
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, hgt⟩)
    · simp only [h₂, restrictSupport, hj, ↓reduceIte, abs_zero]
      exact hα_pos.le
  have hv_eq : (restrictSupport S v + h₁) + h₂ = v := funext fun j => by
    simp only [h₁, h₂, h, Pi.add_apply, restrictSupport, D₂, Finset.mem_sdiff, Finset.mem_compl]
    by_cases hjS : j ∈ S
    · have hjD₁ : j ∉ D₁ := fun hmem => (Finset.mem_compl.mp (hD₁_sub hmem)) hjS
      simp only [hjS, hjD₁, not_true_eq_false, false_and, ↓reduceIte, add_zero]
    · by_cases hjD₁ : j ∈ D₁ <;>
        simp only [hjS, hjD₁, not_true_eq_false, not_false_eq_true, and_self, and_false,
          ↓reduceIte, zero_add, add_zero]
  have hx₀_le : l2Norm (restrictSupport S v) ≤ l2Norm (restrictSupport S v + h₁) := by
    rw [l2Norm, l2Norm]
    refine Real.sqrt_le_sqrt ?_
    rw [l2NormSq_add_disjoint fun j => by
      by_cases hj : j ∈ S
      · simp only [h₁, restrictSupport,
          show j ∉ D₁ from fun hmem => (Finset.mem_compl.mp (hD₁_sub hmem)) hj,
          ↓reduceIte, mul_zero]
      · simp only [restrictSupport, hj, ↓reduceIte, zero_mul]]
    linarith [l2NormSq_nonneg h₁]
  exact ⟨hD₁_lt, hh₂_l1, hh₂_linf, hv_eq, hx₀_le⟩

/-- A step towards recovery at the `t = 2` threshold of [CaiZhang2014], Theorem 2.1, which states
recovery bounds and not a null space property: **`ℓ₂`-robust NSP for `δ_{2s} < 1 / √2`**, holding
for all `s : ℕ`. -/
theorem cai_zhang_rip_robustNSP {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ : ℝ}
    (hrip : HasRIP A (2 * s) δ) (hδ : δ < 1 / Real.sqrt 2) :
    HasRobustNSP A s (caiZhangRho δ) (caiZhangTau δ) := by
  classical
  have hδ0 : 0 ≤ δ := hrip.1
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2δ : Real.sqrt 2 * δ < 1 := by linarith [(lt_div_iff₀ hrt2).mp hδ]
  have hden : 0 < 4 - 3 * Real.sqrt 2 * δ := by linarith
  have hρ1 : caiZhangRho δ < 1 := by
    rw [caiZhangRho, Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one hden]
    linarith
  have hτ0 : 0 ≤ caiZhangTau δ := div_nonneg (by positivity) hden.le
  refine ⟨Real.sqrt_nonneg _, hρ1, hτ0, fun v S hS => ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    rw [hS0, l2Norm, l2NormSq_restrictSupport_eq, Finset.sum_empty, Real.sqrt_zero]
    exact add_nonneg
      (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (l1Norm_nonneg _))
      (mul_nonneg hτ0 (l2Norm_nonneg _))
  · have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    set h := restrictSupport Sᶜ v
    set α := l1Norm h / (s : ℝ)
    rcases eq_or_lt_of_le (div_nonneg (l1Norm_nonneg h) hs_pos.le : 0 ≤ α) with hα_eq | hα_pos
    · exact cai_zhang_zero_tail_case hrip hδ v S hS
        ((div_eq_zero_iff.mp hα_eq.symm).resolve_right hs_pos.ne')
    · set D₁ : Finset (Fin N) := Sᶜ.filter fun j => α < |h j|
      set D₂ : Finset (Fin N) := Sᶜ \ D₁
      set h₁ := restrictSupport D₁ h
      set h₂ := restrictSupport D₂ h
      obtain ⟨hD₁_lt, hh₂_l1, hh₂_linf, hv_eq, hx₀_le⟩ := cai_zhang_tail_split hs v S hα_pos
      change D₁.card < s at hD₁_lt
      obtain ⟨L, lam, w, hlam0, hlam1, hwsum, hwok⟩ :=
        exists_sparse_polytope_convex_comb D₂ h₂
          (fun j hj => by simp only [h₂, restrictSupport, hj, ↓reduceIte]) hh₂_l1 hh₂_linf
      set z₀ := restrictSupport S v + h₁
      have hz₀_supp : ∀ j : Fin N, j ∉ S ∪ D₁ → z₀ j = 0 := fun j hj => by
        simp only [z₀, h₁, Pi.add_apply, restrictSupport,
          show j ∉ S from fun hmem => hj (Finset.mem_union_left _ hmem),
          show j ∉ D₁ from fun hmem => hj (Finset.mem_union_right _ hmem),
          ↓reduceIte, add_zero]
      have hz₀_card : (S ∪ D₁).card + (s - D₁.card) ≤ 2 * s := by
        have := Finset.card_union_le S D₁
        omega
      have havg := cai_zhang_convex_avg_inner hv_eq hlam0 hlam1 hwsum fun ℓ =>
        cai_zhang_skew_polar_vertex hrip rfl (Nat.sub_le s D₁.card) hz₀_card hz₀_supp
          (hwok ℓ).1 (hwok ℓ).2.1 (hwok ℓ).2.2.2
      exact hx₀_le.trans (cai_zhang_finish_quad hs hrip hδ ⟨S ∪ D₁, by omega, hz₀_supp⟩ havg)

/-- **Sharp `δ_{2s} < 1 / √2` exact uniform Basis Pursuit recovery** ([CaiZhang2014],
Theorem 2.1, `t = 2`), holding for all `s : ℕ`. -/
theorem cai_zhang_exact_basisPursuit {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ : ℝ}
    (hrip : HasRIP A (2 * s) δ) (hδ : δ < 1 / Real.sqrt 2)
    {x xHat : Fin N → ℝ} (hx : IsSparse s x) (hsol : IsBasisPursuitSol A (A.mulVec x) xHat) :
    xHat = x :=
  ((hasNullSpaceProperty_iff_basisPursuit_unique A).mp
    (cai_zhang_rip_robustNSP hrip hδ).toL1RobustNSP.toNullSpaceProperty x hx).2 xHat hsol

/-- A recovery bound after [CaiZhang2014], Theorem 2.1, and not that theorem: stable and noisy Basis
Pursuit `ℓ₂` and `ℓ₁` recovery for `s ≥ 1` at its `t = 2` threshold `δ_{2s} < 1 / √2`, with
different error constants.

The constants here come from the robust null space property (`cai_zhang_rip_robustNSP`). In the `ℓ₂`
bound, compared with the source's at constraint radius `η = ε`, the coefficient of `ε` is larger by
the factor `(1 + ρ) * (2 + ρ) / √2`, `ρ = caiZhangRho δ`, and the coefficient of
`bestSparseErrL1 s x` is smaller at `δ = 0` but larger near `1 / √2`. The source also allows `η ≥ ε`
and covers the Dantzig selector constraint; neither is stated here. It has no `ℓ₁` bound. -/
theorem cai_zhang_noisy_basisPursuit_l2 {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ ε : ℝ}
    (hs : 1 ≤ s) (hrip : HasRIP A (2 * s) δ) (hδ : δ < 1 / Real.sqrt 2)
    {x xHat : Fin N → ℝ} {y : Fin m → ℝ}
    (hx : l2Norm (A.mulVec x - y) ≤ ε) (hsol : IsNoisyBasisPursuitSol A y ε xHat) :
    let ρ := caiZhangRho δ
    let τ := caiZhangTau δ
    l2Norm (xHat - x) ≤
      (1 + 2 * ρ) * (1 + ρ) / ((1 - ρ) * Real.sqrt s) * bestSparseErrL1 s x +
        2 * (2 + ρ) / (1 - ρ) * τ * ε ∧
      l1Norm (xHat - x) ≤
        2 * (1 + ρ) / (1 - ρ) * bestSparseErrL1 s x +
          4 * τ * Real.sqrt s / (1 - ρ) * ε := by
  have hr := cai_zhang_rip_robustNSP hrip hδ
  exact ⟨hr.noisy_recovery_l2 hs hx hsol, hr.noisy_recovery_l1 hx hsol⟩

/-! ### 4. Davies–Gribonval / Cai–Zhang exact `δ_{2s} = 1 / √2` and `1 / √2 + ε` counterexamples -/

/-- Explicit `(4s - 1) × (4s)` Helmert-coupled sensing matrix with shift parameter `η ≥ 0`
([DaviesGribonval2009], [CaiZhang2014]). -/
@[expose] noncomputable def daviesGribonvalShifted (s : ℕ) (η : ℝ) :
    Matrix (Fin (4 * s - 1)) (Fin (4 * s)) ℝ :=
  Matrix.of fun i j =>
    if hi0 : i.val + 1 < s then
      if hj0 : j.val < s then
        Real.sqrt (1 / 2) * helmertRows s ⟨i.val, by omega⟩ ⟨j.val, hj0⟩
      else 0
    else if hi1 : i.val + 2 < 4 * s then
      if hj1 : s ≤ j.val then
        Real.sqrt (3 / 2) *
          helmertRows (3 * s) ⟨i.val - (s - 1), by omega⟩ ⟨j.val - s, by omega⟩
      else 0
    else
      if j.val < s then 1 / Real.sqrt (2 * (s : ℝ))
      else -(1 + η) / Real.sqrt (2 * (s : ℝ))

/-- Exact `δ_{2s} = 1 / √2` counterexample matrix of size `(4s - 1) × (4s)` (`η = 0`). -/
@[expose] noncomputable def daviesGribonvalMatrix (s : ℕ) :
    Matrix (Fin (4 * s - 1)) (Fin (4 * s)) ℝ :=
  daviesGribonvalShifted s 0

private lemma sum_fin_four_mul_split {s : ℕ} (f : Fin (4 * s) → ℝ) :
    ∑ j : Fin (4 * s), f j =
      (∑ j : Fin s, f ⟨j.val, by omega⟩) + (∑ j : Fin (3 * s), f ⟨s + j.val, by omega⟩) := by
  have hbij : ∑ j : Fin (4 * s), f j = ∑ j : Fin (s + 3 * s), f ⟨j.val, by omega⟩ :=
    Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin (s + 3 * s))) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
  rw [hbij, Fin.sum_univ_add]
  rfl

private lemma daviesGribonvalShifted_mulVec_block0 {s : ℕ} (η : ℝ) (v : Fin (4 * s) → ℝ)
    (i : Fin (s - 1)) :
    (daviesGribonvalShifted s η).mulVec v ⟨i.val, by omega⟩ =
      Real.sqrt (1 / 2) * (helmertRows s).mulVec (fun j : Fin s => v ⟨j.val, by omega⟩) i := by
  simp only [Matrix.mulVec, dotProduct, sum_fin_four_mul_split, daviesGribonvalShifted,
    Matrix.of_apply]
  have hhi0 : i.val + 1 < s := by omega
  have h1 : ∑ j : Fin s, (if hi0 : i.val + 1 < s then
        if hj0 : j.val < s then Real.sqrt (1 / 2) * helmertRows s ⟨i.val, by omega⟩ ⟨j.val, hj0⟩
        else 0 else if hi1 : i.val + 2 < 4 * s then if hj1 : s ≤ j.val then Real.sqrt (3 / 2) *
          helmertRows (3 * s) ⟨i.val - (s - 1), by omega⟩ ⟨j.val - s, by omega⟩ else 0
        else if j.val < s then 1 / Real.sqrt (2 * (s : ℝ))
        else -(1 + η) / Real.sqrt (2 * (s : ℝ))) * v ⟨j.val, by omega⟩ =
      Real.sqrt (1 / 2) * ∑ j : Fin s, helmertRows s i j * v ⟨j.val, by omega⟩ := by
    sum_ring [hhi0, Fin.isLt, ↓reduceDIte]
  have h2 : ∑ j : Fin (3 * s), (if hi0 : i.val + 1 < s then
        if hj0 : s + j.val < s then
          Real.sqrt (1 / 2) * helmertRows s ⟨i.val, by omega⟩ ⟨s + j.val, hj0⟩
        else 0 else if hi1 : i.val + 2 < 4 * s then if hj1 : s ≤ s + j.val then Real.sqrt (3 / 2) *
          helmertRows (3 * s) ⟨i.val - (s - 1), by omega⟩ ⟨s + j.val - s, by omega⟩ else 0
        else if s + j.val < s then 1 / Real.sqrt (2 * (s : ℝ))
        else -(1 + η) / Real.sqrt (2 * (s : ℝ))) * v ⟨s + j.val, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun j _ => by
      simp only [hhi0, show ¬ s + j.val < s by omega, ↓reduceDIte, zero_mul]
  rw [h1, h2, add_zero]

private lemma daviesGribonvalShifted_mulVec_block1 {s : ℕ} (hs : 1 ≤ s) (η : ℝ)
    (v : Fin (4 * s) → ℝ) (i : Fin (3 * s - 1)) :
    (daviesGribonvalShifted s η).mulVec v ⟨s - 1 + i.val, by omega⟩ =
      Real.sqrt (3 / 2) *
        (helmertRows (3 * s)).mulVec (fun j : Fin (3 * s) => v ⟨s + j.val, by omega⟩) i := by
  simp only [Matrix.mulVec, dotProduct, sum_fin_four_mul_split, daviesGribonvalShifted,
    Matrix.of_apply]
  have hhi0 : ¬ s - 1 + i.val + 1 < s := by omega
  have hhi1 : s - 1 + i.val + 2 < 4 * s := by omega
  have h1 : ∑ j : Fin s, (if hi0 : s - 1 + i.val + 1 < s then
        if hj0 : j.val < s then
          Real.sqrt (1 / 2) * helmertRows s ⟨s - 1 + i.val, by omega⟩ ⟨j.val, hj0⟩
        else 0 else if hi1 : s - 1 + i.val + 2 < 4 * s then if hj1 : s ≤ j.val then
          Real.sqrt (3 / 2) *
            helmertRows (3 * s) ⟨s - 1 + i.val - (s - 1), by omega⟩ ⟨j.val - s, by omega⟩
        else 0 else if j.val < s then 1 / Real.sqrt (2 * (s : ℝ))
        else -(1 + η) / Real.sqrt (2 * (s : ℝ))) * v ⟨j.val, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun j _ => by
      simp only [hhi0, hhi1, show ¬ s ≤ j.val by omega, ↓reduceDIte, zero_mul]
  have h2 : ∑ j : Fin (3 * s), (if hi0 : s - 1 + i.val + 1 < s then
        if hj0 : s + j.val < s then
          Real.sqrt (1 / 2) * helmertRows s ⟨s - 1 + i.val, by omega⟩ ⟨s + j.val, hj0⟩
        else 0 else if hi1 : s - 1 + i.val + 2 < 4 * s then if hj1 : s ≤ s + j.val then
          Real.sqrt (3 / 2) *
            helmertRows (3 * s) ⟨s - 1 + i.val - (s - 1), by omega⟩ ⟨s + j.val - s, by omega⟩
        else 0 else if s + j.val < s then 1 / Real.sqrt (2 * (s : ℝ))
        else -(1 + η) / Real.sqrt (2 * (s : ℝ))) * v ⟨s + j.val, by omega⟩ =
      Real.sqrt (3 / 2) * ∑ j : Fin (3 * s), helmertRows (3 * s) i j * v ⟨s + j.val, by omega⟩ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hhi0, hhi1, show s ≤ s + j.val by omega, ↓reduceDIte]
    rw [show (⟨s - 1 + i.val - (s - 1), by omega⟩ : Fin (3 * s - 1)) = i from
        Fin.ext (by dsimp only; omega),
      show (⟨s + j.val - s, by omega⟩ : Fin (3 * s)) = j from Fin.ext (by dsimp only; omega)]
    ring
  rw [h1, h2, zero_add]

private lemma daviesGribonvalShifted_mulVec_last {s : ℕ} (hs : 1 ≤ s) (η : ℝ)
    (v : Fin (4 * s) → ℝ) :
    (daviesGribonvalShifted s η).mulVec v ⟨4 * s - 2, by omega⟩ =
      ((∑ j : Fin s, v ⟨j.val, by omega⟩) -
        (1 + η) * (∑ j : Fin (3 * s), v ⟨s + j.val, by omega⟩)) / Real.sqrt (2 * (s : ℝ)) := by
  simp only [Matrix.mulVec, dotProduct, sum_fin_four_mul_split, daviesGribonvalShifted,
    Matrix.of_apply]
  have hhi0 : ¬ 4 * s - 2 + 1 < s := by omega
  have hhi1 : ¬ 4 * s - 2 + 2 < 4 * s := by omega
  have h1 : ∑ j : Fin s, (if hi0 : 4 * s - 2 + 1 < s then
        if hj0 : j.val < s then
          Real.sqrt (1 / 2) * helmertRows s ⟨4 * s - 2, by omega⟩ ⟨j.val, hj0⟩
        else 0 else if hi1 : 4 * s - 2 + 2 < 4 * s then if hj1 : s ≤ j.val then Real.sqrt (3 / 2) *
          helmertRows (3 * s) ⟨4 * s - 2 - (s - 1), by omega⟩ ⟨j.val - s, by omega⟩ else 0
        else if j.val < s then 1 / Real.sqrt (2 * (s : ℝ))
        else -(1 + η) / Real.sqrt (2 * (s : ℝ))) * v ⟨j.val, by omega⟩ =
      (∑ j : Fin s, v ⟨j.val, by omega⟩) / Real.sqrt (2 * (s : ℝ)) := by
    sum_ring [hhi0, hhi1, Fin.isLt, ↓reduceDIte, ↓reduceIte]
  have h2 : ∑ j : Fin (3 * s), (if hi0 : 4 * s - 2 + 1 < s then
        if hj0 : s + j.val < s then
          Real.sqrt (1 / 2) * helmertRows s ⟨4 * s - 2, by omega⟩ ⟨s + j.val, hj0⟩
        else 0 else if hi1 : 4 * s - 2 + 2 < 4 * s then if hj1 : s ≤ s + j.val then
          Real.sqrt (3 / 2) *
            helmertRows (3 * s) ⟨4 * s - 2 - (s - 1), by omega⟩ ⟨s + j.val - s, by omega⟩
        else 0 else if s + j.val < s then 1 / Real.sqrt (2 * (s : ℝ))
        else -(1 + η) / Real.sqrt (2 * (s : ℝ))) * v ⟨s + j.val, by omega⟩ =
      -((1 + η) * (∑ j : Fin (3 * s), v ⟨s + j.val, by omega⟩)) / Real.sqrt (2 * (s : ℝ)) := by
    simp only [div_eq_mul_inv, neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hhi0, hhi1, show ¬ s + j.val < s by omega, ↓reduceDIte, ↓reduceIte]
    ring
  rw [h1, h2]
  ring

/-- Exact quadratic form of `daviesGribonvalShifted s η` on `Fin (4 * s) → ℝ` (`s ≥ 1`). -/
private lemma daviesGribonvalShifted_quad_form {s : ℕ} (hs : 1 ≤ s) (η : ℝ)
    (v : Fin (4 * s) → ℝ) :
    let u₀ : Fin s → ℝ := fun j => v ⟨j.val, by omega⟩
    let u₁ : Fin (3 * s) → ℝ := fun j => v ⟨s + j.val, by omega⟩
    let E₀ : ℝ := ∑ j : Fin s, u₀ j ^ 2
    let E₁ : ℝ := ∑ j : Fin (3 * s), u₁ j ^ 2
    let P : ℝ := ∑ j : Fin s, u₀ j
    let Q : ℝ := ∑ j : Fin (3 * s), u₁ j
    l2NormSq ((daviesGribonvalShifted s η).mulVec v) =
      (1 / 2) * E₀ + (3 / 2) * E₁ - ((1 + η) / (s : ℝ)) * P * Q +
        ((2 * η + η ^ 2) / (2 * (s : ℝ))) * Q ^ 2 ∧
      l2NormSq v = E₀ + E₁ := by
  dsimp only
  set u₀ : Fin s → ℝ := fun j => v ⟨j.val, by omega⟩
  set u₁ : Fin (3 * s) → ℝ := fun j => v ⟨s + j.val, by omega⟩
  set E₀ : ℝ := ∑ j : Fin s, u₀ j ^ 2
  set E₁ : ℝ := ∑ j : Fin (3 * s), u₁ j ^ 2
  set P : ℝ := ∑ j : Fin s, u₀ j
  set Q : ℝ := ∑ j : Fin (3 * s), u₁ j
  refine ⟨?_, sum_fin_four_mul_split (fun j => v j ^ 2)⟩
  have hsplit_row : ∀ f : Fin (4 * s - 1) → ℝ,
      ∑ i : Fin (4 * s - 1), f i =
        (∑ i : Fin (s - 1), f ⟨i.val, by omega⟩) +
        (∑ i : Fin (3 * s - 1), f ⟨s - 1 + i.val, by omega⟩) + f ⟨4 * s - 2, by omega⟩ :=
      fun f => by
    have hbij : ∑ i : Fin (4 * s - 1), f i =
        ∑ i : Fin (((s - 1) + (3 * s - 1)) + 1), f ⟨i.val, by omega⟩ :=
      Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin (((s - 1) + (3 * s - 1)) + 1)))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ heq => Fin.ext (Fin.mk.inj heq))
        (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [hbij, Fin.sum_univ_castSucc, Fin.sum_univ_add]
    congr 2
    ext
    simp only [Fin.val_last]
    omega
  rw [l2NormSq, hsplit_row]
  have hs0 : ∑ i : Fin (s - 1), ((daviesGribonvalShifted s η).mulVec v ⟨i.val, by omega⟩) ^ 2 =
      (1 / 2) * (E₀ - P ^ 2 / (s : ℝ)) := by
    simp_rw [daviesGribonvalShifted_mulVec_block0, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Finset.mul_sum]
    rw [← l2NormSq, l2NormSq_helmertRows_mulVec hs u₀]
  have hs1 : ∑ i : Fin (3 * s - 1),
        ((daviesGribonvalShifted s η).mulVec v ⟨s - 1 + i.val, by omega⟩) ^ 2 =
      (3 / 2) * (E₁ - Q ^ 2 / ((3 * s : ℕ) : ℝ)) := by
    simp_rw [daviesGribonvalShifted_mulVec_block1 hs, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), ← Finset.mul_sum]
    rw [← l2NormSq, l2NormSq_helmertRows_mulVec (by omega : 1 ≤ 3 * s) u₁]
  have hs2 : ((daviesGribonvalShifted s η).mulVec v ⟨4 * s - 2, by omega⟩) ^ 2 =
      (P - (1 + η) * Q) ^ 2 / (2 * (s : ℝ)) := by
    rw [daviesGribonvalShifted_mulVec_last hs, div_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (s : ℝ))]
  rw [hs0, hs1, hs2]
  push_cast
  field_simp [(Nat.cast_pos.mpr hs).ne']
  ring

private lemma sum_sq_le_card_mul_sum_sq {M : ℕ} (T : Finset (Fin M)) (u : Fin M → ℝ)
    (h0 : ∀ j : Fin M, j ∉ T → u j = 0) :
    (∑ j : Fin M, u j) ^ 2 ≤ (T.card : ℝ) * ∑ j : Fin M, u j ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ T) fun j _ hj => h0 j hj]
  exact (sq_sum_le_card_mul_sum_sq (s := T) (f := u)).trans
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun _ _ _ => sq_nonneg _)
      (Nat.cast_nonneg _))

private lemma split_support_cards_le {s : ℕ} {S : Finset (Fin (4 * s))} (hS : S.card ≤ 2 * s) :
    (Finset.univ.filter fun j : Fin s => (⟨j.val, by omega⟩ : Fin (4 * s)) ∈ S).card +
      (Finset.univ.filter fun j : Fin (3 * s) =>
        (⟨s + j.val, by omega⟩ : Fin (4 * s)) ∈ S).card ≤ 2 * s := by
  let S₀ := Finset.univ.filter fun j : Fin s => (⟨j.val, by omega⟩ : Fin (4 * s)) ∈ S
  let S₁ := Finset.univ.filter fun j : Fin (3 * s) => (⟨s + j.val, by omega⟩ : Fin (4 * s)) ∈ S
  let f₀ : Fin s ↪ Fin (4 * s) :=
    ⟨fun j => ⟨j.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  let f₁ : Fin (3 * s) ↪ Fin (4 * s) :=
    ⟨fun j => ⟨s + j.val, by omega⟩, fun _ _ h => Fin.ext (by have := Fin.mk.inj h; omega)⟩
  have hdisj : Disjoint (S₀.map f₀) (S₁.map f₁) := Finset.disjoint_left.mpr fun _ ha1 ha2 => by
    obtain ⟨j₀, _, rfl⟩ := Finset.mem_map.mp ha1
    obtain ⟨j₁, _, heq⟩ := Finset.mem_map.mp ha2
    have hval : s + j₁.val = j₀.val := congrArg Fin.val heq
    omega
  have hsub : S₀.map f₀ ∪ S₁.map f₁ ⊆ S := fun _ ha => by
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · obtain ⟨_, hj, rfl⟩ := Finset.mem_map.mp ha1
      exact (Finset.mem_filter.mp hj).2
    · obtain ⟨_, hj, rfl⟩ := Finset.mem_map.mp ha2
      exact (Finset.mem_filter.mp hj).2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at hle
  exact hle.trans hS

private lemma daviesGribonval_core_symm (a b : ℝ) :
    (1 / 2) * (b ^ 2 - a ^ 2) + a * b ≤ (1 / Real.sqrt 2) * (a ^ 2 + b ^ 2) := by
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmul : 2 * (Real.sqrt 2 + 1) * ((1 / Real.sqrt 2) * (a ^ 2 + b ^ 2) -
      ((1 / 2) * (b ^ 2 - a ^ 2) + a * b)) = ((Real.sqrt 2 + 1) * a - b) ^ 2 := by
    have h2d : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
      rw [div_eq_iff hrt2.ne', ← sq, hrt2_sq]
    have h1 : 2 * (Real.sqrt 2 + 1) * ((1 / Real.sqrt 2) * (a ^ 2 + b ^ 2)) =
        (2 + Real.sqrt 2) * (a ^ 2 + b ^ 2) := by
      calc 2 * (Real.sqrt 2 + 1) * ((1 / Real.sqrt 2) * (a ^ 2 + b ^ 2))
          = (Real.sqrt 2 + 1) * ((2 : ℝ) / Real.sqrt 2) * (a ^ 2 + b ^ 2) := by ring
        _ = (Real.sqrt 2 ^ 2 + Real.sqrt 2) * (a ^ 2 + b ^ 2) := by
            rw [h2d]
            ring
        _ = (2 + Real.sqrt 2) * (a ^ 2 + b ^ 2) := by rw [hrt2_sq]
    have h2b : (Real.sqrt 2 + 1) ^ 2 = 3 + 2 * Real.sqrt 2 := by nlinarith [hrt2_sq]
    nlinarith [h1, h2b]
  linarith [nonneg_of_mul_nonneg_right (hmul.symm ▸ sq_nonneg _)
    (by positivity : 0 < 2 * (Real.sqrt 2 + 1))]

private lemma daviesGribonval_pert_bound {s : ℕ} (hs : 1 ≤ s) {η E₀ E₁ P Q x y : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    (hxsq : x ^ 2 = E₀) (hysq : y ^ 2 = E₁)
    (hPQ : |P * Q| / (s : ℝ) ≤ x * y) (hQ_bound : Q ^ 2 / (2 * (s : ℝ)) ≤ E₁) :
    |-(η / (s : ℝ)) * P * Q + ((2 * η + η ^ 2) / (2 * (s : ℝ))) * Q ^ 2| ≤
      4 * η * (E₀ + E₁) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hxy_amgm : x * y ≤ (E₀ + E₁) / 2 := by nlinarith [sq_nonneg (x - y), hxsq, hysq]
  have h1 : |-(η / (s : ℝ)) * P * Q| ≤ (η / 2) * (E₀ + E₁) := by
    rw [show -(η / (s : ℝ)) * P * Q = -(η * (P * Q / (s : ℝ))) by ring, abs_neg, abs_mul,
      abs_of_nonneg hη0, abs_div, abs_of_pos hs_pos]
    linarith [mul_le_mul_of_nonneg_left (hPQ.trans hxy_amgm) hη0]
  have h2 : |((2 * η + η ^ 2) / (2 * (s : ℝ))) * Q ^ 2| ≤ 3 * η * (E₀ + E₁) := by
    rw [abs_of_nonneg (by positivity),
      show ((2 * η + η ^ 2) / (2 * (s : ℝ))) * Q ^ 2 = (2 * η + η ^ 2) * (Q ^ 2 / (2 * (s : ℝ)))
        by ring]
    have hcoef : 2 * η + η ^ 2 ≤ 3 * η := by
      have : η ^ 2 ≤ η := by
        rw [sq]
        exact mul_le_of_le_one_right hη0 hη1
      linarith
    have hm1 := mul_le_mul_of_nonneg_left hQ_bound (by positivity : 0 ≤ 2 * η + η ^ 2)
    have hm2 := mul_le_mul_of_nonneg_right hcoef hE₁
    have hm3 := mul_le_mul_of_nonneg_left (by linarith : E₁ ≤ E₀ + E₁) (by positivity : 0 ≤ 3 * η)
    linarith
  have htri := abs_add_le (-(η / (s : ℝ)) * P * Q) (((2 * η + η ^ 2) / (2 * (s : ℝ))) * Q ^ 2)
  have hηE : 0 ≤ η * (E₀ + E₁) := mul_nonneg hη0 (add_nonneg hE₀ hE₁)
  linarith

private lemma daviesGribonval_pq_bounds {s k₀ k₁ : ℕ} (hs : 1 ≤ s) (hcards : k₀ + k₁ ≤ 2 * s)
    {E₀ E₁ P Q : ℝ} (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    (hP_sq : P ^ 2 ≤ (k₀ : ℝ) * E₀) (hQ_sq : Q ^ 2 ≤ (k₁ : ℝ) * E₁) :
    |P * Q| / (s : ℝ) ≤ Real.sqrt E₀ * Real.sqrt E₁ ∧ Q ^ 2 / (2 * (s : ℝ)) ≤ E₁ := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hxsq : Real.sqrt E₀ ^ 2 = E₀ := Real.sq_sqrt hE₀
  have hysq : Real.sqrt E₁ ^ 2 = E₁ := Real.sq_sqrt hE₁
  refine ⟨?_, ?_⟩
  · have hkprod : (k₀ : ℝ) * (k₁ : ℝ) ≤ (s : ℝ) ^ 2 := by
      cast_nlinarith [sq_nonneg ((k₀ : ℝ) - (k₁ : ℝ))]
    have hsq : |P * Q| ^ 2 ≤ ((s : ℝ) * (Real.sqrt E₀ * Real.sqrt E₁)) ^ 2 := by
      rw [sq_abs, mul_pow, mul_pow, mul_pow, hxsq, hysq]
      have h1 := mul_le_mul hP_sq hQ_sq (sq_nonneg Q) (mul_nonneg (Nat.cast_nonneg _) hE₀)
      have h2 := mul_le_mul_of_nonneg_right hkprod (mul_nonneg hE₀ hE₁)
      nlinarith
    have habs : |P * Q| ≤ (s : ℝ) * (Real.sqrt E₀ * Real.sqrt E₁) := by
      nlinarith [abs_nonneg (P * Q), mul_nonneg hs_pos.le (mul_nonneg (Real.sqrt_nonneg E₀)
        (Real.sqrt_nonneg E₁))]
    exact (div_le_iff₀ hs_pos).mpr (by linarith)
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (s : ℝ))]
    have hk1_le : (k₁ : ℝ) ≤ 2 * (s : ℝ) := by cast_linarith
    linarith [mul_le_mul_of_nonneg_right hk1_le hE₁]

/-- Unified `2s`-RIP bound for `daviesGribonvalShifted s η` with `0 ≤ η ≤ 1`. -/
private lemma daviesGribonvalShifted_hasRIP {s : ℕ} (hs : 1 ≤ s) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    HasRIP (daviesGribonvalShifted s η) (2 * s) (1 / Real.sqrt 2 + 4 * η) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  refine ⟨by positivity, fun v ⟨S, hS, h0⟩ => ?_⟩
  obtain ⟨hquad, hnorm⟩ := daviesGribonvalShifted_quad_form hs η v
  let S₀ : Finset (Fin s) := Finset.univ.filter fun j => (⟨j.val, by omega⟩ : Fin (4 * s)) ∈ S
  let S₁ : Finset (Fin (3 * s)) :=
    Finset.univ.filter fun j => (⟨s + j.val, by omega⟩ : Fin (4 * s)) ∈ S
  set E₀ : ℝ := ∑ j : Fin s, v ⟨j.val, by omega⟩ ^ 2
  set E₁ : ℝ := ∑ j : Fin (3 * s), v ⟨s + j.val, by omega⟩ ^ 2
  set P : ℝ := ∑ j : Fin s, v ⟨j.val, by omega⟩
  set Q : ℝ := ∑ j : Fin (3 * s), v ⟨s + j.val, by omega⟩
  have hP_sq : P ^ 2 ≤ (S₀.card : ℝ) * E₀ :=
    sum_sq_le_card_mul_sum_sq S₀ (fun j => v ⟨j.val, by omega⟩) fun j hj =>
      h0 _ (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
  have hQ_sq : Q ^ 2 ≤ (S₁.card : ℝ) * E₁ :=
    sum_sq_le_card_mul_sum_sq S₁ (fun j => v ⟨s + j.val, by omega⟩) fun j hj =>
      h0 _ (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
  have hE₀ : 0 ≤ E₀ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE₁ : 0 ≤ E₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set x := Real.sqrt E₀
  set y := Real.sqrt E₁
  have hxsq : x ^ 2 = E₀ := Real.sq_sqrt hE₀
  have hysq : y ^ 2 = E₁ := Real.sq_sqrt hE₁
  obtain ⟨hPQ, hQ_bound⟩ :=
    daviesGribonval_pq_bounds hs (split_support_cards_le hS) hE₀ hE₁ hP_sq hQ_sq
  have hcore1 : (1 / 2) * (E₁ - E₀) + x * y ≤ (1 / Real.sqrt 2) * (E₀ + E₁) := by
    rw [← hxsq, ← hysq]
    exact daviesGribonval_core_symm x y
  have hcore2 : (1 / 2) * (E₀ - E₁) + x * y ≤ (1 / Real.sqrt 2) * (E₀ + E₁) := by
    rw [← hxsq, ← hysq, add_comm (x ^ 2) (y ^ 2), mul_comm x y]
    exact daviesGribonval_core_symm y x
  have hpert := daviesGribonval_pert_bound hs hη0 hη1 hE₀ hE₁ hxsq hysq hPQ hQ_bound
  have hPQ_bound : |P * Q / (s : ℝ)| ≤ x * y := by rwa [abs_div, abs_of_pos hs_pos]
  have hdiff_eq : l2NormSq ((daviesGribonvalShifted s η).mulVec v) - l2NormSq v =
      ((1 / 2) * (E₁ - E₀) - P * Q / (s : ℝ)) +
        (-(η / (s : ℝ)) * P * Q + ((2 * η + η ^ 2) / (2 * (s : ℝ))) * Q ^ 2) := by
    rw [hquad, hnorm]
    ring
  have hlo_pq := (abs_le.mp hPQ_bound).1
  have hhi_pq := (abs_le.mp hPQ_bound).2
  have hlo_p := (abs_le.mp hpert).1
  have hhi_p := (abs_le.mp hpert).2
  rw [hnorm]
  constructor <;> linarith

private lemma daviesGribonvalShifted_l2NormSq_sum_sq {s : ℕ} (hs : 1 ≤ s) (η : ℝ)
    (v : Fin (4 * s) → ℝ) :
    l2NormSq ((daviesGribonvalShifted s η).mulVec v) =
      (1 / 2) * (∑ j : Fin s,
          (v ⟨j.val, by omega⟩ - (∑ r : Fin s, v ⟨r.val, by omega⟩) / (s : ℝ)) ^ 2) +
      (3 / 2) * (∑ j : Fin (3 * s),
          (v ⟨s + j.val, by omega⟩ -
            (∑ r : Fin (3 * s), v ⟨s + r.val, by omega⟩) / ((3 * s : ℕ) : ℝ)) ^ 2) +
      ((∑ r : Fin s, v ⟨r.val, by omega⟩) -
        (1 + η) * (∑ r : Fin (3 * s), v ⟨s + r.val, by omega⟩)) ^ 2 / (2 * (s : ℝ)) := by
  have hvar : ∀ {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℝ),
      (∑ j : Fin k, w j ^ 2) - (∑ j : Fin k, w j) ^ 2 / (k : ℝ) =
        ∑ j : Fin k, (w j - (∑ r : Fin k, w r) / (k : ℝ)) ^ 2 := fun {k} hk w => by
    set μ := (∑ r : Fin k, w r) / (k : ℝ)
    have h : ∀ j : Fin k, (w j - μ) ^ 2 = w j ^ 2 - 2 * μ * w j + μ ^ 2 := fun _ => by ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [μ]
    field_simp [(Nat.cast_pos.mpr hk).ne']
    ring
  rw [(daviesGribonvalShifted_quad_form hs η v).1, ← hvar hs, ← hvar (by omega : 1 ≤ 3 * s)]
  push_cast
  field_simp [(Nat.cast_pos.mpr hs).ne']
  ring

private lemma daviesGribonvalShifted_mulVec_canon {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 ≤ η) :
    (daviesGribonvalShifted s η).mulVec
      (fun j : Fin (4 * s) => if j.val < s then 1 else 1 / (3 * (1 + η))) = 0 := by
  set u : Fin (4 * s) → ℝ := fun j => if j.val < s then 1 else 1 / (3 * (1 + η))
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h1η : (0 : ℝ) < 1 + η := by linarith
  rw [← l2NormSq_eq_zero_iff, daviesGribonvalShifted_l2NormSq_sum_sq hs η]
  have hP : ∑ r : Fin s, u ⟨r.val, by omega⟩ = (s : ℝ) := by
    simp_rw [show ∀ r : Fin s, u ⟨r.val, by omega⟩ = 1 from fun r => ite_eq_left r.isLt,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hQ : ∑ r : Fin (3 * s), u ⟨s + r.val, by omega⟩ = (s : ℝ) / (1 + η) := by
    simp_rw [show ∀ r : Fin (3 * s), u ⟨s + r.val, by omega⟩ = 1 / (3 * (1 + η)) from fun r =>
        ite_eq_right (by omega : ¬ s + r.val < s),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp [h1η.ne']
  have ht1 : ∑ j : Fin s,
      (u ⟨j.val, by omega⟩ - (∑ r : Fin s, u ⟨r.val, by omega⟩) / (s : ℝ)) ^ 2 = 0 := by
    rw [hP, div_self hs_pos.ne']
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [u, j.isLt, ↓reduceIte, sub_self]
    ring
  have ht2 : ∑ j : Fin (3 * s),
      (u ⟨s + j.val, by omega⟩ -
        (∑ r : Fin (3 * s), u ⟨s + r.val, by omega⟩) / ((3 * s : ℕ) : ℝ)) ^ 2 = 0 := by
    rw [hQ]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [u, show ¬ s + j.val < s by omega, ↓reduceIte]
    have hz : 1 / (3 * (1 + η)) - (s : ℝ) / (1 + η) / ((3 * s : ℕ) : ℝ) = 0 := by
      push_cast
      field_simp [hs_pos.ne', h1η.ne']
      ring
    rw [hz]
    ring
  have ht3 : (∑ r : Fin s, u ⟨r.val, by omega⟩) -
      (1 + η) * (∑ r : Fin (3 * s), u ⟨s + r.val, by omega⟩) = 0 := by
    rw [hP, hQ]
    field_simp [h1η.ne']
    ring
  rw [ht1, ht2, ht3]
  ring

private lemma daviesGribonvalShifted_ker_span {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 ≤ η)
    {v : Fin (4 * s) → ℝ} (hv : (daviesGribonvalShifted s η).mulVec v = 0) :
    ∃ c : ℝ, v = c • fun j : Fin (4 * s) => if j.val < s then 1 else 1 / (3 * (1 + η)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h1η : (0 : ℝ) < 1 + η := by linarith
  have h0 : l2NormSq ((daviesGribonvalShifted s η).mulVec v) = 0 :=
    (l2NormSq_eq_zero_iff _).mpr hv
  rw [daviesGribonvalShifted_l2NormSq_sum_sq hs η] at h0
  set c₀ := (∑ r : Fin s, v ⟨r.val, by omega⟩) / (s : ℝ)
  set c₁ := (∑ r : Fin (3 * s), v ⟨s + r.val, by omega⟩) / ((3 * s : ℕ) : ℝ)
  have hnn1 : 0 ≤ (1 / 2) * ∑ j : Fin s, (v ⟨j.val, by omega⟩ - c₀) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hnn2 : 0 ≤ (3 / 2) * ∑ j : Fin (3 * s), (v ⟨s + j.val, by omega⟩ - c₁) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hnn3 : 0 ≤ ((∑ r : Fin s, v ⟨r.val, by omega⟩) -
      (1 + η) * (∑ r : Fin (3 * s), v ⟨s + r.val, by omega⟩)) ^ 2 / (2 * (s : ℝ)) := by positivity
  have hsum1 : ∑ j : Fin s, (v ⟨j.val, by omega⟩ - c₀) ^ 2 = 0 := by linarith
  have hsum2 : ∑ j : Fin (3 * s), (v ⟨s + j.val, by omega⟩ - c₁) ^ 2 = 0 := by linarith
  have hsum3 : ((∑ r : Fin s, v ⟨r.val, by omega⟩) -
      (1 + η) * (∑ r : Fin (3 * s), v ⟨s + r.val, by omega⟩)) ^ 2 / (2 * (s : ℝ)) = 0 := by
    linarith
  have hc0_eq : ∀ j : Fin s, v ⟨j.val, by omega⟩ = c₀ := fun j =>
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp hsum1 j (Finset.mem_univ j)))
  have hc1_eq : ∀ j : Fin (3 * s), v ⟨s + j.val, by omega⟩ = c₁ := fun j =>
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _)).mp hsum2 j (Finset.mem_univ j)))
  have hrel : c₁ = c₀ / (3 * (1 + η)) := by
    have hnum : (∑ r : Fin s, v ⟨r.val, by omega⟩) -
        (1 + η) * (∑ r : Fin (3 * s), v ⟨s + r.val, by omega⟩) = 0 :=
      sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hsum3).resolve_right (by positivity))
    have hP : ∑ r : Fin s, v ⟨r.val, by omega⟩ = (s : ℝ) * c₀ := by
      simp_rw [hc0_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hQ : ∑ r : Fin (3 * s), v ⟨s + r.val, by omega⟩ = 3 * (s : ℝ) * c₁ := by
      simp_rw [hc1_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [hP, hQ] at hnum
    rw [eq_div_iff (by positivity : (3 * (1 + η)) ≠ 0)]
    nlinarith
  refine ⟨c₀, funext fun j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hj : j.val < s
  · rw [ite_eq_left hj, mul_one]
    exact hc0_eq ⟨j.val, hj⟩
  · rw [ite_eq_right hj,
      show j = ⟨s + (j.val - s), by omega⟩ from Fin.ext (by dsimp only; omega),
      hc1_eq ⟨j.val - s, by omega⟩, hrel]
    ring

/-- Shared canonical Basis Pursuit counterexample pair `(x, z)` from the kernel of
`daviesGribonvalShifted s η`. -/
private lemma daviesGribonvalShifted_bp_pair {s : ℕ} (hs : 1 ≤ s) {η : ℝ} (hη : 0 ≤ η) :
    let A := daviesGribonvalShifted s η
    let u : Fin (4 * s) → ℝ := fun j => if j.val < s then 1 else 1 / (3 * (1 + η))
    let S₀ : Finset (Fin (4 * s)) := Finset.univ.filter fun j => j.val < s
    let x : Fin (4 * s) → ℝ := restrictSupport S₀ u
    let z : Fin (4 * s) → ℝ := -restrictSupport S₀ᶜ u
    S₀.card = s ∧ S₀ᶜ.card = 3 * s ∧ IsSparse s x ∧ x ≠ 0 ∧ z ≠ x ∧
      A.mulVec z = A.mulVec x ∧ l1Norm x = (s : ℝ) ∧ l1Norm z = (s : ℝ) / (1 + η) := by
  dsimp only
  set A := daviesGribonvalShifted s η
  set u : Fin (4 * s) → ℝ := fun j => if j.val < s then 1 else 1 / (3 * (1 + η))
  set S₀ : Finset (Fin (4 * s)) := Finset.univ.filter fun j => j.val < s
  set x : Fin (4 * s) → ℝ := restrictSupport S₀ u
  set z : Fin (4 * s) → ℝ := -restrictSupport S₀ᶜ u
  have hS₀_card : S₀.card = s := Fin.card_filter_val_lt_of_le (by omega)
  have hS₀c_card : S₀ᶜ.card = 3 * s := by
    have h := Finset.card_add_card_compl S₀
    rw [Fintype.card_fin, hS₀_card] at h
    omega
  have hmem0 : (⟨0, by omega⟩ : Fin (4 * s)) ∈ S₀ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < s by omega⟩
  have hx_ne0 : x ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨0, by omega⟩
    simp only [x, restrictSupport, hmem0, u, show (0 : ℕ) < s by omega, ↓reduceIte,
      Pi.zero_apply] at h
    norm_num at h
  have hzx : z ≠ x := fun heq => by
    have h := congrFun heq ⟨0, by omega⟩
    have hnotc : (⟨0, by omega⟩ : Fin (4 * s)) ∉ S₀ᶜ := by
      simp only [Finset.mem_compl, hmem0, not_true_eq_false, not_false_eq_true]
    simp only [x, z, Pi.neg_apply, restrictSupport, hmem0, hnotc, u,
      show (0 : ℕ) < s by omega, ↓reduceIte, neg_zero] at h
    norm_num at h
  have hAz : A.mulVec z = A.mulVec x := by
    have hdiff : x - z = u := funext fun j => by
      simp only [x, z, Pi.sub_apply, Pi.neg_apply, restrictSupport, Finset.mem_compl]
      by_cases hj : j ∈ S₀ <;>
        simp only [hj, not_true_eq_false, not_false_eq_true, ↓reduceIte, sub_neg_eq_add, add_zero,
          zero_add]
    have hsub : A.mulVec x - A.mulVec z = 0 := by
      rw [← Matrix.mulVec_sub, hdiff]
      exact daviesGribonvalShifted_mulVec_canon hs hη
    exact (sub_eq_zero.mp hsub).symm
  have hl1_x : l1Norm x = (s : ℝ) := by
    rw [l1Norm_restrictSupport_eq]
    have h1 : ∀ j ∈ S₀, |u j| = 1 := fun j hj => by
      simp only [u, (Finset.mem_filter.mp hj).2, ↓reduceIte, abs_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hS₀_card]
  have hl1_z : l1Norm z = (s : ℝ) / (1 + η) := by
    rw [l1Norm_neg, l1Norm_restrictSupport_eq]
    have hpos : (0 : ℝ) < 3 * (1 + η) := by linarith
    have h1 : ∀ j ∈ S₀ᶜ, |u j| = 1 / (3 * (1 + η)) := fun j hj => by
      have hnot : ¬ j.val < s := fun h =>
        (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      simp only [u, hnot, ↓reduceIte, abs_of_pos (div_pos zero_lt_one hpos)]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hS₀c_card]
    push_cast
    field_simp [(show 1 + η ≠ 0 by linarith)]
  exact ⟨hS₀_card, hS₀c_card,
    ⟨S₀, hS₀_card.le, fun j hj => by simp only [x, restrictSupport, hj, ↓reduceIte]⟩,
    hx_ne0, hzx, hAz, hl1_x, hl1_z⟩

private lemma daviesGribonvalMatrix_rip_tight {s : ℕ} (hs : 1 ≤ s) {δ : ℝ}
    (hδ : δ < 1 / Real.sqrt 2) : ¬ HasRIP (daviesGribonvalMatrix s) (2 * s) δ := by
  intro hripδ
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let v : Fin (4 * s) → ℝ := fun j =>
    if j.val < s then 1 else if j.val < 2 * s then -(Real.sqrt 2 + 1) else 0
  let S2 : Finset (Fin (4 * s)) := Finset.univ.filter fun j => j.val < 2 * s
  have hv_sp : IsSparse (2 * s) v :=
    ⟨S2, (Fin.card_filter_val_lt_of_le (by omega)).le, fun j hj => by
    have hnot : ¬ j.val < 2 * s := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    simp only [v, show ¬ j.val < s by omega, hnot, ↓reduceIte]⟩
  obtain ⟨hquad, hnorm⟩ := daviesGribonvalShifted_quad_form hs 0 v
  have hE₀ : ∑ j : Fin s, v ⟨j.val, by omega⟩ ^ 2 = (s : ℝ) := by
    simp_rw [show ∀ j : Fin s, v ⟨j.val, by omega⟩ ^ 2 = 1 from fun j => by
      simp only [v, j.isLt, ↓reduceIte, one_pow], Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hP : ∑ j : Fin s, v ⟨j.val, by omega⟩ = (s : ℝ) := by
    simp_rw [show ∀ j : Fin s, v ⟨j.val, by omega⟩ = 1 from fun j => by
      simp only [v, j.isLt, ↓reduceIte], Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hS1_filter : (Finset.univ.filter fun j : Fin (3 * s) => j.val < s).card = s :=
    Fin.card_filter_val_lt_of_le (by omega)
  have hE₁ : ∑ j : Fin (3 * s), v ⟨s + j.val, by omega⟩ ^ 2 =
      (s : ℝ) * (Real.sqrt 2 + 1) ^ 2 := by
    have hterm : ∀ j : Fin (3 * s), v ⟨s + j.val, by omega⟩ ^ 2 =
        if j.val < s then (Real.sqrt 2 + 1) ^ 2 else 0 := fun j => by
      dsimp only [v]
      rw [ite_eq_right (by omega : ¬ s + j.val < s)]
      by_cases hj : j.val < s
      · rw [ite_eq_left (by omega : s + j.val < 2 * s), ite_eq_left hj, neg_sq]
      · rw [ite_eq_right (by omega : ¬ s + j.val < 2 * s), ite_eq_right hj]
        ring
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, hS1_filter]
  have hQ : ∑ j : Fin (3 * s), v ⟨s + j.val, by omega⟩ = -(s : ℝ) * (Real.sqrt 2 + 1) := by
    have hterm : ∀ j : Fin (3 * s), v ⟨s + j.val, by omega⟩ =
        if j.val < s then -(Real.sqrt 2 + 1) else 0 := fun j => by
      dsimp only [v]
      rw [ite_eq_right (by omega : ¬ s + j.val < s)]
      by_cases hj : j.val < s
      · rw [ite_eq_left (by omega : s + j.val < 2 * s), ite_eq_left hj]
      · rw [ite_eq_right (by omega : ¬ s + j.val < 2 * s), ite_eq_right hj]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, hS1_filter]
    ring
  have hhi := (hripδ.2 v hv_sp).2
  simp only [daviesGribonvalMatrix] at hhi
  rw [hquad, hnorm, hE₀, hE₁, hP, hQ] at hhi
  have hnorm_pos : 0 < (s : ℝ) + (s : ℝ) * (Real.sqrt 2 + 1) ^ 2 := by positivity
  have heq_exact : (1 / 2) * (s : ℝ) + (3 / 2) * ((s : ℝ) * (Real.sqrt 2 + 1) ^ 2) -
      (1 + 0) / (s : ℝ) * (s : ℝ) * (-(s : ℝ) * (Real.sqrt 2 + 1)) +
      (2 * 0 + 0 ^ 2) / (2 * (s : ℝ)) * (-(s : ℝ) * (Real.sqrt 2 + 1)) ^ 2 =
      (1 + 1 / Real.sqrt 2) * ((s : ℝ) + (s : ℝ) * (Real.sqrt 2 + 1) ^ 2) := by
    have hsq1 : (Real.sqrt 2 + 1) ^ 2 = 3 + 2 * Real.sqrt 2 := by nlinarith [hrt2_sq]
    rw [hsq1]
    field_simp [hs_pos.ne', hrt2.ne']
    nlinarith [hrt2_sq]
  nlinarith

private lemma daviesGribonvalMatrix_l1_min {s : ℕ} (hs : 1 ≤ s)
    (w : Fin (4 * s) → ℝ)
    (hw : (daviesGribonvalMatrix s).mulVec w =
      (daviesGribonvalMatrix s).mulVec
        (restrictSupport (Finset.univ.filter fun j : Fin (4 * s) => j.val < s)
          (fun j : Fin (4 * s) => if j.val < s then 1 else 1 / (3 * (1 + (0 : ℝ)))))) :
    (s : ℝ) ≤ l1Norm w := by
  set S₀ : Finset (Fin (4 * s)) := Finset.univ.filter fun j => j.val < s
  set u : Fin (4 * s) → ℝ := fun j => if j.val < s then 1 else 1 / (3 * (1 + (0 : ℝ)))
  set x : Fin (4 * s) → ℝ := restrictSupport S₀ u
  have hS₀_card : S₀.card = s := Fin.card_filter_val_lt_of_le (by omega)
  have hS₀c_card : S₀ᶜ.card = 3 * s := by
    have h := Finset.card_add_card_compl S₀
    rw [Fintype.card_fin, hS₀_card] at h
    omega
  have hker : (daviesGribonvalShifted s 0).mulVec (w - x) = 0 := by
    change (daviesGribonvalMatrix s).mulVec (w - x) = 0
    rw [Matrix.mulVec_sub, hw, sub_self]
  obtain ⟨c, hc⟩ := daviesGribonvalShifted_ker_span hs (le_refl (0 : ℝ)) hker
  have hw_eq : w = x + c • u := eq_add_of_sub_eq' hc
  rw [l1Norm, ← Finset.sum_add_sum_compl S₀]
  have h1 : ∑ j ∈ S₀, |w j| = (s : ℝ) * |1 + c| := by
    have hterm : ∀ j ∈ S₀, |w j| = |1 + c| := fun j hj => by
      rw [hw_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, restrictSupport, hj, u,
        (Finset.mem_filter.mp hj).2, ↓reduceIte, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hS₀_card]
  have h2 : ∑ j ∈ S₀ᶜ, |w j| = (s : ℝ) * |c| := by
    have hterm : ∀ j ∈ S₀ᶜ, |w j| = |c| / 3 := fun j hj => by
      have hnotS : j ∉ S₀ := Finset.mem_compl.mp hj
      have hnotlt : ¬ j.val < s := fun h => hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      rw [hw_eq]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, restrictSupport, hnotS,
        u, hnotlt, ↓reduceIte, zero_add, add_zero, mul_one_div, abs_div]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hS₀c_card]
    push_cast
    ring
  rw [h1, h2]
  have htri : (1 : ℝ) ≤ |1 + c| + |c| := by
    have h1' : (1 : ℝ) = |1 + c - c| := by norm_num
    linarith [abs_sub (1 + c) c]
  nlinarith [Nat.cast_nonneg (α := ℝ) s]

/-- **Exact `δ_{2s} = 1 / √2` counterexample theorem** ([DaviesGribonval2009], [CaiZhang2014],
Theorem 2.2): for every `s ≥ 1`, `daviesGribonvalMatrix s` has exact `2s`-RIP constant `1 / √2`,
fails `HasNullSpaceProperty A s`, and admits two distinct Basis Pursuit minimizers `(x, z)` for
the same measurements `A x` with `x` `s`-sparse and nonzero. -/
theorem daviesGribonvalMatrix_sharp_failure {s : ℕ} (hs : 1 ≤ s) :
    let A := daviesGribonvalMatrix s
    HasRIP A (2 * s) (1 / Real.sqrt 2) ∧
      (∀ δ : ℝ, δ < 1 / Real.sqrt 2 → ¬ HasRIP A (2 * s) δ) ∧
      ¬ HasNullSpaceProperty A s ∧
      ∃ x z : Fin (4 * s) → ℝ,
        IsSparse s x ∧ x ≠ 0 ∧ z ≠ x ∧
          IsBasisPursuitSol A (A.mulVec x) x ∧
          IsBasisPursuitSol A (A.mulVec x) z := by
  dsimp only
  set A := daviesGribonvalMatrix s
  have hrip : HasRIP A (2 * s) (1 / Real.sqrt 2) := by
    simpa only [A, daviesGribonvalMatrix, mul_zero, add_zero] using
      daviesGribonvalShifted_hasRIP hs (le_refl 0) zero_le_one
  have hu_ker := daviesGribonvalShifted_mulVec_canon hs (le_refl (0 : ℝ))
  obtain ⟨hS₀_card, _, hx_sp, hx_ne0, hzx, hAz, hl1_x, hl1_z0⟩ :=
    daviesGribonvalShifted_bp_pair hs (le_refl (0 : ℝ))
  set u : Fin (4 * s) → ℝ := fun j => if j.val < s then 1 else 1 / (3 * (1 + (0 : ℝ)))
  set S₀ : Finset (Fin (4 * s)) := Finset.univ.filter fun j => j.val < s
  set x : Fin (4 * s) → ℝ := restrictSupport S₀ u
  set z : Fin (4 * s) → ℝ := -restrictSupport S₀ᶜ u
  have hl1_z : l1Norm z = (s : ℝ) := by simpa only [add_zero, div_one] using hl1_z0
  have hnotNSP : ¬ HasNullSpaceProperty A s := fun hnsp => by
    have hune : u ≠ 0 := fun h0 => by
      have h := congrFun h0 ⟨0, by omega⟩
      simp only [u, show (0 : ℕ) < s by omega, ↓reduceIte, Pi.zero_apply] at h
      norm_num at h
    have hlt := hnsp u hu_ker hune S₀ hS₀_card.le
    have hneg : l1Norm (restrictSupport S₀ᶜ u) = l1Norm z := (l1Norm_neg _).symm
    linarith
  exact ⟨hrip, fun _ hδ => daviesGribonvalMatrix_rip_tight hs hδ, hnotNSP, x, z, hx_sp, hx_ne0,
    hzx,
    ⟨rfl, fun w hw => hl1_x.symm ▸ daviesGribonvalMatrix_l1_min hs w hw⟩,
    ⟨hAz, fun w hw => hl1_z.symm ▸ daviesGribonvalMatrix_l1_min hs w hw⟩⟩

/-- **Strict Basis Pursuit failure at `δ_{2s} = 1 / √2 + ε`** ([DaviesGribonval2009],
[CaiZhang2014], Theorem 2.2): for every `s ≥ 1` and `ε > 0`,
`daviesGribonvalShifted s (min 1 (ε / 4))` has `2s`-RIP constant `1 / √2 + ε` yet admits a
nonzero `s`-sparse `x` and a vector `z` with `A z = A x` and strictly smaller `ℓ₁` norm
`l1Norm z < l1Norm x`. -/
theorem daviesGribonvalPerturbed_strict_failure {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    let A := daviesGribonvalShifted s (min 1 (ε / 4))
    HasRIP A (2 * s) (1 / Real.sqrt 2 + ε) ∧
      ∃ x z : Fin (4 * s) → ℝ,
        IsSparse s x ∧ x ≠ 0 ∧ A.mulVec z = A.mulVec x ∧
          l1Norm z < l1Norm x ∧ ¬ IsBasisPursuitSol A (A.mulVec x) x := by
  dsimp only
  set η := min 1 (ε / 4)
  set A := daviesGribonvalShifted s η
  have hη_pos : 0 < η := lt_min zero_lt_one (by linarith)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have h4η : 4 * η ≤ ε := by
    have : η ≤ ε / 4 := min_le_right _ _
    linarith
  have hrip : HasRIP A (2 * s) (1 / Real.sqrt 2 + ε) :=
    (daviesGribonvalShifted_hasRIP hs hη_pos.le hη_le1).mono le_rfl (by linarith)
  obtain ⟨_, _, hx_sp, hx_ne0, _, hAz, hl1_x, hl1_z⟩ :=
    daviesGribonvalShifted_bp_pair hs hη_pos.le
  have hlt_val : (s : ℝ) / (1 + η) < (s : ℝ) := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + η)]
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    nlinarith
  rw [← hl1_z, ← hl1_x] at hlt_val
  exact ⟨hrip, _, _, hx_sp, hx_ne0, hAz, hlt_val, fun hsol => not_lt_of_ge (hsol.2 _ hAz) hlt_val⟩

/-! ### 5. Iterative Hard Thresholding (IHT) and Needell–Tropp CoSaMP geometric contraction -/

/-- Hard thresholding operator `H_s(z)`: retains the canonical top-`s` coordinates of `z`. -/
@[expose] noncomputable def hardThreshold {N : ℕ} (s : ℕ) (z : Fin N → ℝ) : Fin N → ℝ :=
  restrictSupport (topSupport s z) z

/-- Single step `H_s(x + Aᵀ (y - A x))` of Iterative Hard Thresholding
([BlumensathDavies2009]). -/
@[expose] noncomputable def ihtStep {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (y : Fin m → ℝ) (s : ℕ) (x : Fin N → ℝ) : Fin N → ℝ :=
  hardThreshold s (x + A.transpose.mulVec (y - A.mulVec x))

/-- `t`-step `IHT` iterate starting from `0` ([BlumensathDavies2009]). -/
@[expose] noncomputable def ihtIter {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (y : Fin m → ℝ) (s t : ℕ) : Fin N → ℝ :=
  (ihtStep A y s)^[t] 0

private lemma isSparse_hardThreshold {N : ℕ} (s : ℕ) (z : Fin N → ℝ) :
    IsSparse s (hardThreshold s z) := by
  have hcard : (topSupport s z).card = min s N := (topSupport_spec s z).1
  refine ⟨topSupport s z, by omega, fun j hj => by
    simp only [hardThreshold, restrictSupport, hj, ↓reduceIte]⟩

private lemma l2NormSq_hardThreshold_sub_le {N s : ℕ} (z x : Fin N → ℝ)
    {S W : Finset (Fin N)} (hS : S.card ≤ s) (hxS : ∀ j, j ∉ S → x j = 0)
    (hTW : topSupport s z ⊆ W) (hSW : S ⊆ W) :
    l2NormSq (hardThreshold s z - restrictSupport W z) ≤ l2NormSq (x - restrictSupport W z) := by
  set T := topSupport s z
  have htop : l2Norm (restrictSupport S z) ≤ l2Norm (restrictSupport T z) :=
    (topSupport_spec s z).2.2.2 S hS
  have htop_sq : l2NormSq (restrictSupport S z) ≤ l2NormSq (restrictSupport T z) := by
    rw [← l2Norm_sq, ← l2Norm_sq]
    exact pow_le_pow_left₀ (l2Norm_nonneg _) htop 2
  have h1 : l2NormSq (hardThreshold s z - restrictSupport W z) =
      l2NormSq (restrictSupport W z) - l2NormSq (restrictSupport T z) := by
    have hsub : ∑ j ∈ W \ T, z j ^ 2 + ∑ j ∈ T, z j ^ 2 = ∑ j ∈ W, z j ^ 2 := Finset.sum_sdiff hTW
    have hterm : ∀ j : Fin N, (hardThreshold s z j - restrictSupport W z j) ^ 2 =
        if j ∈ W \ T then z j ^ 2 else 0 := fun j => by
      simp only [hardThreshold, restrictSupport, Finset.mem_sdiff]
      by_cases hjW : j ∈ W
      · by_cases hjT : j ∈ T
        · have hjT' : j ∈ topSupport s z := hjT
          simp only [hjW, hjT, hjT', not_true_eq_false, and_false, ↓reduceIte]
          ring
        · have hjT' : j ∉ topSupport s z := hjT
          simp only [hjW, hjT, hjT', not_false_eq_true, and_self, ↓reduceIte]
          ring
      · have hjT : j ∉ T := fun h => hjW (hTW h)
        have hjT' : j ∉ topSupport s z := hjT
        simp only [hjW, hjT, hjT', false_and, ↓reduceIte]
        ring
    rw [l2NormSq_restrictSupport_eq, l2NormSq_restrictSupport_eq, l2NormSq]
    simp only [Pi.sub_apply, hterm, Finset.sum_ite_mem, Finset.univ_inter]
    linarith
  have h2 : l2NormSq (restrictSupport W z) - l2NormSq (restrictSupport S z) ≤
      l2NormSq (x - restrictSupport W z) := by
    have hsub : ∑ j ∈ W \ S, z j ^ 2 + ∑ j ∈ S, z j ^ 2 = ∑ j ∈ W, z j ^ 2 := Finset.sum_sdiff hSW
    have hle : ∑ j ∈ W \ S, z j ^ 2 ≤ ∑ j : Fin N, (x j - restrictSupport W z j) ^ 2 := by
      have h1' : ∑ j ∈ W \ S, z j ^ 2 = ∑ j ∈ W \ S, (x j - restrictSupport W z j) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨hjW, hjS⟩ := Finset.mem_sdiff.mp hj
        simp only [hxS j hjS, restrictSupport, hjW, ↓reduceIte, zero_sub, neg_sq]
      rw [h1']
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    rw [l2NormSq_restrictSupport_eq, l2NormSq_restrictSupport_eq, l2NormSq]
    simp only [Pi.sub_apply]
    linarith
  linarith

/-- Hard thresholding `H_s(z)` is the closest `s`-sparse vector to `z` on any superset `W`
containing `topSupport s z` and `supp(x)`, hence `‖H_s(z) - x‖₂ ≤ 2 ‖(z - x)_W‖₂`. -/
private lemma l2Norm_hardThreshold_sub_le {N s : ℕ} (z x : Fin N → ℝ)
    {S W : Finset (Fin N)} (hS : S.card ≤ s) (hxS : ∀ j, j ∉ S → x j = 0)
    (hTW : topSupport s z ⊆ W) (hSW : S ⊆ W) :
    l2Norm (hardThreshold s z - x) ≤ 2 * l2Norm (restrictSupport W (z - x)) := by
  have hdist : l2Norm (hardThreshold s z - restrictSupport W z) ≤
      l2Norm (x - restrictSupport W z) := by
    rw [l2Norm, l2Norm]
    exact Real.sqrt_le_sqrt (l2NormSq_hardThreshold_sub_le z x hS hxS hTW hSW)
  have hsplit : hardThreshold s z - x =
      (hardThreshold s z - restrictSupport W z) + (restrictSupport W z - x) := funext fun j => by
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hneg : l2Norm (restrictSupport W z - x) = l2Norm (x - restrictSupport W z) := by
    rw [← l2Norm_neg (x - restrictSupport W z)]
    congr 1
    funext j
    simp only [Pi.neg_apply, Pi.sub_apply]
    ring
  have hrew : x - restrictSupport W z = -restrictSupport W (z - x) := funext fun j => by
    simp only [Pi.sub_apply, Pi.neg_apply, restrictSupport]
    by_cases hj : j ∈ W
    · simp only [hj, ↓reduceIte]
      ring
    · have hjS : j ∉ S := fun h => hj (hSW h)
      simp only [hj, ↓reduceIte, hxS j hjS, sub_zero, neg_zero]
  have htri : l2Norm (hardThreshold s z - x) ≤ 2 * l2Norm (x - restrictSupport W z) := by
    rw [hsplit]
    linarith [l2Norm_add_le (hardThreshold s z - restrictSupport W z) (restrictSupport W z - x)]
  rwa [hrew, l2Norm_neg] at htri

/-- Abstract geometric contraction induction shared by `IHT` and `CoSaMP`. -/
private lemma geom_contraction_iter {N s : ℕ} {step : (Fin N → ℝ) → Fin N → ℝ}
    {x : Fin N → ℝ} {ρ C ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC0 : 0 ≤ C) (hε0 : 0 ≤ ε)
    (hstep : ∀ z : Fin N → ℝ, IsSparse s z →
      IsSparse s (step z) ∧ l2Norm (step z - x) ≤ ρ * l2Norm (z - x) + C * ε)
    (t : ℕ) :
    IsSparse s (step^[t] 0) ∧
      l2Norm (step^[t] 0 - x) ≤ ρ ^ t * l2Norm x + C / (1 - ρ) * ε := by
  induction t with
  | zero =>
    refine ⟨⟨∅, Nat.zero_le s, fun _ _ => rfl⟩, ?_⟩
    simp only [Function.iterate_zero_apply, zero_sub, l2Norm_neg, pow_zero, one_mul]
    have hnn : 0 ≤ C / (1 - ρ) * ε := mul_nonneg (div_nonneg hC0 (by linarith)) hε0
    linarith
  | succ t ih =>
    obtain ⟨hsp, herr⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨hsp', h1⟩ := hstep (step^[t] 0) hsp
    refine ⟨hsp', ?_⟩
    have h2 : ρ * l2Norm (step^[t] 0 - x) + C * ε ≤
        ρ * (ρ ^ t * l2Norm x + C / (1 - ρ) * ε) + C * ε :=
      add_le_add (mul_le_mul_of_nonneg_left herr hρ0) le_rfl
    have halg : ρ * (ρ ^ t * l2Norm x + C / (1 - ρ) * ε) + C * ε =
        ρ ^ (t + 1) * l2Norm x + C / (1 - ρ) * ε := by
      have h1mρ : (1 - ρ) ≠ 0 := by linarith
      rw [pow_succ']
      field_simp [h1mρ]
      ring
    linarith

private lemma ihtStep_contraction {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ ε : ℝ}
    (hrip : HasRIP A (3 * s) δ) {x xCur : Fin N → ℝ} {y : Fin m → ℝ}
    {S : Finset (Fin N)} (hS : S.card ≤ s) (hxS : ∀ j, j ∉ S → x j = 0)
    (hxCur : IsSparse s xCur) (he : l2Norm (y - A.mulVec x) ≤ ε) :
    IsSparse s (ihtStep A y s xCur) ∧
      l2Norm (ihtStep A y s xCur - x) ≤ 2 * δ * l2Norm (xCur - x) + 2 * Real.sqrt (1 + δ) * ε := by
  obtain ⟨Scur, hScur, hxCurS⟩ := hxCur
  set e := y - A.mulVec x
  set z := xCur + A.transpose.mulVec (y - A.mulVec xCur)
  set T' := topSupport s z
  have hT'card : T'.card ≤ s := by
    have h : (topSupport s z).card = min s N := (topSupport_spec s z).1
    change (topSupport s z).card ≤ s
    omega
  let W := T' ∪ S
  let W' := W ∪ Scur
  have hW_card : W.card ≤ 2 * s := by
    dsimp only [W]
    finset_card
  have hW'_card : W'.card ≤ 3 * s := by
    dsimp only [W']
    finset_card
  have hz_sub : z - x = ((xCur - x) - A.transpose.mulVec (A.mulVec (xCur - x))) +
      A.transpose.mulVec e := by
    have hy : y - A.mulVec xCur = e - A.mulVec (xCur - x) := by
      simp only [e, Matrix.mulVec_sub]
      funext i
      simp only [Pi.sub_apply]
      ring
    simp only [z, hy, Matrix.mulVec_sub]
    funext j
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hres_split : restrictSupport W (z - x) =
      restrictSupport W ((xCur - x) - A.transpose.mulVec (A.mulVec (xCur - x))) +
        restrictSupport W (A.transpose.mulVec e) := funext fun j => by
    simp only [hz_sub, Pi.add_apply, restrictSupport]
    split_ifs <;> ring
  have h1 := l2Norm_hardThreshold_sub_le z x hS hxS Finset.subset_union_left
    Finset.subset_union_right
  have h2 : l2Norm (restrictSupport W ((xCur - x) - A.transpose.mulVec (A.mulVec (xCur - x)))) ≤
      δ * l2Norm (xCur - x) :=
    hrip.restricted_adj_sub_le W (xCur - x) ⟨W', hW'_card, Finset.subset_union_left, fun j hj => by
      have hjS : j ∉ S := fun h => hj (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hjSc : j ∉ Scur := fun h => hj (Finset.mem_union_right _ h)
      simp only [Pi.sub_apply, hxCurS j hjSc, hxS j hjS, sub_self]⟩
  have h3 : l2Norm (restrictSupport W (A.transpose.mulVec e)) ≤ Real.sqrt (1 + δ) * ε :=
    (hrip.restricted_adj_noise_le (by omega : W.card ≤ 3 * s) e).trans
      (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))
  refine ⟨isSparse_hardThreshold s z, ?_⟩
  rw [ihtStep]
  have htri : l2Norm (restrictSupport W (z - x)) ≤
      δ * l2Norm (xCur - x) + Real.sqrt (1 + δ) * ε := by
    rw [hres_split]
    linarith [l2Norm_add_le
      (restrictSupport W ((xCur - x) - A.transpose.mulVec (A.mulVec (xCur - x))))
      (restrictSupport W (A.transpose.mulVec e))]
  linarith

/-- **IHT finite-step geometric contraction for strictly `s`-sparse signals (`δ_{3s} < 1 / 2`)**
([BlumensathDavies2009], [FoucartRauhut2013]): if `HasRIP A (3 * s) δ` with `δ < 1 / 2` and `x` is
strictly `s`-sparse with `‖y - A x‖₂ ≤ ε`, then each `ihtIter A y s t` is `s`-sparse and satisfies
`‖xᵗ - x‖₂ ≤ (2 δ)ᵗ ‖x‖₂ + (2 √(1 + δ) / (1 - 2 δ)) ε`. -/
theorem ihtIter_contraction {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ ε : ℝ}
    (hrip : HasRIP A (3 * s) δ) (hδ : δ < 1 / 2)
    {x : Fin N → ℝ} {y : Fin m → ℝ} (hx : IsSparse s x) (he : l2Norm (y - A.mulVec x) ≤ ε)
    (t : ℕ) :
    IsSparse s (ihtIter A y s t) ∧
      l2Norm (ihtIter A y s t - x) ≤
        (2 * δ) ^ t * l2Norm x + 2 * Real.sqrt (1 + δ) / (1 - 2 * δ) * ε := by
  obtain ⟨S, hS, hxS⟩ := hx
  have hδ0 : 0 ≤ δ := hrip.1
  have hε0 : 0 ≤ ε := (l2Norm_nonneg _).trans he
  exact geom_contraction_iter (step := ihtStep A y s) (x := x) (ρ := 2 * δ)
    (C := 2 * Real.sqrt (1 + δ)) (ε := ε)
    (by linarith) (by linarith) (by positivity) hε0
    (fun _ hxCur => ihtStep_contraction hrip hS hxS hxCur he) t

open scoped Classical in
/-- Single step of `CoSaMP` ([NeedellTropp2009]): proxy support identification (`topSupport (2*s)`),
support merge, support-restricted least squares (`leastSquaresOnSupport`), and hard-threshold
pruning (`hardThreshold s`). -/
@[expose] noncomputable def cosampStep {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (y : Fin m → ℝ) (s : ℕ) (x : Fin N → ℝ) : Fin N → ℝ :=
  let Ω := topSupport (2 * s) (A.transpose.mulVec (y - A.mulVec x))
  let U := supportSet x ∪ Ω
  hardThreshold s (leastSquaresOnSupport A U y)

/-- `t`-step `CoSaMP` iterate starting from `0` ([NeedellTropp2009]). -/
@[expose] noncomputable def cosampIter {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (y : Fin m → ℝ) (s t : ℕ) : Fin N → ℝ :=
  (cosampStep A y s)^[t] 0

/-- Explicit `CoSaMP` geometric contraction rate `ρ = 2 δ (1 + δ) / (1 - δ)`. -/
@[expose] noncomputable def cosampRho (δ : ℝ) : ℝ :=
  2 * δ * (1 + δ) / (1 - δ)

/-- Explicit `CoSaMP` per-step noise factor `2 (2 + δ) √(1 + δ) / (1 - δ)`. -/
@[expose] noncomputable def cosampNoiseStep (δ : ℝ) : ℝ :=
  2 * (2 + δ) * Real.sqrt (1 + δ) / (1 - δ)

private lemma l2Norm_sdiff_topSupport_le {N k : ℕ} (g : Fin N → ℝ)
    {R : Finset (Fin N)} (hR : R.card ≤ k) :
    l2Norm (restrictSupport (R \ topSupport k g) g) ≤
      l2Norm (restrictSupport (topSupport k g \ R) g) := by
  classical
  set Ω := topSupport k g
  have h1 := (topSupport_spec k g).2.2.2 R hR
  have hsq : l2NormSq (restrictSupport R g) ≤ l2NormSq (restrictSupport Ω g) := by
    rw [← l2Norm_sq, ← l2Norm_sq]
    exact pow_le_pow_left₀ (l2Norm_nonneg _) h1 2
  rw [l2NormSq_restrictSupport_eq, l2NormSq_restrictSupport_eq] at hsq
  have hdisj1 : Disjoint (R ∩ Ω) (R \ Ω) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hdisj2 : Disjoint (R ∩ Ω) (Ω \ R) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hU1 : (R ∩ Ω) ∪ (R \ Ω) = R := by
    ext a
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hU2 : (R ∩ Ω) ∪ (Ω \ R) = Ω := by
    ext a
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hs1 : ∑ j ∈ R, g j ^ 2 = ∑ j ∈ R ∩ Ω, g j ^ 2 + ∑ j ∈ R \ Ω, g j ^ 2 := by
    rw [← Finset.sum_union hdisj1, hU1]
  have hs2 : ∑ j ∈ Ω, g j ^ 2 = ∑ j ∈ R ∩ Ω, g j ^ 2 + ∑ j ∈ Ω \ R, g j ^ 2 := by
    rw [← Finset.sum_union hdisj2, hU2]
  rw [l2Norm, l2Norm, l2NormSq_restrictSupport_eq, l2NormSq_restrictSupport_eq]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma cosamp_restrict_compl_le {N : ℕ} {x xCur : Fin N → ℝ}
    {S Ω : Finset (Fin N)} (hxS : ∀ j, j ∉ S → x j = 0) :
    let U := supportSet xCur ∪ Ω
    let R := S ∪ supportSet xCur
    l2Norm (restrictSupport Uᶜ x) ≤ l2Norm (restrictSupport (R \ Ω) (x - xCur)) := by
  classical
  intro U R
  have heq : restrictSupport Uᶜ x = restrictSupport (S \ U) (x - xCur) := funext fun j => by
    simp only [restrictSupport, Finset.mem_compl, Finset.mem_sdiff, Pi.sub_apply]
    by_cases hjU : j ∈ U
    · simp only [hjU, not_true_eq_false, and_false, ↓reduceIte]
    · have hjx : xCur j = 0 := by
        by_contra hne
        exact hjU (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
      by_cases hjS : j ∈ S
      · simp only [hjU, hjS, not_false_eq_true, and_self, ↓reduceIte, hjx, sub_zero]
      · simp only [hjU, hjS, not_false_eq_true, false_and, ↓reduceIte, hxS j hjS]
  have hsub : S \ U ⊆ R \ Ω := fun j hj => by
    obtain ⟨hjS, hjU⟩ := Finset.mem_sdiff.mp hj
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_union_left _ hjS, fun h => hjU (Finset.mem_union_right _ h)⟩
  rw [heq]
  exact l2Norm_mono_subset hsub (x - xCur)

private lemma cosamp_sdiff_v_bound {m N : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ ε : ℝ}
    {R Ω : Finset (Fin N)} {v g : Fin N → ℝ} {e : Fin m → ℝ}
    (hv_R : ∀ j : Fin N, j ∉ R → v j = 0)
    (hg_eq : g = A.transpose.mulVec (A.mulVec v) + A.transpose.mulVec e)
    (htop_g : l2Norm (restrictSupport (R \ Ω) g) ≤ l2Norm (restrictSupport (Ω \ R) g))
    (hrip_pair : ∀ S' : Finset (Fin N), S' ⊆ R ∪ Ω →
      l2Norm (restrictSupport S' (v - A.transpose.mulVec (A.mulVec v))) ≤ δ * l2Norm v ∧
      l2Norm (restrictSupport S' (A.transpose.mulVec e)) ≤ Real.sqrt (1 + δ) * ε) :
    l2Norm (restrictSupport (R \ Ω) v) ≤ 2 * δ * l2Norm v + 2 * Real.sqrt (1 + δ) * ε := by
  classical
  have hΩR_g : l2Norm (restrictSupport (Ω \ R) g) ≤ δ * l2Norm v + Real.sqrt (1 + δ) * ε := by
    have hrew : restrictSupport (Ω \ R) g =
        -restrictSupport (Ω \ R) (v - A.transpose.mulVec (A.mulVec v)) +
          restrictSupport (Ω \ R) (A.transpose.mulVec e) := funext fun j => by
      simp only [hg_eq, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, restrictSupport]
      by_cases hj : j ∈ Ω \ R
      · simp only [hj, ↓reduceIte, hv_R j (Finset.mem_sdiff.mp hj).2, zero_sub, neg_neg]
      · simp only [hj, ↓reduceIte, neg_zero, add_zero]
    rw [hrew]
    obtain ⟨h1, h2⟩ := hrip_pair (Ω \ R) (Finset.sdiff_subset.trans Finset.subset_union_right)
    rw [← l2Norm_neg] at h1
    linarith [l2Norm_add_le (-restrictSupport (Ω \ R) (v - A.transpose.mulVec (A.mulVec v)))
      (restrictSupport (Ω \ R) (A.transpose.mulVec e))]
  have hrew : restrictSupport (R \ Ω) v =
      restrictSupport (R \ Ω) (v - A.transpose.mulVec (A.mulVec v)) +
        (restrictSupport (R \ Ω) g - restrictSupport (R \ Ω) (A.transpose.mulVec e)) :=
    funext fun j => by
      simp only [hg_eq, Pi.add_apply, Pi.sub_apply, restrictSupport]
      split_ifs <;> ring
  rw [hrew]
  obtain ⟨h1, h2⟩ := hrip_pair (R \ Ω) (Finset.sdiff_subset.trans Finset.subset_union_left)
  linarith [l2Norm_add_le (restrictSupport (R \ Ω) (v - A.transpose.mulVec (A.mulVec v)))
      (restrictSupport (R \ Ω) g - restrictSupport (R \ Ω) (A.transpose.mulVec e)),
    l2Norm_sub_le_add (restrictSupport (R \ Ω) g) (restrictSupport (R \ Ω) (A.transpose.mulVec e))]

private lemma cosamp_support_ident_bound {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ ε : ℝ}
    (hrip : HasRIP A (4 * s) δ) {x xCur : Fin N → ℝ} {y : Fin m → ℝ}
    {S : Finset (Fin N)} (hS : S.card ≤ s) (hxS : ∀ j, j ∉ S → x j = 0)
    (hxCur : IsSparse s xCur) (he : l2Norm (y - A.mulVec x) ≤ ε) :
    let Ω := topSupport (2 * s) (A.transpose.mulVec (y - A.mulVec xCur))
    let U := supportSet xCur ∪ Ω
    l2Norm (restrictSupport Uᶜ x) ≤ 2 * δ * l2Norm (xCur - x) + 2 * Real.sqrt (1 + δ) * ε := by
  classical
  intro Ω U
  set e := y - A.mulVec x
  set v := x - xCur
  set g := A.transpose.mulVec (y - A.mulVec xCur)
  have hxCur_card : (supportSet xCur).card ≤ s := (isSparse_iff_card_supportSet_le xCur).mp hxCur
  have hΩ_card : Ω.card ≤ 2 * s := by
    have h : (topSupport (2 * s) g).card = min (2 * s) N := (topSupport_spec (2 * s) g).1
    change (topSupport (2 * s) g).card ≤ 2 * s
    omega
  let R := S ∪ supportSet xCur
  have hR_card : R.card ≤ 2 * s := by
    dsimp only [R]
    finset_card
  have hv_R : ∀ j : Fin N, j ∉ R → v j = 0 := fun j hj => by
    have hjx : j ∉ supportSet xCur := fun h => hj (Finset.mem_union_right _ h)
    simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjx
    simp only [v, Pi.sub_apply, hxS j fun h => hj (Finset.mem_union_left _ h), hjx, sub_self]
  have hRΩ_card : (R ∪ Ω).card ≤ 4 * s := by finset_card
  have hg_eq : g = A.transpose.mulVec (A.mulVec v) + A.transpose.mulVec e := by
    have hy : y - A.mulVec xCur = A.mulVec v + e := by
      simp only [v, e, Matrix.mulVec_sub]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    simp only [g, hy, Matrix.mulVec_add]
  have hRΩ_v := cosamp_sdiff_v_bound hv_R hg_eq (l2Norm_sdiff_topSupport_le g hR_card) fun S' hS' =>
    ⟨hrip.restricted_adj_sub_le S' v
      ⟨R ∪ Ω, hRΩ_card, hS', fun j hj => hv_R j (fun h => hj (Finset.mem_union_left _ h))⟩,
     (hrip.restricted_adj_noise_le (S := S') ((Finset.card_le_card hS').trans hRΩ_card) e).trans
      (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))⟩
  have hv_symm : l2Norm v = l2Norm (xCur - x) := by
    rw [← l2Norm_neg (xCur - x)]
    congr 1
    funext j
    simp only [v, Pi.neg_apply, Pi.sub_apply]
    ring
  rw [← hv_symm]
  exact (cosamp_restrict_compl_le hxS).trans hRΩ_v

private lemma cosamp_ls_residual_id {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (U : Finset (Fin N)) (x : Fin N → ℝ) (y : Fin m → ℝ) :
    let e := y - A.mulVec x
    let w := leastSquaresOnSupport A U y - restrictSupport U x
    w = restrictSupport U (w - A.transpose.mulVec (A.mulVec w)) -
      restrictSupport U (restrictSupport Uᶜ x -
        A.transpose.mulVec (A.mulVec (restrictSupport Uᶜ x))) +
      restrictSupport U (A.transpose.mulVec e) := by
  intro e w
  set b := leastSquaresOnSupport A U y
  have hb_spec := leastSquaresOnSupport_spec A U y
  have hwU : ∀ j : Fin N, j ∉ U → w j = 0 := fun j hj => by
    simp only [w, Pi.sub_apply, hb_spec.1 j hj, restrictSupport, hj, ↓reduceIte, sub_self]
  have hnorm_eq : restrictSupport U (A.transpose.mulVec (y - A.mulVec b)) = 0 := funext fun j => by
    simp only [restrictSupport, Pi.zero_apply]
    by_cases hj : j ∈ U
    · rw [ite_eq_left hj]
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply] using
        hb_spec.2 j hj
    · exact ite_eq_right hj
  have hyb : y - A.mulVec b = A.mulVec (restrictSupport Uᶜ x) - A.mulVec w + e := by
    have hx_split : x - b = restrictSupport Uᶜ x - w := funext fun j => by
      simp only [w, Pi.sub_apply, restrictSupport, Finset.mem_compl]
      by_cases hj : j ∈ U <;>
        simp only [hj, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> ring
    have h1 : y - A.mulVec b = A.mulVec (x - b) + e := by
      simp only [e, Matrix.mulVec_sub]
      funext i
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [h1, hx_split, Matrix.mulVec_sub]
  funext j
  have h0 := congrFun hnorm_eq j
  simp only [hyb, Matrix.mulVec_add, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply,
    Pi.zero_apply, restrictSupport, Finset.mem_compl] at h0 ⊢
  by_cases hj : j ∈ U
  · simp only [hj, not_true_eq_false, ↓reduceIte] at h0 ⊢
    linarith
  · simp only [hj, ↓reduceIte, sub_self, add_zero, hwU j hj]

private lemma cosamp_least_squares_bound {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ ε : ℝ}
    (hrip : HasRIP A (4 * s) δ) (h1mδ : 0 < 1 - δ) {x : Fin N → ℝ} {y : Fin m → ℝ}
    {S U : Finset (Fin N)} (hxS : ∀ j, j ∉ S → x j = 0)
    (hU_card : U.card ≤ 3 * s) (hUS_card : (U ∪ S).card ≤ 4 * s)
    (he : l2Norm (y - A.mulVec x) ≤ ε) :
    l2Norm (leastSquaresOnSupport A U y - restrictSupport U x) ≤
      δ / (1 - δ) * l2Norm (restrictSupport Uᶜ x) + Real.sqrt (1 + δ) / (1 - δ) * ε := by
  set e := y - A.mulVec x
  set w := leastSquaresOnSupport A U y - restrictSupport U x
  have hwU : ∀ j : Fin N, j ∉ U → w j = 0 := fun j hj => by
    simp only [w, Pi.sub_apply, (leastSquaresOnSupport_spec A U y).1 j hj, restrictSupport, hj,
      ↓reduceIte, sub_self]
  have h1 := hrip.restricted_adj_sub_le U w ⟨U, by omega, Finset.Subset.refl U, hwU⟩
  have h2 := hrip.restricted_adj_sub_le U (restrictSupport Uᶜ x)
    ⟨U ∪ S, hUS_card, Finset.subset_union_left, fun j hj => by
      simp only [restrictSupport, hxS j fun h => hj (Finset.mem_union_right _ h), ite_self]⟩
  have h3 := (hrip.restricted_adj_noise_le (by omega : U.card ≤ 4 * s) e).trans
    (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))
  have hw_id : w = restrictSupport U (w - A.transpose.mulVec (A.mulVec w)) -
      restrictSupport U (restrictSupport Uᶜ x -
        A.transpose.mulVec (A.mulVec (restrictSupport Uᶜ x))) +
      restrictSupport U (A.transpose.mulVec e) := cosamp_ls_residual_id A U x y
  have htri1 : l2Norm w ≤
      l2Norm (restrictSupport U (w - A.transpose.mulVec (A.mulVec w)) -
        restrictSupport U (restrictSupport Uᶜ x -
          A.transpose.mulVec (A.mulVec (restrictSupport Uᶜ x)))) +
      l2Norm (restrictSupport U (A.transpose.mulVec e)) := by
    conv_lhs => rw [hw_id]
    exact l2Norm_add_le _ _
  have htri2 := l2Norm_sub_le_add (restrictSupport U (w - A.transpose.mulVec (A.mulVec w)))
    (restrictSupport U (restrictSupport Uᶜ x -
      A.transpose.mulVec (A.mulVec (restrictSupport Uᶜ x))))
  have hdiv := (le_div_iff₀ h1mδ).mpr (by linarith :
    l2Norm w * (1 - δ) ≤ δ * l2Norm (restrictSupport Uᶜ x) + Real.sqrt (1 + δ) * ε)
  have heq : (δ * l2Norm (restrictSupport Uᶜ x) + Real.sqrt (1 + δ) * ε) / (1 - δ) =
      δ / (1 - δ) * l2Norm (restrictSupport Uᶜ x) + Real.sqrt (1 + δ) / (1 - δ) * ε := by
    field_simp [h1mδ.ne']
  linarith

private lemma cosampStep_contraction {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ ε : ℝ}
    (hrip : HasRIP A (4 * s) δ) (h1mδ : 0 < 1 - δ) {x xCur : Fin N → ℝ} {y : Fin m → ℝ}
    {S : Finset (Fin N)} (hS : S.card ≤ s) (hxS : ∀ j, j ∉ S → x j = 0)
    (hxCur : IsSparse s xCur) (he : l2Norm (y - A.mulVec x) ≤ ε) :
    IsSparse s (cosampStep A y s xCur) ∧
      l2Norm (cosampStep A y s xCur - x) ≤
        cosampRho δ * l2Norm (xCur - x) + cosampNoiseStep δ * ε := by
  classical
  have hδ0 : 0 ≤ δ := hrip.1
  set Ω := topSupport (2 * s) (A.transpose.mulVec (y - A.mulVec xCur))
  set U := supportSet xCur ∪ Ω
  set b := leastSquaresOnSupport A U y
  set w := b - restrictSupport U x
  have hxCur_card : (supportSet xCur).card ≤ s := (isSparse_iff_card_supportSet_le xCur).mp hxCur
  have hΩ_card : Ω.card ≤ 2 * s := by
    have h : Ω.card = min (2 * s) N := (topSupport_spec (2 * s) _).1
    omega
  have hU_card : U.card ≤ 3 * s := by
    dsimp only [U]
    finset_card
  have hUS_card : (U ∪ S).card ≤ 4 * s := by finset_card
  have hxUc_le := cosamp_support_ident_bound hrip hS hxS hxCur he
  have hw_bound := cosamp_least_squares_bound hrip h1mδ hxS hU_card hUS_card he
  refine ⟨isSparse_hardThreshold s b, ?_⟩
  change l2Norm (hardThreshold s b - x) ≤ _
  have hxU_sp : ∀ j : Fin N, j ∉ S ∩ U → restrictSupport U x j = 0 := fun j hj => by
    by_cases hjU : j ∈ U
    · simp only [restrictSupport, hjU, ↓reduceIte,
        hxS j fun h => hj (Finset.mem_inter.mpr ⟨h, hjU⟩)]
    · simp only [restrictSupport, hjU, ↓reduceIte]
  have hht := l2Norm_hardThreshold_sub_le b (restrictSupport U x)
    ((Finset.card_le_card Finset.inter_subset_left).trans hS) hxU_sp
    (Finset.subset_univ _) (Finset.subset_univ _)
  rw [show restrictSupport Finset.univ (b - restrictSupport U x) = w from
    funext fun j => by simp only [w, restrictSupport, Finset.mem_univ, ↓reduceIte]] at hht
  have hsplit_final : hardThreshold s b - x =
      (hardThreshold s b - restrictSupport U x) - restrictSupport Uᶜ x := funext fun j => by
    simp only [Pi.sub_apply, restrictSupport, Finset.mem_compl]
    by_cases hj : j ∈ U <;>
      simp only [hj, not_true_eq_false, not_false_eq_true, ↓reduceIte] <;> ring
  have hfinal_tri : l2Norm (hardThreshold s b - x) ≤
      2 * l2Norm w + l2Norm (restrictSupport Uᶜ x) := by
    rw [hsplit_final]
    linarith [l2Norm_sub_le_add (hardThreshold s b - restrictSupport U x) (restrictSupport Uᶜ x)]
  have hcomb1 : 2 * l2Norm w + l2Norm (restrictSupport Uᶜ x) ≤
      (1 + δ) / (1 - δ) * l2Norm (restrictSupport Uᶜ x) + 2 * Real.sqrt (1 + δ) / (1 - δ) * ε := by
    have hmul := mul_le_mul_of_nonneg_left hw_bound (by norm_num : (0 : ℝ) ≤ 2)
    have halg : 2 * (δ / (1 - δ) * l2Norm (restrictSupport Uᶜ x) +
          Real.sqrt (1 + δ) / (1 - δ) * ε) + l2Norm (restrictSupport Uᶜ x) =
        (1 + δ) / (1 - δ) * l2Norm (restrictSupport Uᶜ x) +
          2 * Real.sqrt (1 + δ) / (1 - δ) * ε := by
      field_simp [h1mδ.ne']
      ring
    linarith
  have hcomb2 : (1 + δ) / (1 - δ) * l2Norm (restrictSupport Uᶜ x) ≤
      (1 + δ) / (1 - δ) * (2 * δ * l2Norm (xCur - x) + 2 * Real.sqrt (1 + δ) * ε) :=
    mul_le_mul_of_nonneg_left hxUc_le (div_nonneg (by linarith) h1mδ.le)
  have halg_final : (1 + δ) / (1 - δ) * (2 * δ * l2Norm (xCur - x) + 2 * Real.sqrt (1 + δ) * ε) +
        2 * Real.sqrt (1 + δ) / (1 - δ) * ε =
      cosampRho δ * l2Norm (xCur - x) + cosampNoiseStep δ * ε := by
    simp only [cosampRho, cosampNoiseStep]
    field_simp [h1mδ.ne']
    ring
  linarith

/-- **CoSaMP finite-step geometric contraction for strictly `s`-sparse signals
(`2 δ_{4s}² + 3 δ_{4s} < 1`)** ([NeedellTropp2009], [FoucartRauhut2013]): if `HasRIP A (4 * s) δ`
with `2 δ² + 3 δ < 1` and `x` is strictly `s`-sparse with `‖y - A x‖₂ ≤ ε`, then
`cosampRho δ ∈ [0, 1)` and each `cosampIter A y s t` is `s`-sparse and satisfies
`‖xᵗ - x‖₂ ≤ (cosampRho δ)ᵗ ‖x‖₂ + (cosampNoiseStep δ / (1 - cosampRho δ)) ε`. -/
theorem cosampIter_contraction {m N s : ℕ} {A : Matrix (Fin m) (Fin N) ℝ} {δ ε : ℝ}
    (hrip : HasRIP A (4 * s) δ) (hδ : 2 * δ ^ 2 + 3 * δ < 1)
    {x : Fin N → ℝ} {y : Fin m → ℝ} (hx : IsSparse s x) (he : l2Norm (y - A.mulVec x) ≤ ε)
    (t : ℕ) :
    IsSparse s (cosampIter A y s t) ∧
      0 ≤ cosampRho δ ∧ cosampRho δ < 1 ∧
      l2Norm (cosampIter A y s t - x) ≤
        (cosampRho δ) ^ t * l2Norm x +
          cosampNoiseStep δ / (1 - cosampRho δ) * ε := by
  obtain ⟨S, hS, hxS⟩ := hx
  have hδ0 : 0 ≤ δ := hrip.1
  have h1mδ : 0 < 1 - δ := by nlinarith
  have hε0 : 0 ≤ ε := (l2Norm_nonneg _).trans he
  have hρ0 : 0 ≤ cosampRho δ := div_nonneg (by positivity) h1mδ.le
  have hρ1 : cosampRho δ < 1 := by
    rw [cosampRho, div_lt_one h1mδ]
    nlinarith
  have hC0 : 0 ≤ cosampNoiseStep δ := div_nonneg (by positivity) h1mδ.le
  have hmain := geom_contraction_iter (s := s) (step := cosampStep A y s) (x := x)
    (ρ := cosampRho δ) (C := cosampNoiseStep δ) (ε := ε) hρ0 hρ1 hC0 hε0
    (fun _ hxCur => cosampStep_contraction hrip h1mδ hS hxS hxCur he) t
  exact ⟨hmain.1, hρ0, hρ1, hmain.2⟩

end Cslib.CompressedSensing
