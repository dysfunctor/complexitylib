/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Field-Independent Random Row-Sample Rank Lemma

Proves the random row-sample rank lemma for systematic matroids `M([-I_m | M])` over an arbitrary
field `F`: for `M ∈ F^{m × n}` and any column subset `X₀ ⊆ Fin n` of size `1 ≤ s < g(M_M)`
(which forces `1 ≤ m`, `1 ≤ n`, and finite primal girth `d = g(M_M)`), sampling
`T = ⌈2 m s / (d - s)⌉` i.i.d. uniform rows `y : Fin T → Fin m` yields
`Pr[rank(M[y, X₀]) < s] ≤ 2 / s` and `E[rank(M[y, X₀])] ≥ s - 2`.

## Main results

* `Cslib.Circuits.Linear.MatroidGirthLB.random_row_sample_rank_lemma`: Theorem 4.1, stochastic
  domination of the row-appending rank process by a binomial distribution and Chebyshev tail bound.
* `Cslib.Circuits.Linear.MatroidGirthLB.hammingWeight_of_supported`,
  `Cslib.Circuits.Linear.MatroidGirthLB.rank_le_card_cols`: weight and matrix-rank helpers
  reused by the depth-3 circuit lower bound.

## References

* [A. Gál, K. A. Hansen, M. Koucký, P. Pudlák, E. Viola, *Tight Bounds on Computing
  Error-Correcting Codes by Bounded-Depth Circuits with Arbitrary Gates*]
  [GalHansenKouckyPudlakViola2013]
* [P. Pudlák, *Communication in bounded depth circuits*][Pudlak1994]
* [S. Jukna, *Boolean Function Complexity*][Jukna2012]
-/

public section

open scoped BigOperators

namespace Cslib.Circuits.Linear.MatroidGirthLB

/-! ## Basic Weight and Matrix Rank Helpers -/

/-- Any vector vanishing outside `X₀` has Hamming weight at most `|X₀|`. -/
theorem hammingWeight_of_supported {n : ℕ} {F : Type*} [Zero F]
    (X₀ : Finset (Fin n)) (x : Fin n → F) (hx : ∀ j, j ∉ X₀ → x j = 0) :
    hammingWeight x ≤ X₀.card := by
  classical
  unfold hammingWeight
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  by_contra hnot
  exact hj (hx j hnot)

private lemma rank_add_finrank_ker {t : ℕ} {α : Type*} [Fintype α]
    {F : Type*} [Field F] (A : Matrix (Fin t) α F) :
    A.rank + Module.finrank F (LinearMap.ker A.mulVecLin) = Fintype.card α := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi] at h
  exact h

/-- The rank of a matrix is at most its number of columns. -/
theorem rank_le_card_cols {t : ℕ} {α : Type*} [Fintype α]
    {F : Type*} [Field F] (A : Matrix (Fin t) α F) :
    A.rank ≤ Fintype.card α := by
  have h := rank_add_finrank_ker A
  omega

/-! ## Rank & Kernel Row-Appending Helpers -/

private noncomputable def subRank {m n t : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) (X₀ : Finset (Fin n)) (y : Fin t → Fin m) : ℕ :=
  (M.submatrix y (fun j : {j // j ∈ X₀} => j.val)).rank

private def rowDotLin {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) (X₀ : Finset (Fin n)) (r : Fin m) :
    ({j // j ∈ X₀} → F) →ₗ[F] F where
  toFun v := ∑ j : {j // j ∈ X₀}, M r j.val * v j
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

private lemma ker_submatrix_cons {m n t : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) (X₀ : Finset (Fin n))
    (y : Fin t → Fin m) (r : Fin m) :
    LinearMap.ker (M.submatrix (Fin.cons r y) (fun j : {j // j ∈ X₀} => j.val)).mulVecLin =
      LinearMap.ker (M.submatrix y (fun j : {j // j ∈ X₀} => j.val)).mulVecLin ⊓
        LinearMap.ker (rowDotLin M X₀ r) := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_inf, Matrix.mulVecLin_apply]
  constructor
  · intro hv
    refine ⟨?_, ?_⟩
    · ext i
      simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using congr_fun hv i.succ
    · simpa [rowDotLin, Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using congr_fun hv 0
  · rintro ⟨hy, hr⟩
    ext i
    refine Fin.cases ?_ ?_ i
    · simpa [rowDotLin, Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hr
    · intro k
      simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using congr_fun hy k

private lemma finrank_ker_inf_ker_le {V : Type*} {F : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (K : Submodule F V) (f : V →ₗ[F] F) :
    Module.finrank F K ≤ Module.finrank F ↥(K ⊓ LinearMap.ker f) + 1 ∧
      Module.finrank F ↥(K ⊓ LinearMap.ker f) ≤ Module.finrank F K ∧
      ((∃ v ∈ K, f v ≠ 0) →
        Module.finrank F ↥(K ⊓ LinearMap.ker f) + 1 = Module.finrank F K) := by
  let g : K →ₗ[F] F := f.domRestrict K
  have hrn : Module.finrank F (LinearMap.range g) + Module.finrank F (LinearMap.ker g) =
      Module.finrank F K := LinearMap.finrank_range_add_finrank_ker g
  have hker_eq : Module.finrank F (LinearMap.ker g) = Module.finrank F ↥(K ⊓ LinearMap.ker f) := by
    let e : LinearMap.ker g ≃ₗ[F] ↥(K ⊓ LinearMap.ker f) :=
      { toFun := fun x => ⟨x.val.val, ⟨x.val.property, LinearMap.mem_ker.mp x.property⟩⟩
        invFun := fun x => ⟨⟨x.val, x.property.1⟩, LinearMap.mem_ker.mpr x.property.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hrange_le : Module.finrank F (LinearMap.range g) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range g)
  refine ⟨by omega, by omega, ?_⟩
  rintro ⟨v, hvK, hfv⟩
  have hrange_pos : 0 < Module.finrank F (LinearMap.range g) := by
    have : Nontrivial (LinearMap.range g) :=
      ⟨⟨⟨f v, ⟨⟨v, hvK⟩, rfl⟩⟩, 0, fun h => hfv (congr_arg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  omega

private lemma rank_submatrix_cons_bounds {m n t : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) (X₀ : Finset (Fin n))
    (y : Fin t → Fin m) (r : Fin m) :
    subRank M X₀ y ≤ subRank M X₀ (Fin.cons r y) ∧
      subRank M X₀ (Fin.cons r y) ≤ subRank M X₀ y + 1 := by
  have h1 := rank_add_finrank_ker (M.submatrix y (fun j : {j // j ∈ X₀} => j.val))
  have h2 := rank_add_finrank_ker (M.submatrix (Fin.cons r y) (fun j : {j // j ∈ X₀} => j.val))
  rw [ker_submatrix_cons] at h2
  have hk := finrank_ker_inf_ker_le
    (LinearMap.ker (M.submatrix y (fun j : {j // j ∈ X₀} => j.val)).mulVecLin) (rowDotLin M X₀ r)
  dsimp only [subRank]
  omega

private lemma rank_submatrix_cons_jump_count {m n t : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) (X₀ : Finset (Fin n))
    (y : Fin t → Fin m) (hlt : subRank M X₀ y < X₀.card) :
    (Finset.univ.filter fun r : Fin m =>
      subRank M X₀ (Fin.cons r y) ≤ subRank M X₀ y).card ≤
      m - ((matroidGirth M).toNat - X₀.card) := by
  classical
  set A := M.submatrix y (fun j : {j // j ∈ X₀} => j.val)
  have hltA : A.rank < X₀.card := hlt
  have hker_pos : 0 < Module.finrank F (LinearMap.ker A.mulVecLin) := by
    have h := rank_add_finrank_ker A
    simp only [Fintype.card_coe] at h
    omega
  have hker_ne : LinearMap.ker A.mulVecLin ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let x : Fin n → F := fun j => if h : j ∈ X₀ then v ⟨j, h⟩ else 0
  have hx_ne : x ≠ 0 := fun hx0 => hv_ne <| by
    ext ⟨j, hj⟩
    simpa [x, hj] using congr_fun hx0 j
  have hx_wt : hammingWeight x ≤ X₀.card :=
    hammingWeight_of_supported X₀ x fun j hj => by simp [x, hj]
  have hMx_wt : (matroidGirth M).toNat - X₀.card ≤ hammingWeight (M.mulVec x) := by
    have hg := ENat.toNat_le_of_le_natCast (matroidGirth_le M hx_ne)
    omega
  have hMx_eq : ∀ r : Fin m, (M.mulVec x) r = rowDotLin M X₀ r v := by
    intro r
    change (∑ j : Fin n, M r j * x j) = ∑ j : {j // j ∈ X₀}, M r j.val * v j
    rw [← Finset.sum_subset (Finset.subset_univ X₀)]
    · rw [← Finset.sum_coe_sort X₀ (fun j => M r j * x j)]
      exact Finset.sum_congr rfl fun j _ => by simp [x, j.property]
    · intro j _ hj
      simp [x, hj]
  let S_jump : Finset (Fin m) := Finset.univ.filter fun r : Fin m => (M.mulVec x) r ≠ 0
  let S_stay : Finset (Fin m) :=
    Finset.univ.filter fun r : Fin m => subRank M X₀ (Fin.cons r y) ≤ A.rank
  have hdisj : Disjoint S_stay S_jump := by
    rw [Finset.disjoint_left]
    intro r hr_stay hr_jump
    simp only [S_stay, S_jump, Finset.mem_filter, Finset.mem_univ, true_and] at hr_stay hr_jump
    rw [hMx_eq r] at hr_jump
    have h1 := rank_add_finrank_ker A
    have h2 := rank_add_finrank_ker (M.submatrix (Fin.cons r y) (fun j : {j // j ∈ X₀} => j.val))
    have hker_c :
        LinearMap.ker (M.submatrix (Fin.cons r y) (fun j : {j // j ∈ X₀} => j.val)).mulVecLin =
          LinearMap.ker A.mulVecLin ⊓ LinearMap.ker (rowDotLin M X₀ r) :=
      ker_submatrix_cons M X₀ y r
    rw [hker_c] at h2
    have hstep := (finrank_ker_inf_ker_le (LinearMap.ker A.mulVecLin) (rowDotLin M X₀ r)).2.2
      ⟨v, hv_ker, hr_jump⟩
    dsimp only [subRank] at hr_stay
    omega
  have hsum : S_stay.card + S_jump.card ≤ m := by
    have h := Finset.card_union_of_disjoint hdisj
    have hle : (S_stay ∪ S_jump).card ≤ (Finset.univ : Finset (Fin m)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hSjump : S_jump.card = hammingWeight (M.mulVec x) := rfl
  change S_stay.card ≤ m - ((matroidGirth M).toNat - X₀.card)
  omega

/-! ## Finite Binomial CDF, Moments, and Chebyshev Bound -/

private noncomputable def binomTerm (p : ℝ) (t r : ℕ) : ℝ :=
  (Nat.choose t r : ℝ) * p ^ r * (1 - p) ^ (t - r)

private noncomputable def binomCDF (p : ℝ) (t k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), binomTerm p t r

private lemma binomTerm_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t r : ℕ) :
    0 ≤ binomTerm p t r := by
  unfold binomTerm
  positivity

private lemma binomCDF_zero_left (p : ℝ) (k : ℕ) : binomCDF p 0 k = 1 := by
  unfold binomCDF binomTerm
  rw [Finset.sum_range_succ']
  have hrest : ∑ i ∈ Finset.range k,
      (Nat.choose 0 (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (0 - (i + 1)) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp
  rw [hrest]
  simp

private lemma binomCDF_succ_zero (p : ℝ) (t : ℕ) :
    binomCDF p (t + 1) 0 = (1 - p) * binomCDF p t 0 := by
  unfold binomCDF binomTerm
  simp [pow_succ']

private lemma binomCDF_succ_succ (p : ℝ) (t k : ℕ) :
    binomCDF p (t + 1) (k + 1) = p * binomCDF p t k + (1 - p) * binomCDF p t (k + 1) := by
  unfold binomCDF binomTerm
  rw [Finset.sum_range_succ',
    Finset.sum_range_succ' (fun r => (Nat.choose t r : ℝ) * p ^ r * (1 - p) ^ (t - r)) (k + 1)]
  have h1 : ∑ i ∈ Finset.range (k + 1),
      (Nat.choose (t + 1) (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (t + 1 - (i + 1)) =
      (∑ i ∈ Finset.range (k + 1), (Nat.choose t i : ℝ) * p ^ (i + 1) * (1 - p) ^ (t - i)) +
      (∑ i ∈ Finset.range (k + 1),
        (Nat.choose t (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (t - i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : (Nat.choose (t + 1) (i + 1) : ℝ) =
        (Nat.choose t i : ℝ) + (Nat.choose t (i + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ t i
    have hsub : t + 1 - (i + 1) = t - i := by omega
    rw [hc, hsub]
    ring
  have hA : ∑ i ∈ Finset.range (k + 1), (Nat.choose t i : ℝ) * p ^ (i + 1) * (1 - p) ^ (t - i) =
      p * ∑ i ∈ Finset.range (k + 1), (Nat.choose t i : ℝ) * p ^ i * (1 - p) ^ (t - i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [pow_succ']
      ring
  have hB :
      ∑ i ∈ Finset.range (k + 1), (Nat.choose t (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (t - i) =
      (1 - p) * ∑ i ∈ Finset.range (k + 1),
        (Nat.choose t (i + 1) : ℝ) * p ^ (i + 1) * (1 - p) ^ (t - (i + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i + 1 ≤ t
    · have hsub : t - i = (t - (i + 1)) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    · simp [Nat.choose_eq_zero_of_lt (by omega : t < i + 1)]
  rw [h1, hA, hB]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, mul_one]
  rw [pow_succ']
  ring

private lemma sum_binomTerm (p : ℝ) (t : ℕ) :
    ∑ r ∈ Finset.range (t + 1), binomTerm p t r = 1 := by
  have h := add_pow p (1 - p) t
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  exact Finset.sum_congr rfl fun r _ => by
    unfold binomTerm
    ring

private lemma sum_r_mul_binomTerm (p : ℝ) (t : ℕ) :
    ∑ r ∈ Finset.range (t + 1), (r : ℝ) * binomTerm p t r = (t : ℝ) * p := by
  cases t with
  | zero => simp [binomTerm]
  | succ t =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have h : ∑ i ∈ Finset.range (t + 1), ((i + 1 : ℕ) : ℝ) * binomTerm p (t + 1) (i + 1) =
        ((t + 1 : ℕ) : ℝ) * p * ∑ i ∈ Finset.range (t + 1), binomTerm p t i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold binomTerm
      have hc : ((t + 1 : ℕ) : ℝ) * (Nat.choose t i : ℝ) =
          ((i + 1 : ℕ) : ℝ) * (Nat.choose (t + 1) (i + 1) : ℝ) := by
        exact_mod_cast (by simpa [mul_comm] using Nat.add_one_mul_choose_eq t i :
          (t + 1) * Nat.choose t i = (i + 1) * Nat.choose (t + 1) (i + 1))
      have hsub : t + 1 - (i + 1) = t - i := by omega
      rw [hsub, pow_succ']
      linear_combination -(p * p ^ i * (1 - p) ^ (t - i)) * hc
    rw [h, sum_binomTerm, mul_one]

private lemma sum_r_mul_r_sub_one_binomTerm (p : ℝ) (t : ℕ) :
    ∑ r ∈ Finset.range (t + 1), (r : ℝ) * ((r : ℝ) - 1) * binomTerm p t r =
      (t : ℝ) * ((t : ℝ) - 1) * p ^ 2 := by
  match t with
  | 0 => simp [binomTerm]
  | 1 =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [binomTerm]
  | t + 2 =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * binomTerm p (t + 2) 0 = 0 := by norm_num
    have h1 :
        ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) * binomTerm p (t + 2) (0 + 1) = 0 := by
      norm_num
    rw [h0, h1, add_zero, add_zero]
    have h : ∑ i ∈ Finset.range (t + 1),
        ((i + 2 : ℕ) : ℝ) * (((i + 2 : ℕ) : ℝ) - 1) * binomTerm p (t + 2) (i + 2) =
        ((t + 2 : ℕ) : ℝ) * (((t + 2 : ℕ) : ℝ) - 1) * p ^ 2 *
          ∑ i ∈ Finset.range (t + 1), binomTerm p t i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold binomTerm
      have hc1 : (t + 2) * Nat.choose (t + 1) (i + 1) = (i + 2) * Nat.choose (t + 2) (i + 2) := by
        simpa [Nat.add_assoc, mul_comm] using Nat.add_one_mul_choose_eq (t + 1) (i + 1)
      have hc2 : (t + 1) * Nat.choose t i = (i + 1) * Nat.choose (t + 1) (i + 1) := by
        simpa [mul_comm] using Nat.add_one_mul_choose_eq t i
      have hc : ((t + 2 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) * (Nat.choose t i : ℝ) =
          ((i + 2 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) * (Nat.choose (t + 2) (i + 2) : ℝ) := by
        have hnat : (t + 2) * (t + 1) * Nat.choose t i =
            (i + 2) * (i + 1) * Nat.choose (t + 2) (i + 2) := by
          calc (t + 2) * (t + 1) * Nat.choose t i
              = (t + 2) * ((t + 1) * Nat.choose t i) := by ring
            _ = (i + 1) * ((t + 2) * Nat.choose (t + 1) (i + 1)) := by
                  rw [hc2]
                  ring
            _ = (i + 2) * (i + 1) * Nat.choose (t + 2) (i + 2) := by
                  rw [hc1]
                  ring
        exact_mod_cast hnat
      have hsub : t + 2 - (i + 2) = t - i := by omega
      have hi1 : ((i + 2 : ℕ) : ℝ) - 1 = ((i + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      have ht1 : ((t + 2 : ℕ) : ℝ) - 1 = ((t + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hsub, hi1, ht1, pow_add]
      linear_combination -(p ^ i * p ^ 2 * (1 - p) ^ (t - i)) * hc
    rw [h, sum_binomTerm, mul_one]

private lemma sum_sq_sub_mean_binomTerm (p : ℝ) (t : ℕ) :
    ∑ r ∈ Finset.range (t + 1), ((r : ℝ) - (t : ℝ) * p) ^ 2 * binomTerm p t r =
      (t : ℝ) * p * (1 - p) := by
  have hsplit : ∑ r ∈ Finset.range (t + 1), ((r : ℝ) - (t : ℝ) * p) ^ 2 * binomTerm p t r =
      (∑ r ∈ Finset.range (t + 1), (r : ℝ) * ((r : ℝ) - 1) * binomTerm p t r) +
      (1 - 2 * (t : ℝ) * p) * (∑ r ∈ Finset.range (t + 1), (r : ℝ) * binomTerm p t r) +
      ((t : ℝ) * p) ^ 2 * (∑ r ∈ Finset.range (t + 1), binomTerm p t r) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hsplit, sum_r_mul_r_sub_one_binomTerm, sum_r_mul_binomTerm, sum_binomTerm]
  ring

private lemma binomCDF_chebyshev_bound {p : ℝ} {T s : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 1 ≤ s) (hμ : 2 * (s : ℝ) ≤ (T : ℝ) * p) :
    binomCDF p T (s - 1) ≤ 2 / (s : ℝ) := by
  set μ : ℝ := (T : ℝ) * p
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hμs_pos : 0 < μ - (s : ℝ) := by linarith
  have hcdf_eq : binomCDF p T (s - 1) =
      ∑ r ∈ (Finset.range (T + 1)).filter (· < s), binomTerm p T r := by
    unfold binomCDF
    have hsub : s - 1 + 1 = s := by omega
    rw [hsub]
    symm
    apply Finset.sum_subset_zero_on_sdiff
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
      exact hr.2
    · intro r hr
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter, not_and] at hr
      have hgt : T < r := by
        by_contra hle
        exact hr.2 (by omega) hr.1
      simp [binomTerm, Nat.choose_eq_zero_of_lt hgt]
    · intro _ _
      rfl
  have hcheb : (μ - (s : ℝ)) ^ 2 * binomCDF p T (s - 1) ≤ μ := by
    rw [hcdf_eq, Finset.mul_sum]
    calc
      ∑ r ∈ (Finset.range (T + 1)).filter (· < s), (μ - (s : ℝ)) ^ 2 * binomTerm p T r
          ≤ ∑ r ∈ (Finset.range (T + 1)).filter (· < s), ((r : ℝ) - μ) ^ 2 * binomTerm p T r := by
            refine Finset.sum_le_sum fun r hr => ?_
            simp only [Finset.mem_filter] at hr
            have hrlt : (r : ℝ) < (s : ℝ) := by exact_mod_cast hr.2
            exact mul_le_mul_of_nonneg_right (by nlinarith) (binomTerm_nonneg hp0 hp1 T r)
      _ ≤ ∑ r ∈ Finset.range (T + 1), ((r : ℝ) - μ) ^ 2 * binomTerm p T r :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun r _ _ => mul_nonneg (sq_nonneg _) (binomTerm_nonneg hp0 hp1 T r)
      _ = μ * (1 - p) := sum_sq_sub_mean_binomTerm p T
      _ ≤ μ := by nlinarith
  have h1 : binomCDF p T (s - 1) ≤ μ / (μ - (s : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hμs_pos)]
    linarith
  have h2 : μ / (μ - (s : ℝ)) ^ 2 ≤ 2 / (s : ℝ) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hμs_pos) hs_pos]
    nlinarith
  exact le_trans h1 h2

/-! ## Induction Step for Random Row-Sample Rank CDF -/

open scoped Classical in
private noncomputable def rankLeProb {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) (X₀ : Finset (Fin n)) (t k : ℕ) : ℝ :=
  ((Finset.univ.filter fun y : Fin t → Fin m => subRank M X₀ y ≤ k).card : ℝ) / ((m : ℝ) ^ t)

private lemma rankLeProb_le_binomCDF {m n : ℕ} {F : Type*} [Field F]
    (hm : 1 ≤ m) (hn : 1 ≤ n) (M : Matrix (Fin m) (Fin n) F) (X₀ : Finset (Fin n)) :
    let p₀ : ℝ := (((matroidGirth M).toNat - X₀.card : ℕ) : ℝ) / (m : ℝ)
    ∀ t k : ℕ, k < X₀.card → rankLeProb M X₀ t k ≤ binomCDF p₀ t k := by
  classical
  intro p₀ t
  set d := (matroidGirth M).toNat
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hp0_nonneg : 0 ≤ p₀ := by positivity
  induction t with
  | zero =>
    intro k _
    rw [binomCDF_zero_left]
    unfold rankLeProb
    have hcard : (Finset.univ.filter fun y : Fin 0 → Fin m => subRank M X₀ y ≤ k).card ≤ 1 := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin 0 → Fin m)) _
    simpa using (Nat.cast_le (α := ℝ).mpr hcard)
  | succ t ih =>
    intro k hk
    have hd_le : d ≤ m + 1 := ENat.toNat_le_of_le_natCast (matroidGirth_le_add_one hn M)
    have h1mp0 : 1 - p₀ = ((m - (d - X₀.card) : ℕ) : ℝ) / (m : ℝ) := by
      change 1 - ((d - X₀.card : ℕ) : ℝ) / (m : ℝ) = _
      rw [Nat.cast_sub (by omega : d - X₀.card ≤ m)]
      field_simp [hm_pos.ne']
    have h1mp0_nonneg : 0 ≤ 1 - p₀ := h1mp0 ▸ by positivity
    let good := Finset.univ.filter fun y : Fin (t + 1) → Fin m => subRank M X₀ y ≤ k
    let S_lt := Finset.univ.filter fun y : Fin t → Fin m => subRank M X₀ y < k
    let S_le := Finset.univ.filter fun y : Fin t → Fin m => subRank M X₀ y ≤ k
    have hsub : S_lt ⊆ S_le := fun _ hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hy).2⟩
    have hcard_succ : good.card =
        ∑ y : Fin t → Fin m,
          (Finset.univ.filter fun r : Fin m => subRank M X₀ (Fin.cons r y) ≤ k).card := by
      simp only [good, Finset.card_filter]
      rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (t + 1) => Fin m),
        Fintype.sum_prod_type_right]
      rfl
    have hnat : good.card ≤ m * S_lt.card + (m - (d - X₀.card)) * (S_le \ S_lt).card := by
      rw [hcard_succ]
      have hzero : ∀ y ∉ S_le,
          (Finset.univ.filter fun r : Fin m => subRank M X₀ (Fin.cons r y) ≤ k).card = 0 := by
        intro y hy
        simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hy
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _
        have := (rank_submatrix_cons_bounds M X₀ y r).1
        omega
      conv_lhs =>
        rw [← Finset.sum_subset (Finset.subset_univ S_le) fun y _ hy => hzero y hy,
          ← Finset.union_sdiff_of_subset hsub, Finset.sum_union Finset.disjoint_sdiff]
      refine Nat.add_le_add ?_ ?_
      · calc ∑ y ∈ S_lt,
            (Finset.univ.filter fun r : Fin m => subRank M X₀ (Fin.cons r y) ≤ k).card
            ≤ ∑ _y ∈ S_lt, m := Finset.sum_le_sum fun _ _ => by
              simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _
          _ = m * S_lt.card := by simp [mul_comm]
      · calc ∑ y ∈ S_le \ S_lt,
            (Finset.univ.filter fun r : Fin m => subRank M X₀ (Fin.cons r y) ≤ k).card
            ≤ ∑ _y ∈ S_le \ S_lt, (m - (d - X₀.card)) :=
              Finset.sum_le_sum fun y hy => by
                simp only [Finset.mem_sdiff, S_le, S_lt, Finset.mem_filter, Finset.mem_univ,
                  true_and, not_lt] at hy
                have hrank : subRank M X₀ y = k := by omega
                simpa [hrank] using rank_submatrix_cons_jump_count M X₀ y (by omega)
          _ = (m - (d - X₀.card)) * (S_le \ S_lt).card := by simp [mul_comm]
    have hstep : rankLeProb M X₀ (t + 1) k ≤
        p₀ * ((S_lt.card : ℝ) / (m : ℝ) ^ t) + (1 - p₀) * rankLeProb M X₀ t k := by
      have hsdiff : ((S_le \ S_lt).card : ℝ) = (S_le.card : ℝ) - (S_lt.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
      have hbound : (good.card : ℝ) ≤ (m : ℝ) * (S_lt.card : ℝ) +
          ((m - (d - X₀.card) : ℕ) : ℝ) * ((S_le.card : ℝ) - (S_lt.card : ℝ)) := by
        rw [← hsdiff]
        exact_mod_cast hnat
      unfold rankLeProb
      change (good.card : ℝ) / (m : ℝ) ^ (t + 1) ≤
        p₀ * ((S_lt.card : ℝ) / (m : ℝ) ^ t) + (1 - p₀) * ((S_le.card : ℝ) / (m : ℝ) ^ t)
      rw [pow_succ', h1mp0]
      have hdiv :=
        div_le_div_of_nonneg_right hbound (by positivity : (0 : ℝ) ≤ (m : ℝ) * (m : ℝ) ^ t)
      refine le_trans hdiv (le_of_eq ?_)
      change _ = (((d - X₀.card : ℕ) : ℝ) / (m : ℝ)) * _ + _
      rw [Nat.cast_sub (by omega : d - X₀.card ≤ m)]
      field_simp [hm_pos.ne']
      ring
    cases k with
    | zero =>
      have hlt0 : S_lt = ∅ := by simp [S_lt]
      rw [hlt0, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero, zero_add] at hstep
      rw [binomCDF_succ_zero]
      exact le_trans hstep (mul_le_mul_of_nonneg_left (ih 0 hk) h1mp0_nonneg)
    | succ k =>
      have hlt_eq : S_lt = Finset.univ.filter fun y : Fin t → Fin m => subRank M X₀ y ≤ k := by
        ext y
        simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
      rw [hlt_eq] at hstep
      change rankLeProb M X₀ (t + 1) (k + 1) ≤
        p₀ * rankLeProb M X₀ t k + (1 - p₀) * rankLeProb M X₀ t (k + 1) at hstep
      rw [binomCDF_succ_succ]
      have ih1 := ih k (by omega)
      have ih2 := ih (k + 1) hk
      nlinarith

/-! ## Random Row-Sample Rank Theorem -/

/-- **Theorem 4.1 (Field-Independent Random Row-Sample Rank Lemma):** Over every field `F`, for
`M ∈ F^{m × n}` and any column subset `X₀` of size `1 ≤ s < g(M_M)` (which forces `1 ≤ m`,
`1 ≤ n`, and finite primal girth `d = g(M_M)`), drawing `T = ⌈2 m s / (d - s)⌉` i.i.d. uniform
rows `y : Fin T → Fin m` yields `Pr[rank(M[y, X₀]) < s] ≤ 2 / s` and `E[rank(M[y, X₀])] ≥ s - 2`. -/
theorem random_row_sample_rank_lemma {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F)
    (X₀ : Finset (Fin n)) (hs1 : 1 ≤ X₀.card) (hsd : (X₀.card : ℕ∞) < matroidGirth M) :
    let d := (matroidGirth M).toNat
    let s := X₀.card
    let T := Nat.ceil (2 * (m : ℝ) * (s : ℝ) / ((d : ℝ) - (s : ℝ)))
    (((Finset.univ.filter fun y : Fin T → Fin m =>
        (M.submatrix y (fun j : {j // j ∈ X₀} => j.val)).rank < s).card : ℝ) /
      ((m : ℝ) ^ T) ≤ 2 / (s : ℝ)) ∧
    ((s : ℝ) - 2 ≤
      (∑ y : Fin T → Fin m,
        ((M.submatrix y (fun j : {j // j ∈ X₀} => j.val)).rank : ℝ)) /
      ((m : ℝ) ^ T)) := by
  classical
  dsimp only
  set d := (matroidGirth M).toNat
  set s := X₀.card
  set T := Nat.ceil (2 * (m : ℝ) * (s : ℝ) / ((d : ℝ) - (s : ℝ)))
  set p₀ : ℝ := ((d - s : ℕ) : ℝ) / (m : ℝ)
  have hn : 1 ≤ n := hs1.trans (by simpa only [Fintype.card_fin] using X₀.card_le_univ)
  have hfin : matroidGirth M ≠ ⊤ := mt (matroidGirth_eq_top_iff M).mp (by omega)
  have hsd_nat : s < d := by
    rw [← Nat.cast_lt (α := ℕ∞), ENat.natCast_toNat hfin]
    exact hsd
  have hd_le : d ≤ m + 1 := ENat.toNat_le_of_le_natCast (matroidGirth_le_add_one hn M)
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  have hds_pos : (0 : ℝ) < (d : ℝ) - (s : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hsd_nat)
  have hp0_nonneg : 0 ≤ p₀ := by positivity
  have hp0_le_one : p₀ ≤ 1 := by
    dsimp [p₀]
    rw [div_le_one hm_pos]
    exact_mod_cast (by omega : d - s ≤ m)
  have hμ : 2 * (s : ℝ) ≤ (T : ℝ) * p₀ := by
    have hT : 2 * (m : ℝ) * (s : ℝ) / ((d : ℝ) - (s : ℝ)) ≤ (T : ℝ) := Nat.le_ceil _
    have hp0_eq : p₀ = ((d : ℝ) - (s : ℝ)) / (m : ℝ) := by
      dsimp [p₀]
      rw [Nat.cast_sub (le_of_lt hsd_nat)]
    rw [hp0_eq]
    have hmul := mul_le_mul_of_nonneg_right hT (div_nonneg hds_pos.le hm_pos.le)
    refine le_trans (le_of_eq ?_) hmul
    field_simp [hm_pos.ne', hds_pos.ne']
  have hfilt_eq :
      (Finset.univ.filter fun y : Fin T → Fin m => subRank M X₀ y < s) =
      (Finset.univ.filter fun y : Fin T → Fin m => subRank M X₀ y ≤ s - 1) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hprob :
      ((Finset.univ.filter fun y : Fin T → Fin m => subRank M X₀ y < s).card : ℝ) /
        ((m : ℝ) ^ T) ≤ 2 / (s : ℝ) := by
    rw [hfilt_eq]
    exact le_trans (rankLeProb_le_binomCDF hm hn M X₀ T (s - 1) (by omega))
      (binomCDF_chebyshev_bound hp0_nonneg hp0_le_one hs1 hμ)
  refine ⟨hprob, ?_⟩
  let S_bad := Finset.univ.filter fun y : Fin T → Fin m => subRank M X₀ y < s
  let S_good := Finset.univ.filter fun y : Fin T → Fin m => s ≤ subRank M X₀ y
  have hsum_ge :
      (s : ℝ) * (S_good.card : ℝ) ≤ ∑ y : Fin T → Fin m, (subRank M X₀ y : ℝ) := by
    calc
      (s : ℝ) * (S_good.card : ℝ) = ∑ _y ∈ S_good, (s : ℝ) := by simp [mul_comm]
      _ ≤ ∑ y ∈ S_good, (subRank M X₀ y : ℝ) := by
            refine Finset.sum_le_sum fun y hy => ?_
            simp only [S_good, Finset.mem_filter, Finset.mem_univ, true_and] at hy
            exact_mod_cast hy
      _ ≤ ∑ y : Fin T → Fin m, (subRank M X₀ y : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
  have hcard_compl : S_bad.card + S_good.card = m ^ T := by
    simpa [S_bad, S_good, not_lt] using
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin T → Fin m))) (p := fun y => subRank M X₀ y < s)
  have hcardR : (S_good.card : ℝ) = (m : ℝ) ^ T - (S_bad.card : ℝ) :=
    eq_sub_of_add_eq' (by exact_mod_cast hcard_compl)
  have hmT_pos : (0 : ℝ) < (m : ℝ) ^ T := pow_pos hm_pos T
  have h1 : (s : ℝ) * (1 - (S_bad.card : ℝ) / (m : ℝ) ^ T) ≤
      (∑ y : Fin T → Fin m, (subRank M X₀ y : ℝ)) / (m : ℝ) ^ T := by
    have hdiv := div_le_div_of_nonneg_right hsum_ge hmT_pos.le
    refine le_trans (le_of_eq ?_) hdiv
    rw [hcardR]
    field_simp [hmT_pos.ne']
  have h2 : (s : ℝ) - 2 ≤ (s : ℝ) * (1 - (S_bad.card : ℝ) / (m : ℝ) ^ T) := by
    have hmul := mul_le_mul_of_nonneg_left hprob hs_pos.le
    have hcancel : (s : ℝ) * (2 / (s : ℝ)) = 2 := by field_simp [hs_pos.ne']
    linarith
  exact le_trans h2 h1

end Cslib.Circuits.Linear.MatroidGirthLB

end
