/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.GaussianBinomial
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intersection array and eigenvalues of the dual polar graphs

The dual polar graph of a classical polar space of rank `m` over `𝔽_q` has the maximal totally
isotropic subspaces as vertices, two being adjacent when they meet in dimension `m - 1`. It is
distance-regular of diameter `m` with intersection numbers
`b_j = q ^ (j + e) [m - j]_q` and `c_j = [j]_q`, where `[n]_q = 1 + q + ⋯ + q ^ (n - 1)` and `e`
depends on the type: `e = 0` for `D_m(q)`, `e = 1` for `B_m(q)` and `C_m(q)`, `e = 2` for
`²D_{m+1}(q)`, and `e = 1/2`, `e = 3/2` for the Hermitian graphs `²A_{2m-1}(√q)`, `²A_{2m}(√q)`
[BrouwerCohenNeumaier1989]. Its eigenvalues are `θ_j = q ^ e [m - j]_q - [j]_q`
for `0 ≤ j ≤ m` [Stanton1980], [BrouwerCohenNeumaier1989].

This file works with the parameter array alone, for `q` and `s = q ^ e` in a commutative ring: `s`
replaces `q ^ e` so that the half-integral `e` of the Hermitian graphs need no roots. It proves
that the tridiagonal intersection matrix of the array has the eigenvalues `θ_0 > θ_1 > ⋯ > θ_m`,
with explicit eigenvectors. That the adjacency matrix of a dual polar graph has these eigenvalues
also needs the graph to be distance-regular with this array, which is not proved here; the
symplectic graph `C_2(2)` is treated in
`CslibFrontier.Foundations.Combinatorics.DualPolar.SymplecticTwoTwo`.

## Main definitions

* `Cslib.DualPolar.b`, `Cslib.DualPolar.c`, `Cslib.DualPolar.a`: the intersection numbers.
* `Cslib.DualPolar.shellSize`, `Cslib.DualPolar.vertexCount`: the distance shell sizes
  `k_j = q ^ C(j, 2) s ^ j [m choose j]_q` and the number of vertices `∏_{i < m} (1 + s q ^ i)`.
  They satisfy `k_j b_j = k_{j+1} c_{j+1}` (`Cslib.DualPolar.shellSize_mul_b`) and
  `∑_{j ≤ m} k_j = ∏_{i < m} (1 + s q ^ i)` (`Cslib.DualPolar.sum_shellSize`, the `q`-binomial
  theorem).
* `Cslib.DualPolar.eigenvalue`: `θ_j = s [m - j]_q - [j]_q`.
* `Cslib.DualPolar.eigenvector`: the eigenvector of `θ_j`, as a sequence indexed by distance.
* `Cslib.DualPolar.intersectionMatrix`: the tridiagonal matrix with rows `(c_i, a_i, b_i)`.
* `Cslib.DualPolar.spectralGap`: the normalized spectral gap `1 - θ_1 / θ_0`.

## Main results

* `Cslib.DualPolar.eigenvector_recurrence`: the three-term recurrence
  `c_i u(i - 1) + a_i u(i) + b_i u(i + 1) = θ_j u(i)` for `u = eigenvector m q s j`.
* `Cslib.DualPolar.hasEigenvector_intersectionMatrix`: `θ_j` is an eigenvalue of the
  intersection matrix.
* `Cslib.DualPolar.eigenvalue_strictAntiOn`: `θ_0 > θ_1 > ⋯ > θ_m`.
* `Cslib.DualPolar.spectrum_intersectionMatrix`: the spectrum of the intersection matrix is
  exactly `{θ_0, …, θ_m}`.
* `Cslib.DualPolar.spectralGap_eq`, `Cslib.DualPolar.one_sub_inv_lt_spectralGap`:
  `1 - θ_1 / θ_0 = 1 - 1 / q + (s + q) / (s q [m]_q) > 1 - 1 / q`.
* `Cslib.DualPolar.eigenvalue_self_eq_neg_eigenvalue_zero_iff`: `θ_m = -θ_0` exactly when `s = 1`,
  the bipartite case `D_m(q)`.

## Implementation notes

In the basis `g_l(i) = [m - i choose l]_q` the intersection matrix is upper bidiagonal,
`L g_l = θ_l g_l + [m - l + 1]_q g_{l-1}`, by the two `q`-Pascal rules and the absorption
identities. The eigenvector of `θ_j` is the combination of `g_0, …, g_j` whose coefficients solve
the resulting two-term recurrence; no division is needed.

## References

* [A. E. Brouwer, A. M. Cohen, A. Neumaier, *Distance-Regular Graphs*][BrouwerCohenNeumaier1989]
* [D. Stanton, *Some `q`-Krawtchouk polynomials on Chevalley groups*][Stanton1980]
-/

public section

namespace Cslib.DualPolar

open Finset

section CommSemiring

variable {R : Type*} [CommSemiring R] (m : ℕ) (q s : R)

/-- The intersection number `b_j = s q ^ j [m - j]_q` of the dual polar array: the number of
neighbours of a vertex at distance `j` from a base vertex that are at distance `j + 1`. -/
@[expose] def b (j : ℕ) : R := s * q ^ j * ∑ i ∈ range (m - j), q ^ i

/-- The intersection number `c_j = [j]_q` of the dual polar array: the number of neighbours of a
vertex at distance `j` from a base vertex that are at distance `j - 1`. -/
@[expose] def c (q : R) (j : ℕ) : R := ∑ i ∈ range j, q ^ i

/-- The size `k_j = q ^ C(j, 2) s ^ j [m choose j]_q` of the `j`-th distance shell. -/
@[expose] def shellSize (j : ℕ) : R := q ^ j.choose 2 * s ^ j * gaussBinom q m j

/-- The number of vertices `∏_{i < m} (1 + s q ^ i)`. -/
@[expose] def vertexCount : R := ∏ i ∈ range m, (1 + s * q ^ i)

/-- The distance shells partition the vertices: `∑_{j ≤ m} k_j = ∏_{i < m} (1 + s q ^ i)`. -/
theorem sum_shellSize : ∑ j ∈ range (m + 1), shellSize m q s j = vertexCount m q s :=
  (prod_one_add_mul_pow_eq_sum_gaussBinom q s m).symm

/-- Counting the edges between consecutive distance shells: `k_j b_j = k_{j+1} c_{j+1}`. -/
theorem shellSize_mul_b (j : ℕ) :
    shellSize m q s j * b m q s j = shellSize m q s (j + 1) * c q (j + 1) := by
  have hpow : q ^ (j + 1).choose 2 = q ^ j.choose 2 * q ^ j := by
    rw [← pow_add, Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
  rw [shellSize, shellSize, b, c, hpow]
  calc q ^ j.choose 2 * s ^ j * gaussBinom q m j * (s * q ^ j * ∑ i ∈ range (m - j), q ^ i)
    _ = q ^ j.choose 2 * q ^ j * s ^ (j + 1) *
          ((∑ i ∈ range (m - j), q ^ i) * gaussBinom q m j) := by ring
    _ = _ := by rw [geom_sum_mul_gaussBinom]; ring

/-- The first shell has the valency `b_0 = s [m]_q` as its size. -/
theorem shellSize_one : shellSize m q s 1 = b m q s 0 := by
  simp [shellSize, b, gaussBinom_one_right]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] (m : ℕ) (q s : R)

/-- The intersection number `a_j = b_0 - b_j - c_j` of the dual polar array: the number of
neighbours of a vertex at distance `j` from a base vertex that are also at distance `j`. -/
@[expose] def a (j : ℕ) : R := b m q s 0 - b m q s j - c q j

/-- `a_j = (s - 1) [j]_q`. -/
theorem a_eq {j : ℕ} (hj : j ≤ m) : a m q s j = (s - 1) * c q j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  simp only [a, b, c, Nat.sub_zero, pow_zero, mul_one, Nat.add_sub_cancel_left, geom_sum_add]
  ring

/-- The eigenvalue `θ_j = s [m - j]_q - [j]_q` of the dual polar array
[BrouwerCohenNeumaier1989]. -/
@[expose] def eigenvalue (j : ℕ) : R := s * ∑ i ∈ range (m - j), q ^ i - ∑ i ∈ range j, q ^ i

/-- The largest eigenvalue is the valency `b_0 = s [m]_q`. -/
theorem eigenvalue_zero : eigenvalue m q s 0 = b m q s 0 := by
  simp [eigenvalue, b]

/-- `s θ_m = -θ_0`: relative to the valency, the smallest eigenvalue is `-1 / s`. -/
theorem mul_eigenvalue_self : s * eigenvalue m q s m = -eigenvalue m q s 0 := by
  simp [eigenvalue]

/-- `θ_l - θ_j = [j - l]_q (s q ^ (m - j) + q ^ l)` for `l ≤ j ≤ m`. -/
theorem eigenvalue_sub_eigenvalue {l j : ℕ} (hlj : l ≤ j) (hjm : j ≤ m) :
    eigenvalue m q s l - eigenvalue m q s j =
      (∑ i ∈ range (j - l), q ^ i) * (s * q ^ (m - j) + q ^ l) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlj
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjm
  have h1 : l + d + n - l = n + d := by lia
  simp only [eigenvalue, h1, Nat.add_sub_cancel_left, geom_sum_add]
  ring

/-- The eigenvector of `θ_j` as a sequence in the distance `i`:
`u_j(i) = ∑_{l ≤ j} (-1) ^ l [m - l choose j - l]_q ∏_{t < l} (s q ^ (m - j) + q ^ t)
[m - i choose l]_q`. -/
@[expose] def eigenvector (j i : ℕ) : R :=
  ∑ l ∈ range (j + 1), (-1) ^ l * gaussBinom q (m - l) (j - l) *
    (∏ t ∈ range l, (s * q ^ (m - j) + q ^ t)) * gaussBinom q (m - i) l

/-- At distance `m` the eigenvector of `θ_j` takes the value `[m choose j]_q`. -/
theorem eigenvector_self (j : ℕ) : eigenvector m q s j m = gaussBinom q m j := by
  simp [eigenvector, sum_range_succ']

private lemma c_mul_gaussBinom_sub {i : ℕ} (hi : i ≤ m) (l : ℕ) :
    c q i * (gaussBinom q (m - (i - 1)) (l + 1) - gaussBinom q (m - i) (l + 1)) =
      (∑ t ∈ range (m - l), q ^ t) * gaussBinom q (m - i) l -
        (∑ t ∈ range (l + 1), q ^ t) * gaussBinom q (m - i) (l + 1) := by
  cases i with
  | zero => simp [c, geom_sum_mul_gaussBinom]
  | succ i =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have h1 : n + (i + 1) - (i + 1 - 1) = n + 1 := by lia
    rw [h1, Nat.add_sub_cancel, gaussBinom_succ_succ', c]
    rcases Nat.lt_or_ge n l with h | h
    · rw [gaussBinom_eq_zero_of_lt q h, gaussBinom_eq_zero_of_lt q (Nat.lt_succ_of_lt h)]
      ring
    · have hadd : ∑ t ∈ range (n + (i + 1) - l), q ^ t =
          ∑ t ∈ range (n - l), q ^ t + q ^ (n - l) * ∑ t ∈ range (i + 1), q ^ t := by
        rw [← geom_sum_add]
        congr 2
        lia
      linear_combination -(gaussBinom q n l) * hadd - geom_sum_mul_gaussBinom q n l

private lemma b_mul_gaussBinom_sub {i : ℕ} (hi : i ≤ m) (l : ℕ) :
    b m q s i * (gaussBinom q (m - (i + 1)) (l + 1) - gaussBinom q (m - i) (l + 1)) =
      -(s * q ^ (m - (l + 1)) * (∑ t ∈ range (l + 1), q ^ t) * gaussBinom q (m - i) (l + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  cases n with
  | zero => simp [b]
  | succ n =>
    have h1 : n + 1 + i - (i + 1) = n := by lia
    rw [h1, Nat.add_sub_cancel, b, Nat.add_sub_cancel]
    rcases Nat.lt_or_ge n l with h | h
    · rw [gaussBinom_eq_zero_of_lt q (Nat.succ_lt_succ h),
        gaussBinom_eq_zero_of_lt q (Nat.lt_succ_of_lt h)]
      ring
    · have hpow : q ^ (n + 1 + i - (l + 1)) = q ^ i * q ^ (n - l) := by
        rw [← pow_add]
        congr 1
        lia
      linear_combination (-(s * q ^ i * ∑ t ∈ range (n + 1), q ^ t)) * gaussBinom_succ_succ' q n l -
        s * q ^ i * q ^ (n - l) * geom_sum_succ_mul_gaussBinom q n l +
        s * (∑ t ∈ range (l + 1), q ^ t) * gaussBinom q (n + 1) (l + 1) * hpow

/-- The intersection matrix is upper bidiagonal in the basis `g_l(i) = [m - i choose l]_q`. -/
private lemma recurrence_gaussBinom {i l : ℕ} (hi : i ≤ m) (hl : l < m) :
    c q i * gaussBinom q (m - (i - 1)) (l + 1) + a m q s i * gaussBinom q (m - i) (l + 1) +
        b m q s i * gaussBinom q (m - (i + 1)) (l + 1) =
      eigenvalue m q s (l + 1) * gaussBinom q (m - i) (l + 1) +
        (∑ t ∈ range (m - l), q ^ t) * gaussBinom q (m - i) l := by
  have hsum : ∑ t ∈ range m, q ^ t =
      ∑ t ∈ range (m - (l + 1)), q ^ t + q ^ (m - (l + 1)) * ∑ t ∈ range (l + 1), q ^ t := by
    rw [← geom_sum_add]
    congr 2
    lia
  have hb0 : b m q s 0 = s * ∑ t ∈ range m, q ^ t := by simp [b]
  rw [a, eigenvalue]
  linear_combination c_mul_gaussBinom_sub m q hi l + b_mul_gaussBinom_sub m q s hi l +
    s * gaussBinom q (m - i) (l + 1) * hsum + gaussBinom q (m - i) (l + 1) * hb0

/-- A combination of the `g_l` whose coefficients satisfy the two-term recurrence
`A_{l+1} [m - l]_q = A_l (θ_j - θ_l)` is an eigenvector for `θ_j`. -/
private lemma recurrence_of_coeff {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) (A : ℕ → R)
    (hA : ∀ l < j, A (l + 1) * ∑ t ∈ range (m - l), q ^ t =
      A l * (eigenvalue m q s j - eigenvalue m q s l)) :
    c q i * ∑ l ∈ range (j + 1), A l * gaussBinom q (m - (i - 1)) l +
        a m q s i * ∑ l ∈ range (j + 1), A l * gaussBinom q (m - i) l +
        b m q s i * ∑ l ∈ range (j + 1), A l * gaussBinom q (m - (i + 1)) l =
      eigenvalue m q s j * ∑ l ∈ range (j + 1), A l * gaussBinom q (m - i) l := by
  have hstep : ∀ l ∈ range j,
      c q i * (A (l + 1) * gaussBinom q (m - (i - 1)) (l + 1)) +
          a m q s i * (A (l + 1) * gaussBinom q (m - i) (l + 1)) +
          b m q s i * (A (l + 1) * gaussBinom q (m - (i + 1)) (l + 1)) =
        eigenvalue m q s (l + 1) * (A (l + 1) * gaussBinom q (m - i) (l + 1)) +
          (eigenvalue m q s j - eigenvalue m q s l) * (A l * gaussBinom q (m - i) l) := by
    intro l hl
    have hl' := mem_range.mp hl
    linear_combination A (l + 1) * recurrence_gaussBinom m q s hi (hl'.trans_le hj) +
      gaussBinom q (m - i) l * hA l hl'
  have hzero : c q i * (A 0 * gaussBinom q (m - (i - 1)) 0) +
      a m q s i * (A 0 * gaussBinom q (m - i) 0) +
      b m q s i * (A 0 * gaussBinom q (m - (i + 1)) 0) =
        eigenvalue m q s 0 * (A 0 * gaussBinom q (m - i) 0) := by
    simp only [gaussBinom_zero_right, a, eigenvalue_zero]
    ring
  have hshift := (sum_range_succ' (fun l => eigenvalue m q s l * (A l * gaussBinom q (m - i) l))
    j).symm.trans (sum_range_succ _ j)
  simp only [mul_sum, ← sum_add_distrib]
  rw [sum_range_succ', sum_congr rfl hstep, hzero, sum_add_distrib, sum_range_succ _ j]
  simp only [sub_mul, sum_sub_distrib]
  linear_combination hshift

/-- The **three-term recurrence** of the dual polar array: for `i, j ≤ m` the sequence
`u = eigenvector m q s j` satisfies `c_i u(i - 1) + a_i u(i) + b_i u(i + 1) = θ_j u(i)`. The terms
`u(0 - 1)` and `u(m + 1)` carry the coefficients `c_0 = 0` and `b_m = 0`. -/
theorem eigenvector_recurrence {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    c q i * eigenvector m q s j (i - 1) + a m q s i * eigenvector m q s j i +
        b m q s i * eigenvector m q s j (i + 1) =
      eigenvalue m q s j * eigenvector m q s j i := by
  refine recurrence_of_coeff m q s hi hj _ fun l hl => ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 : l + d + 1 + n - (l + 1) = n + d := by lia
  have h2 : l + d + 1 - (l + 1) = d := by lia
  have h3 : l + d + 1 + n - l = n + d + 1 := by lia
  have h4 : l + d + 1 - l = d + 1 := by lia
  have hθ := eigenvalue_sub_eigenvalue (l + d + 1 + n) q s (show l ≤ l + d + 1 by lia)
    (Nat.le_add_right _ n)
  rw [h4] at hθ
  rw [prod_range_succ, h1, h2, h3, h4, pow_succ]
  linear_combination -((-1) ^ l * ∏ t ∈ range l, (s * q ^ (l + d + 1 + n - (l + d + 1)) + q ^ t)) *
    ((s * q ^ (l + d + 1 + n - (l + d + 1)) + q ^ l) * geom_sum_succ_mul_gaussBinom q (n + d) d -
      gaussBinom q (n + d + 1) (d + 1) * hθ)

private lemma sum_tridiagonal (C A B : R) (u : ℕ → R) {i : ℕ} (hi : i ≤ m) (hC : i = 0 → C = 0)
    (hB : i = m → B = 0) :
    ∑ x ∈ range (m + 1),
        (if x + 1 = i then C else if x = i then A else if x = i + 1 then B else 0) * u x =
      C * u (i - 1) + A * u i + B * u (i + 1) := by
  have hsplit : ∀ x ∈ range (m + 1),
      (if x + 1 = i then C else if x = i then A else if x = i + 1 then B else 0) * u x =
        (if x + 1 = i then C * u x else 0) + (if x = i then A * u x else 0) +
          (if x = i + 1 then B * u x else 0) := by
    intro x _
    split_ifs <;> first | lia | simp
  have h1 : ∑ x ∈ range (m + 1), (if x + 1 = i then C * u x else 0) = C * u (i - 1) := by
    cases i with
    | zero => simp [hC rfl]
    | succ i =>
      simp only [Nat.add_right_cancel_iff, Nat.add_sub_cancel]
      exact sum_ite_eq_of_mem' _ _ _ (mem_range.mpr (by lia))
  have h3 : ∑ x ∈ range (m + 1), (if x = i + 1 then B * u x else 0) = B * u (i + 1) := by
    by_cases h : i + 1 ∈ range (m + 1)
    · exact sum_ite_eq_of_mem' _ _ _ h
    · have := mem_range.not.mp h
      simp [hB (by lia)]
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib, h1, h3,
    sum_ite_eq_of_mem' _ _ _ (mem_range.mpr (by lia))]

/-- The tridiagonal intersection matrix of the dual polar array, with rows and columns indexed by
the distances `0, …, m`: row `i` has `c_i`, `a_i`, `b_i` in columns `i - 1`, `i`, `i + 1`. -/
@[expose] def intersectionMatrix : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j =>
    if (j : ℕ) + 1 = i then c q i
    else if (j : ℕ) = i then a m q s i
    else if (j : ℕ) = i + 1 then b m q s i
    else 0

theorem intersectionMatrix_mulVec (u : ℕ → R) (i : Fin (m + 1)) :
    (intersectionMatrix m q s).mulVec (fun x => u x) i =
      c q i * u (i - 1) + a m q s i * u i + b m q s i * u (i + 1) :=
  (Fin.sum_univ_eq_sum_range (fun x => (if x + 1 = (i : ℕ) then c q i else if x = i
    then a m q s i else if x = i + 1 then b m q s i else 0) * u x) (m + 1)).trans <|
    sum_tridiagonal m _ _ _ u (Nat.lt_succ_iff.mp i.isLt) (fun h => by simp [h, c])
      (fun h => by simp [h, b])

end CommRing

section OrderedCommRing

section PartialOrder

variable {K : Type*} [CommRing K] [PartialOrder K] [IsStrictOrderedRing K] (m : ℕ) {q s : K}

/-- **Eigenvalues of the dual polar array**: for `j ≤ m`, `θ_j = s [m - j]_q - [j]_q` is an
eigenvalue of the intersection matrix, with eigenvector `eigenvector m q s j`. -/
theorem hasEigenvector_intersectionMatrix (hq : 0 ≤ q) {j : ℕ} (hj : j ≤ m) :
    Module.End.HasEigenvector (intersectionMatrix m q s).mulVecLin (eigenvalue m q s j)
      (fun i : Fin (m + 1) => eigenvector m q s j i) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr (funext fun i => ?_), fun h => ?_⟩
  · rw [Matrix.mulVecLin_apply, intersectionMatrix_mulVec, Pi.smul_apply, smul_eq_mul]
    exact eigenvector_recurrence m q s (Nat.lt_succ_iff.mp i.isLt) hj
  · have := congrFun h (Fin.last m)
    rw [Fin.val_last, eigenvector_self] at this
    exact (gaussBinom_pos hq hj).ne' this

/-- The eigenvalues are strictly decreasing: `θ_0 > θ_1 > ⋯ > θ_m`. -/
theorem eigenvalue_strictAntiOn (hq : 0 < q) (hs : 0 ≤ s) :
    StrictAntiOn (eigenvalue m q s) (Set.Iic m) := by
  intro l _ j hj hlj
  rw [← sub_pos, eigenvalue_sub_eigenvalue m q s hlj.le hj]
  exact mul_pos (geom_sum_pos hq.le (Nat.sub_ne_zero_of_lt hlj))
    (add_pos_of_nonneg_of_pos (mul_nonneg hs (pow_nonneg hq.le _)) (pow_pos hq _))

end PartialOrder

section LinearOrder

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] (m : ℕ) {q s : K}

/-- `θ_m = -θ_0` exactly when `s = 1`: among the dual polar arrays only that of the bipartite graph
`D_m(q)` has a spectrum symmetric about `0`. -/
theorem eigenvalue_self_eq_neg_eigenvalue_zero_iff (hq : 0 ≤ q) (hm : m ≠ 0) :
    eigenvalue m q s m = -eigenvalue m q s 0 ↔ s = 1 := by
  have hpos := geom_sum_pos hq hm
  rw [← mul_eigenvalue_self, eq_comm, mul_eq_right₀]
  simp [eigenvalue, hpos.ne']

end LinearOrder

end OrderedCommRing

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (m : ℕ) {q s : K}

/-- **Spectrum of the dual polar array**: the eigenvalues of the intersection matrix are exactly
`θ_0, …, θ_m`. -/
theorem spectrum_intersectionMatrix (hq : 0 < q) (hs : 0 ≤ s) :
    spectrum K (intersectionMatrix m q s) = eigenvalue m q s '' Set.Iic m := by
  rw [← Matrix.spectrum_mulVecLin]
  refine Set.Subset.antisymm (fun μ hμ => ?_) ?_
  · by_contra hμ'
    obtain ⟨w, hw⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ).exists_hasEigenvector
    have hinj : Function.Injective
        (fun o : Option (Fin (m + 1)) => o.elim μ fun j => eigenvalue m q s j) := by
      rintro (_ | j) (_ | l) h
      · rfl
      · exact (hμ' ⟨l, Nat.lt_succ_iff.mp l.isLt, h.symm⟩).elim
      · exact (hμ' ⟨j, Nat.lt_succ_iff.mp j.isLt, h⟩).elim
      · exact congrArg _ (Fin.ext ((eigenvalue_strictAntiOn m hq hs).injOn
          (Nat.lt_succ_iff.mp j.isLt) (Nat.lt_succ_iff.mp l.isLt) h))
    have hli := Module.End.eigenvectors_linearIndependent' (intersectionMatrix m q s).mulVecLin
      _ hinj (fun o => o.elim w fun j i => eigenvector m q s j i) (by
        rintro (_ | j)
        · exact hw
        · exact hasEigenvector_intersectionMatrix m hq.le (Nat.lt_succ_iff.mp j.isLt))
    simpa using hli.fintype_card_le_finrank
  · rintro _ ⟨j, hj, rfl⟩
    exact (Module.End.hasEigenvalue_of_hasEigenvector
      (hasEigenvector_intersectionMatrix m hq.le hj)).mem_spectrum

/-- The normalized spectral gap `1 - θ_1 / θ_0` of the dual polar array. -/
@[expose] def spectralGap (q s : K) : K := 1 - eigenvalue m q s 1 / eigenvalue m q s 0

/-- The **spectral gap of the dual polar array**:
`1 - θ_1 / θ_0 = 1 - 1 / q + (s + q) / (s q [m]_q)`. -/
theorem spectralGap_eq (hq : 0 < q) (hs : 0 < s) (hm : m ≠ 0) :
    spectralGap m q s = 1 - q⁻¹ + (s + q) / (s * q * ∑ i ∈ range m, q ^ i) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by lia⟩
  have hpos : 0 < q * ∑ i ∈ range n, q ^ i + 1 := by positivity
  simp only [spectralGap, eigenvalue, Nat.add_sub_cancel, Nat.sub_zero, range_one, sum_singleton,
    pow_zero, range_zero, sum_empty, sub_zero, geom_sum_succ]
  field_simp
  ring

/-- The spectral gap of the dual polar array exceeds `1 - 1 / q`. -/
theorem one_sub_inv_lt_spectralGap (hq : 0 < q) (hs : 0 < s) (hm : m ≠ 0) :
    1 - q⁻¹ < spectralGap m q s := by
  have := geom_sum_pos hq.le hm
  rw [spectralGap_eq m hq hs hm]
  exact lt_add_of_pos_right _ (by positivity)

end Field

end Cslib.DualPolar
