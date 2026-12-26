/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS
public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Homomorphic Encrypted Matrix Multiplication in CKKS

Formalizes the Jiang--Kim--Lauter--Song encrypted square matrix multiplication algorithm
([JiangKimLauterSong2018], §3.1, Eq. (2), §3.2, and §§3.3.1--3.3.2, Algorithm 2) as a **fully
packed CKKS instantiation with deterministic error bounds** (`hr : r * r = 2 ^ m / 2`, forcing `m`
odd and `r = 2 ^ ((m - 1) / 2)` for `0 < r`, or `r = m = 0`) in leveled CKKS at constant
multiplicative depth `3` (independent of `r`) using active-subset diagonal linear transforms
(`CKKS.sparseDiagLinear`). Background references: [CheonKimKimSong2017] (CKKS rescaling) and
[CheonHanKimKimSong2018] (§4.3, diagonal transforms).

1. **Row-major encoding and diagonal-sparse row-selection matrices** (`matToVec`,
   `rowSelectMatrix`, `matSigma`, `matTau`, `matPhi`, `matPsi`, `diagMatMul_eq_mul`): encodes an
   `r × r` matrix over any non-associative semiring `R` into `Fin (r * r)` in row-major order and
   proves the four-permutation Hadamard-sum identity ([JiangKimLauterSong2018], §3.2, Eq. (2))
   expressing `matToVec (A * B)` as a sum of `r` slotwise products of permuted copies of `A` and
   `B`, together with diagonal support bounds `sigmaDiags`, `tauDiags`, `phiDiags`, `psiDiags` of
   cardinalities `2 * r - 1`, `r`, `1` or `2`, and `1` (§§3.3.1--3.3.2).
2. **Rescaled sparse diagonal linear transforms** (`sparseDiagLinearRescale`,
   `sparseDiagLinearErr`, `sparseDiagLinearRescaleErr`,
   `sparseDiagLinearRescale_phase_and_error_le`): combines `CKKS.sparseDiagLinear` and
   `CKKS.sparseDiagLinear_phase_and_error_le` with `CKKS.rescale`, requiring rotation-key validity,
   diagonal approximation, and input/modulus premises only when `S.Nonempty`.
3. **Depth-3 homomorphic matrix multiplication and decryption error** (`MatMulKeys`,
   `ValidMatMulKeys`, `MatMulDiags`, `ValidMatMulDiags`, `encodeMatMulDiags`, `ckksMatMul`,
   `ckksMatMulErr`, `ckksMatMul_phase_and_error_le`, `decrypt_ckksMatMul_error_le`): implements
   the CKKS realization of the three-step permutation/aggregate schedule of
   [JiangKimLauterSong2018], Algorithm 2 — two rescaled sparse diagonal linear-transform levels
   (`σ`/`τ` at `ℓ + 3 → ℓ + 2` and `φ_k`/`ψ_k` at `ℓ + 2 → ℓ + 1`) plus one relinearized
   multiplication-and-rescaling level (`ℓ + 1 → ℓ`), materializing intermediate ciphertexts via
   `RLWE.materializeCiphertext` — and proves worst-case canonical-embedding and approximate
   decryption error bounds.

## Scope

* This module is a fully packed CKKS instantiation with deterministic error bounds of
  [JiangKimLauterSong2018] (§3.1, Eq. (2), §3.2, and §§3.3.1--3.3.2, Algorithm 2). Matrices are
  fully packed into all `2 ^ m / 2` CKKS slots (`hr : r * r = 2 ^ m / 2`, so positive dimensions
  require odd `m` and power-of-two `r`, with no zero-padding; `r = m = 0` is handled vacuously).
  The three stages realize the source's permutation/aggregate schedule in CKKS with two
  second-level differences from Algorithm 2 / §3.3.2: (a) Algorithm 2 starts its shift loop at
  `k = 1` and reuses the step-1 ciphertexts directly for the `k = 0` product, whereas Lean applies
  rescaled identity transforms to both `k = 0` branches; and (b) §3.3.2 implements each nonzero
  `W_k` shift by rotation alone, whereas Lean multiplies by an encoded all-ones diagonal and
  rescales, putting all branches at a common scale (affecting plaintext multiplication and error
  accounting).
* All error bounds are deterministic worst-case bounds over `LeveledParams m` using base-`2^b`
  gadget key-switching (`automorphKeySwitch` and `mulRelin`); offset `0` is still key-switched
  inside `sparseDiagLinear` (matching `CKKS.diagLinear`, unlike `RLWE.rotStep`). Probabilistic
  noise distributions, rectangular or padded matrix packing, and baby-step / giant-step
  linear-transform optimization are out of scope.
* Across both linear-transform levels of `ckksMatMul`, the active rotation offsets lie inside
  `sigmaDiags r ∪ tauDiags r` (cardinality at most `3 * r - 2`), and `secret_le`, `rlk_valid`,
  input phase, and no-wrap premises are gated on `0 < r` (vacuous when `r = 0`).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.CKKS.matToVec`: row-major vectorization `Matrix (Fin r) (Fin r) R →
  Fin (r * r) → R`.
* `Cslib.Crypto.RLWE.CKKS.rowSelectMatrix`, `Cslib.Crypto.RLWE.CKKS.sigmaPerm`,
  `Cslib.Crypto.RLWE.CKKS.tauPerm`, `Cslib.Crypto.RLWE.CKKS.phiPerm`,
  `Cslib.Crypto.RLWE.CKKS.psiPerm`, `Cslib.Crypto.RLWE.CKKS.matSigma`,
  `Cslib.Crypto.RLWE.CKKS.matTau`, `Cslib.Crypto.RLWE.CKKS.matPhi`,
  `Cslib.Crypto.RLWE.CKKS.matPsi`: index maps and row-selection matrices for the four
  diagonal-sparse steps.
* `Cslib.Crypto.RLWE.CKKS.sigmaDiags`, `Cslib.Crypto.RLWE.CKKS.tauDiags`,
  `Cslib.Crypto.RLWE.CKKS.phiDiags`, `Cslib.Crypto.RLWE.CKKS.psiDiags`: diagonal support-bound
  offset sets for `matSigma`, `matTau`, `matPhi`, and `matPsi`.
* `Cslib.Crypto.RLWE.CKKS.sparseDiagLinearRescale`,
  `Cslib.Crypto.RLWE.CKKS.sparseDiagLinearRescaleErr`: rescaled active-subset diagonal linear
  transform and canonical-embedding error bound (built on `CKKS.sparseDiagLinearErr` and
  `CKKS.rescaleNoiseOfBound`).
* `Cslib.Crypto.RLWE.CKKS.castMat`, `Cslib.Crypto.RLWE.CKKS.castDiags`,
  `Cslib.Crypto.RLWE.CKKS.MatMulKeys`, `Cslib.Crypto.RLWE.CKKS.ValidMatMulKeys`,
  `Cslib.Crypto.RLWE.CKKS.MatMulDiags`, `Cslib.Crypto.RLWE.CKKS.ValidMatMulDiags`,
  `Cslib.Crypto.RLWE.CKKS.encodeMatMulDiags`, `Cslib.Crypto.RLWE.CKKS.ckksMatMul`,
  `Cslib.Crypto.RLWE.CKKS.ckksMatMulErr`: depth-3 homomorphic CKKS matrix multiplication, its
  evaluation-key and diagonal bundles, and its closed-form worst-case error bound.

## Main results

* `Cslib.Crypto.RLWE.CKKS.diagMatMul_eq_mul`: algebraic identity proving the four-transform
  diagonal sum computes `matToVec (A * B)` over any `NonAssocSemiring R` and any `r : ℕ`.
* `Cslib.Crypto.RLWE.CKKS.matSigma_diag_eq_zero`, `Cslib.Crypto.RLWE.CKKS.matTau_diag_eq_zero`,
  `Cslib.Crypto.RLWE.CKKS.matPhi_diag_eq_zero`, `Cslib.Crypto.RLWE.CKKS.matPsi_diag_eq_zero`,
  `Cslib.Crypto.RLWE.CKKS.card_sigmaDiags`, `Cslib.Crypto.RLWE.CKKS.card_tauDiags`,
  `Cslib.Crypto.RLWE.CKKS.card_phiDiags`, `Cslib.Crypto.RLWE.CKKS.card_psiDiags`,
  `Cslib.Crypto.RLWE.CKKS.card_sigmaDiags_union_tauDiags_le`,
  `Cslib.Crypto.RLWE.CKKS.rowSelectMatrix_row_l1_norm`: diagonal support bounds, candidate-set
  cardinalities, and unit row `ℓ₁`-norm of row-selection matrices.
* `Cslib.Crypto.RLWE.CKKS.sparseDiagLinearRescale_phase_and_error_le`: phase identity and
  slotwise error bound for `sparseDiagLinearRescale`.
* `Cslib.Crypto.RLWE.CKKS.validMatMulDiags_encodeMatMulDiags`,
  `Cslib.Crypto.RLWE.CKKS.ckksMatMul_phase_and_error_le`,
  `Cslib.Crypto.RLWE.CKKS.decrypt_ckksMatMul_error_le`: end-to-end depth-3 homomorphic matrix
  multiplication phase, canonical-embedding error, and approximate decryption error bounds.

## References

* [X. Jiang, M. Kim, K. Lauter, and Y. Song, *Secure Outsourced Matrix Computation and Application
  to Neural Networks*][JiangKimLauterSong2018], Proceedings of the 2018 ACM SIGSAC Conference on
  Computer and Communications Security (CCS '18), pp. 1209--1222, ACM, 2018 (IACR ePrint
  2018/1041). Primary algorithm reference: §3.1, Eq. (2), §3.2, and §§3.3.1--3.3.2, Algorithm 2
  (four permutations, Hadamard-sum identity, and three-step schedule).
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], Advances in Cryptology -- EUROCRYPT 2018, Lecture Notes in
  Computer Science, pp. 360--384, Springer International Publishing, 2018. Background reference
  (§4.3, diagonal transforms).
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], Advances in Cryptology -- ASIACRYPT 2017, Lecture Notes in
  Computer Science 10624, pp. 409--437, Springer, 2017. Background reference (CKKS rescaling).
-/

public section

namespace Cslib.Crypto.RLWE.CKKS

open Cslib Cslib.Crypto Cslib.Crypto.RLWE

/-! ### 1. Row-Major Encoding and Row-Selection Matrices -/

/-- Row-major vectorization of an `r × r` matrix via `Matrix.vec` on `A.transpose` composed with
`finProdFinEquiv.symm`: slot `i * r + j` holds entry `A i j`. -/
@[expose] def matToVec {R : Type*} {r : ℕ} (A : Matrix (Fin r) (Fin r) R) : Fin (r * r) → R :=
  Matrix.vec A.transpose ∘ finProdFinEquiv.symm

/-- Evaluating `matToVec A` at row-major index `(i, j)` recovers `A i j`. -/
@[simp] theorem matToVec_finProdFinEquiv {R : Type*} {r : ℕ}
    (A : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    matToVec A (finProdFinEquiv (i, j)) = A i j := by
  simp [matToVec, Matrix.vec]

/-- Row-selection matrix induced by an arbitrary map `π : Fin n → Fin n` (not necessarily
bijective), defined as `(1 : Matrix (Fin n) (Fin n) R).submatrix π id`: entry `(idx, idx')` is
`1` when `idx' = π idx` and `0` otherwise. -/
@[expose] def rowSelectMatrix {R : Type*} [Zero R] [One R] {n : ℕ} (π : Fin n → Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.submatrix (1 : Matrix (Fin n) (Fin n) R) π id

/-- Multiplying a vector by `rowSelectMatrix π` composes with `π`. -/
@[simp] theorem rowSelectMatrix_mulVec {R : Type*} [NonAssocSemiring R] {n : ℕ}
    (π : Fin n → Fin n) (v : Fin n → R) (idx : Fin n) :
    (rowSelectMatrix (R := R) π).mulVec v idx = v (π idx) := by
  have h := congrFun (Matrix.submatrix_mulVec_equiv (1 : Matrix (Fin n) (Fin n) R) v π
    (Equiv.refl (Fin n))) idx
  simpa only [rowSelectMatrix, Equiv.coe_refl, Equiv.refl_symm, id_eq, Matrix.one_mulVec,
    Function.comp_def] using h

/-- Every row of `rowSelectMatrix π` over `ℂ` has `ℓ₁`-norm `1`. -/
theorem rowSelectMatrix_row_l1_norm {n : ℕ} (π : Fin n → Fin n) (idx : Fin n) :
    ∑ idx' : Fin n, ‖(rowSelectMatrix (R := ℂ) π) idx idx'‖ = 1 := by
  simp [rowSelectMatrix, Matrix.one_apply, apply_ite norm]

private theorem rowSelectMatrix_diag_eq_zero_of_ne {R : Type*} [Zero R] [One R] {n : ℕ}
    (π : Fin n → Fin n) {idx δ : Fin n} (h : idx + δ ≠ π idx) :
    rowSelectMatrix (R := R) π idx (idx + δ) = 0 := by
  simp [rowSelectMatrix, h.symm]

/-- Initial row-skew map `σ` on `Fin (r * r)`: sends `(i, j)` to `(i, i + j)` mod `r`. -/
@[expose] def sigmaPerm (r : ℕ) (idx : Fin (r * r)) : Fin (r * r) :=
  let p := finProdFinEquiv.symm idx
  finProdFinEquiv (p.1, p.1 + p.2)

/-- Initial column-skew map `τ` on `Fin (r * r)`: sends `(i, j)` to `(i + j, j)` mod `r`. -/
@[expose] def tauPerm (r : ℕ) (idx : Fin (r * r)) : Fin (r * r) :=
  let p := finProdFinEquiv.symm idx
  finProdFinEquiv (p.1 + p.2, p.2)

/-- Step-`k` horizontal shift `φ_k` on `Fin (r * r)`: sends `(i, j)` to `(i, j + k)` mod `r`. -/
@[expose] def phiPerm (r : ℕ) (k : Fin r) (idx : Fin (r * r)) : Fin (r * r) :=
  let p := finProdFinEquiv.symm idx
  finProdFinEquiv (p.1, p.2 + k)

/-- Step-`k` vertical shift `ψ_k` on `Fin (r * r)`: sends `(i, j)` to `(i + k, j)` mod `r`. -/
@[expose] def psiPerm (r : ℕ) (k : Fin r) (idx : Fin (r * r)) : Fin (r * r) :=
  let p := finProdFinEquiv.symm idx
  finProdFinEquiv (p.1 + k, p.2)

/-- Row-skew selection matrix `U_σ` satisfying
`(matSigma r *ᵥ matToVec A) (i, j) = A i (i + j)`. -/
@[expose] def matSigma {R : Type*} [Zero R] [One R] (r : ℕ) :
    Matrix (Fin (r * r)) (Fin (r * r)) R :=
  rowSelectMatrix (sigmaPerm r)

/-- Column-skew selection matrix `U_τ` satisfying
`(matTau r *ᵥ matToVec B) (i, j) = B (i + j) j`. -/
@[expose] def matTau {R : Type*} [Zero R] [One R] (r : ℕ) :
    Matrix (Fin (r * r)) (Fin (r * r)) R :=
  rowSelectMatrix (tauPerm r)

/-- Step-`k` horizontal shift matrix `V_k` satisfying
`(matPhi r k *ᵥ matToVec X) (i, j) = X i (j + k)`. -/
@[expose] def matPhi {R : Type*} [Zero R] [One R] (r : ℕ) (k : Fin r) :
    Matrix (Fin (r * r)) (Fin (r * r)) R :=
  rowSelectMatrix (phiPerm r k)

/-- Step-`k` vertical shift matrix `W_k` satisfying
`(matPsi r k *ᵥ matToVec Y) (i, j) = Y (i + k) j`. -/
@[expose] def matPsi {R : Type*} [Zero R] [One R] (r : ℕ) (k : Fin r) :
    Matrix (Fin (r * r)) (Fin (r * r)) R :=
  rowSelectMatrix (psiPerm r k)

/-- Action of `matSigma r` on a row-major vectorized matrix: slot `(i, j)` receives `A i (i + j)`.
-/
@[simp] theorem matSigma_mulVec_matToVec {R : Type*} [NonAssocSemiring R] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    (matSigma r).mulVec (matToVec A) (finProdFinEquiv (i, j)) = A i (i + j) := by
  simp [matSigma, sigmaPerm]

/-- Action of `matTau r` on a row-major vectorized matrix: slot `(i, j)` receives `B (i + j) j`.
-/
@[simp] theorem matTau_mulVec_matToVec {R : Type*} [NonAssocSemiring R] {r : ℕ}
    (B : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    (matTau r).mulVec (matToVec B) (finProdFinEquiv (i, j)) = B (i + j) j := by
  simp [matTau, tauPerm]

/-- Action of `matPhi r k` on a row-major vectorized matrix: slot `(i, j)` receives `X i (j + k)`.
-/
@[simp] theorem matPhi_mulVec_matToVec {R : Type*} [NonAssocSemiring R] {r : ℕ}
    (k : Fin r) (X : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    (matPhi r k).mulVec (matToVec X) (finProdFinEquiv (i, j)) = X i (j + k) := by
  simp [matPhi, phiPerm]

/-- Action of `matPsi r k` on a row-major vectorized matrix: slot `(i, j)` receives `Y (i + k) j`.
-/
@[simp] theorem matPsi_mulVec_matToVec {R : Type*} [NonAssocSemiring R] {r : ℕ}
    (k : Fin r) (Y : Matrix (Fin r) (Fin r) R) (i j : Fin r) :
    (matPsi r k).mulVec (matToVec Y) (finProdFinEquiv (i, j)) = Y (i + k) j := by
  simp [matPsi, psiPerm]

/-- Algebraic correctness of row-major diagonal matrix multiplication over any `NonAssocSemiring R`
and any `r : ℕ`: summing the `r` slotwise products of `(matPhi r k *ᵥ matSigma r *ᵥ matToVec A)`
and `(matPsi r k *ᵥ matTau r *ᵥ matToVec B)` recovers `matToVec (A * B)`. -/
theorem diagMatMul_eq_mul {R : Type*} [NonAssocSemiring R] {r : ℕ}
    (A B : Matrix (Fin r) (Fin r) R) :
    (∑ k : Fin r, fun idx =>
      (matPhi r k).mulVec ((matSigma r).mulVec (matToVec A)) idx *
      (matPsi r k).mulVec ((matTau r).mulVec (matToVec B)) idx) =
      matToVec (A * B) := by
  funext idx
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
  have : NeZero r := ⟨Nat.ne_of_gt i.pos⟩
  simp only [Finset.sum_apply, matPhi, matSigma, matPsi, matTau, rowSelectMatrix_mulVec,
    phiPerm, sigmaPerm, psiPerm, tauPerm, Equiv.symm_apply_apply, matToVec_finProdFinEquiv,
    Matrix.mul_apply]
  have hsum : ∀ k : Fin r, i + (j + k) = (i + j) + k ∧ (i + k) + j = (i + j) + k := fun k =>
    ⟨(add_assoc i j k).symm, by rw [add_right_comm]⟩
  simp_rw [fun k => (hsum k).1, fun k => (hsum k).2]
  exact Fintype.sum_equiv (Equiv.addLeft (i + j))
    (fun k => A i ((i + j) + k) * B ((i + j) + k) j) (fun l => A i l * B l j) fun _ => rfl

/-! ### 2. Diagonal Support Bounds and Cardinalities -/

/-- Diagonal support-bound set for `matSigma r`: `{0, ..., r - 1} ∪ {r² - r + 1, ..., r² - 1}`
(cardinality `2 * r - 1` for every `r : ℕ`). -/
@[expose] def sigmaDiags (r : ℕ) : Finset (Fin (r * r)) :=
  Finset.univ.image (fun i : Fin r => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_mul_self r)⟩) ∪
  (Finset.univ.filter fun i : Fin r => i.val ≠ 0).image
    (fun i : Fin r => ⟨r * r - r + i.val, by
      have hle : r ≤ r * r := Nat.le_mul_self r
      have hi := i.isLt
      omega⟩)

/-- Diagonal support-bound set for `matTau r`: `{0, r, ..., (r - 1) * r}` (cardinality `r`). -/
@[expose] def tauDiags (r : ℕ) : Finset (Fin (r * r)) :=
  Finset.univ.image fun j : Fin r => ⟨j.val * r, Nat.mul_lt_mul_of_pos_right j.isLt j.pos⟩

/-- Diagonal support-bound set for `matPhi r k`: `{0}` when `k.val = 0`, and `{k, r² - r + k}`
otherwise (cardinality `1` when `k = 0`, `2` otherwise). -/
@[expose] def phiDiags (r : ℕ) (k : Fin r) : Finset (Fin (r * r)) :=
  if k.val = 0 then
    {⟨0, Nat.mul_pos k.pos k.pos⟩}
  else
    {⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_mul_self r)⟩,
     ⟨r * r - r + k.val, by
       have hle : r ≤ r * r := Nat.le_mul_self r
       have hk := k.isLt
       omega⟩}

/-- Diagonal support-bound set for `matPsi r k`: singleton `{k * r}` (cardinality `1`). -/
@[expose] def psiDiags (r : ℕ) (k : Fin r) : Finset (Fin (r * r)) :=
  {⟨k.val * r, Nat.mul_lt_mul_of_pos_right k.isLt k.pos⟩}

private theorem fin_add_val_eq_row_shift {r : ℕ} (i j s : Fin r) {δ : Fin (r * r)}
    (h : finProdFinEquiv (i, j) + δ = finProdFinEquiv (i, j + s)) :
    δ.val = s.val ∨ (s.val ≠ 0 ∧ δ.val = r * r - r + s.val) := by
  have hval : (j.val + r * i.val + δ.val) % (r * r) = (j.val + s.val) % r + r * i.val :=
    congrArg Fin.val h
  have hrr : r * i.val + r ≤ r * r := by
    rw [mul_comm r i.val, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right r i.isLt
  have hj := j.isLt
  have hs := s.isLt
  rw [Nat.add_mod_eq_ite (m := j.val + r * i.val) (n := δ.val) (k := r * r),
    Nat.add_mod_eq_ite (m := j.val) (n := s.val) (k := r),
    Nat.mod_eq_of_lt (by omega : j.val + r * i.val < r * r),
    Nat.mod_eq_of_lt δ.isLt, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hs] at hval
  split_ifs at hval <;> omega

private theorem fin_add_val_eq_col_shift {r : ℕ} (i j s : Fin r) {δ : Fin (r * r)}
    (h : finProdFinEquiv (i, j) + δ = finProdFinEquiv (i + s, j)) :
    δ.val = s.val * r := by
  have hval : (j.val + r * i.val + δ.val) % (r * r) = j.val + r * ((i.val + s.val) % r) :=
    congrArg Fin.val h
  have hrr : r * i.val + r ≤ r * r := by
    rw [mul_comm r i.val, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right r i.isLt
  have hj := j.isLt
  rw [Nat.add_mod_eq_ite (m := j.val + r * i.val) (n := δ.val) (k := r * r),
    Nat.add_mod_eq_ite (m := i.val) (n := s.val) (k := r),
    Nat.mod_eq_of_lt (by omega : j.val + r * i.val < r * r),
    Nat.mod_eq_of_lt δ.isLt, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt s.isLt] at hval
  have hsrr : s.val * r < r * r := Nat.mul_lt_mul_of_pos_right s.isLt i.pos
  have hmul : r * (i.val + s.val) = r * i.val + s.val * r := by rw [mul_add, mul_comm r s.val]
  by_cases h2 : r ≤ i.val + s.val
  · have : r * (i.val + s.val - r) + r * r = r * i.val + s.val * r := by
      rw [← mul_add, Nat.sub_add_cancel h2, hmul]
    simp only [h2, ↓reduceIte] at hval
    split_ifs at hval <;> omega
  · simp only [h2, ↓reduceIte] at hval
    split_ifs at hval <;> omega

/-- Every diagonal of `matSigma r` outside `sigmaDiags r` vanishes identically. -/
theorem matSigma_diag_eq_zero {R : Type*} [Zero R] [One R] {r : ℕ} (idx δ : Fin (r * r))
    (hδ : δ ∉ sigmaDiags r) : matSigma (R := R) r idx (idx + δ) = 0 := by
  refine rowSelectMatrix_diag_eq_zero_of_ne (sigmaPerm r) fun heq => hδ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
  have : NeZero r := ⟨Nat.ne_of_gt i.pos⟩
  simp only [sigmaPerm, Equiv.symm_apply_apply] at heq
  rw [add_comm i j] at heq
  rcases fin_add_val_eq_row_shift i j i heq with h1 | ⟨hne, h2⟩
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Fin.ext h1.symm⟩)
  · exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, Fin.ext h2.symm⟩)

/-- Every diagonal of `matTau r` outside `tauDiags r` vanishes identically. -/
theorem matTau_diag_eq_zero {R : Type*} [Zero R] [One R] {r : ℕ} (idx δ : Fin (r * r))
    (hδ : δ ∉ tauDiags r) : matTau (R := R) r idx (idx + δ) = 0 := by
  refine rowSelectMatrix_diag_eq_zero_of_ne (tauPerm r) fun heq => hδ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp only [tauPerm, Equiv.symm_apply_apply] at heq
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _,
    Fin.ext (fin_add_val_eq_col_shift i j j heq).symm⟩

/-- Every diagonal of `matPhi r k` outside `phiDiags r k` vanishes identically. -/
theorem matPhi_diag_eq_zero {R : Type*} [Zero R] [One R] {r : ℕ} (k : Fin r)
    (idx δ : Fin (r * r)) (hδ : δ ∉ phiDiags r k) :
    matPhi (R := R) r k idx (idx + δ) = 0 := by
  refine rowSelectMatrix_diag_eq_zero_of_ne (phiPerm r k) fun heq => hδ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp only [phiPerm, Equiv.symm_apply_apply] at heq
  rcases fin_add_val_eq_row_shift i j k heq with h1 | ⟨hne, h2⟩
  · by_cases hk : k.val = 0
    · simp only [phiDiags, hk, ↓reduceIte, Finset.mem_singleton]
      exact Fin.ext (by simp [h1, hk])
    · simp only [phiDiags, hk, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl (Fin.ext h1)
  · simp only [phiDiags, hne, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr (Fin.ext h2)

/-- Every diagonal of `matPsi r k` outside `psiDiags r k` vanishes identically. -/
theorem matPsi_diag_eq_zero {R : Type*} [Zero R] [One R] {r : ℕ} (k : Fin r)
    (idx δ : Fin (r * r)) (hδ : δ ∉ psiDiags r k) :
    matPsi (R := R) r k idx (idx + δ) = 0 := by
  refine rowSelectMatrix_diag_eq_zero_of_ne (psiPerm r k) fun heq => hδ ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp only [psiPerm, Equiv.symm_apply_apply] at heq
  exact Finset.mem_singleton.mpr (Fin.ext (fin_add_val_eq_col_shift i j k heq))

/-- Cardinality of `sigmaDiags r`: `2 * r - 1` for every `r : ℕ`. -/
theorem card_sigmaDiags (r : ℕ) : (sigmaDiags r).card = 2 * r - 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [sigmaDiags]
  · let f1 : Fin r → Fin (r * r) := fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_mul_self r)⟩
    let f2 : Fin r → Fin (r * r) := fun i =>
      ⟨r * r - r + i.val, by
        have hle : r ≤ r * r := Nat.le_mul_self r
        have hi := i.isLt
        omega⟩
    have hdisj : Disjoint (Finset.univ.image f1)
        ((Finset.univ.filter fun i : Fin r => i.val ≠ 0).image f2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨i2, hi2, heq⟩
      have hne : i2.val ≠ 0 := (Finset.mem_filter.mp hi2).2
      have hval : r * r - r + i2.val = i1.val := congrArg Fin.val heq
      have h2 : 2 ≤ r := by omega
      have hrr : 2 * r ≤ r * r := Nat.mul_le_mul_right r h2
      have := i1.isLt
      omega
    have hf1 : Function.Injective f1 := fun a b h =>
      Fin.ext (by simpa [f1] using congrArg Fin.val h)
    have hf2 : Function.Injective f2 := fun a b h => by
      have hval : r * r - r + a.val = r * r - r + b.val := congrArg Fin.val h
      exact Fin.ext (by omega)
    rw [show sigmaDiags r = Finset.univ.image f1 ∪
        (Finset.univ.filter fun i : Fin r => i.val ≠ 0).image f2 from rfl,
      Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf1,
      Finset.card_image_of_injective _ hf2, Finset.card_univ, Fintype.card_fin]
    have hfilt : (Finset.univ.filter fun i : Fin r => i.val ≠ 0) = Finset.univ.erase ⟨0, hr⟩ := by
      ext i
      simp [Fin.ext_iff]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      ← Nat.add_sub_assoc hr, ← two_mul]

/-- Cardinality of `tauDiags r`: `r` for every `r : ℕ`. -/
theorem card_tauDiags (r : ℕ) : (tauDiags r).card = r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [tauDiags]
  · rw [tauDiags, Finset.card_image_of_injective _ (fun a b h =>
      Fin.ext (Nat.eq_of_mul_eq_mul_right hr (congrArg Fin.val h))),
      Finset.card_univ, Fintype.card_fin]

/-- Cardinality of `phiDiags r k`: `1` when `k.val = 0`, and `2` otherwise. -/
theorem card_phiDiags (r : ℕ) (k : Fin r) :
    (phiDiags r k).card = if k.val = 0 then 1 else 2 := by
  by_cases hk : k.val = 0
  · simp [phiDiags, hk]
  · simp only [phiDiags, hk, ↓reduceIte]
    rw [Finset.card_pair]
    intro heq
    have hval : k.val = r * r - r + k.val := congrArg Fin.val heq
    have h2 : 2 ≤ r := by omega
    have hrr : 2 * r ≤ r * r := Nat.mul_le_mul_right r h2
    have := k.isLt
    omega

/-- Upper bound `(phiDiags r k).card ≤ min r 2` (`1` when `r = 1`, `2` when `2 ≤ r`). -/
theorem card_phiDiags_le (r : ℕ) (k : Fin r) : (phiDiags r k).card ≤ min r 2 := by
  rw [card_phiDiags]
  split_ifs with hk
  · have := k.pos
    omega
  · have := k.isLt
    omega

/-- Cardinality of `psiDiags r k`: `1`. -/
theorem card_psiDiags (r : ℕ) (k : Fin r) : (psiDiags r k).card = 1 :=
  Finset.card_singleton _

/-- Every offset in `phiDiags r k` lies in `sigmaDiags r`. -/
theorem phiDiags_subset_sigmaDiags (r : ℕ) (k : Fin r) : phiDiags r k ⊆ sigmaDiags r := by
  intro x hx
  by_cases hk : k.val = 0
  · simp only [phiDiags, hk, ↓reduceIte, Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Fin.ext hk⟩)
  · simp only [phiDiags, hk, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)

/-- Every offset in `psiDiags r k` lies in `tauDiags r`. -/
theorem psiDiags_subset_tauDiags (r : ℕ) (k : Fin r) : psiDiags r k ⊆ tauDiags r := by
  intro x hx
  rw [psiDiags, Finset.mem_singleton] at hx
  subst hx
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩

/-- Combined active rotation-offset set `sigmaDiags r ∪ tauDiags r` has cardinality at most
`3 * r - 2` for every `r : ℕ` (empty at `r = 0`; for `0 < r`, offset `0` belongs to both sets). -/
theorem card_sigmaDiags_union_tauDiags_le (r : ℕ) :
    (sigmaDiags r ∪ tauDiags r).card ≤ 3 * r - 2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [sigmaDiags, tauDiags]
  · let z : Fin (r * r) := ⟨0, Nat.mul_pos hr hr⟩
    have hz1 : z ∈ sigmaDiags r :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, rfl⟩)
    have hz2 : z ∈ tauDiags r :=
      Finset.mem_image.mpr ⟨⟨0, hr⟩, Finset.mem_univ _, Fin.ext (Nat.zero_mul r)⟩
    have hpos : 1 ≤ (sigmaDiags r ∩ tauDiags r).card :=
      Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hz1, hz2⟩⟩
    have h := Finset.card_union_add_card_inter (sigmaDiags r) (tauDiags r)
    rw [card_sigmaDiags, card_tauDiags] at h
    omega

/-! ### 3. Rescaled Sparse Diagonal Homomorphic Linear Transforms -/

/-- Rescaled sparse diagonal homomorphic linear transform: applies `CKKS.sparseDiagLinear` at
modulus `q` and rescales to modulus `q'`. -/
def sparseDiagLinearRescale {m ℓ : ℕ} (q q' b : ℕ) (S : Finset (Fin (2 ^ m / 2)))
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q' :=
  rescale q q' (sparseDiagLinear b S rotPow diagPt ct)

/-- Canonical-embedding error bound for `sparseDiagLinearRescale` after rescaling from `q` to `q'`
with scale step `Δ' = (q' / q) * Δ₁ ^ 2` and secret coefficient bound `B_s`. -/
@[expose] noncomputable def sparseDiagLinearRescaleErr (m q q' b ℓ B_ksk B_s S_card : ℕ)
    (Δ₁ R_M M_z E_in ε_diag : ℝ) : ℝ :=
  ((q' : ℝ) / (q : ℝ)) * sparseDiagLinearErr m b ℓ B_ksk S_card Δ₁ R_M M_z E_in ε_diag +
    rescaleNoiseOfBound m B_s

/-- Phase identity and canonical-embedding error bound for `sparseDiagLinearRescale`: combines
`CKKS.sparseDiagLinear_phase_and_error_le` with `CKKS.rescale_phase_error_le` under
`Δ' = (q' / q) * Δ₁ ^ 2` to bound slotwise error against `Δ' * (M *ᵥ z)` by
`sparseDiagLinearRescaleErr` with the exact per-row `ℓ₁`-norm `∑ i, ‖M j i‖`. All key, modulus,
scale, secret, and input premises are guarded on `S.Nonempty`. -/
theorem sparseDiagLinearRescale_phase_and_error_le {m q q' : ℕ}
    (b ℓ B_ksk B_s : ℕ) (S : Finset (Fin (2 ^ m / 2)))
    (hq_pos : S.Nonempty → 0 < q) (hq : S.Nonempty → q ≤ 2 ^ (ℓ * b))
    {Δ₁ Δ' M_z E_in ε_diag : ℝ} (hΔ₁ : S.Nonempty → 0 ≤ Δ₁)
    (hstep : S.Nonempty → Δ' = ((q' : ℝ) / (q : ℝ)) * Δ₁ ^ 2)
    (s : Negacyclic ℤ (2 ^ m)) (hs : S.Nonempty → ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ B_s)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (hrk : ∀ k ∈ S, ∃ e_rot : Fin ℓ → Negacyclic ℤ (2 ^ m),
      IsKSK b (castPoly (q := q) s)
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := q) s))
        (rotPow k) e_rot ∧
      ∀ j i, |(e_rot j).coeffs i| ≤ B_ksk)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (M : Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) ℂ)
    (hzero : ∀ j k : Fin (2 ^ m / 2), k ∉ S → M j (j + k) = 0)
    (happrox : ∀ k ∈ S, ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt k) j - (Δ₁ : ℂ) * M j (j + k)‖ ≤ ε_diag)
    (ct : Ciphertext (2 ^ m) q) (v : Negacyclic ℤ (2 ^ m)) (z : Fin (2 ^ m / 2) → ℂ)
    (hph : S.Nonempty → ct.phase (castPoly (q := q) s) = castPoly (q := q) v)
    (hM_z : S.Nonempty → ∀ j : Fin (2 ^ m / 2), ‖z j‖ ≤ M_z)
    (hE_in : S.Nonempty → ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v j - (Δ₁ : ℂ) * z j‖ ≤ E_in) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (sparseDiagLinearRescale q q' b S rotPow diagPt ct).phase (castPoly (q := q') s) =
        castPoly (q := q') v' ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v' j - (Δ' : ℂ) * M.mulVec z j‖ ≤
          sparseDiagLinearRescaleErr m q q' b ℓ B_ksk B_s S.card Δ₁
            (∑ i : Fin (2 ^ m / 2), ‖M j i‖) M_z E_in ε_diag := by
  let hd := pow_ne_zero m two_ne_zero
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · refine ⟨0, ?_, fun j => ?_⟩
    · have hzeroCt : sparseDiagLinearRescale q q' b ∅ rotPow diagPt ct = ⟨0, 0⟩ := by
        cases h : sparseDiagLinearRescale q q' b ∅ rotPow diagPt ct with
        | mk mk bd =>
          congr 1 <;> ext i
          · simpa [sparseDiagLinearRescale, ZMod.modulusSwitch] using
              (congrArg (fun c => c.mask.coeffs i) h).symm.trans (rescale_mask_coeffs q q' _ i)
          · simpa [sparseDiagLinearRescale, ZMod.modulusSwitch] using
              (congrArg (fun c => c.body.coeffs i) h).symm.trans (rescale_body_coeffs q q' _ i)
      simp [hzeroCt, Ciphertext.phase]
    · have : NeZero (2 ^ m / 2) := ⟨Nat.ne_of_gt j.pos⟩
      have hM0 (i : Fin (2 ^ m / 2)) : M j i = 0 := by
        simpa using hzero j (i - j) (Finset.notMem_empty _)
      simp only [map_zero, Pi.zero_apply, Matrix.mulVec, dotProduct, hM0, zero_mul, norm_zero,
        Finset.sum_const_zero, mul_zero, sub_self, sparseDiagLinearRescaleErr,
        sparseDiagLinearErr, rescaleNoiseOfBound, Finset.card_empty, Nat.cast_zero, zero_mul,
        add_zero]
      positivity
  · have : NeZero q := ⟨(hq_pos hSne).ne'⟩
    obtain ⟨v_lin, hph_lin, hE_lin⟩ := sparseDiagLinear_phase_and_error_le b ℓ B_ksk S hq_pos hq
      (castPoly s) rotPow hrk diagPt M hΔ₁ hzero happrox ct v z hph hM_z hE_in
    obtain ⟨v', e_rs, hrs_ph, hrs_eq, _, hrs_emb⟩ :=
      rescale_phase_error_le (q' := q') hd s (sparseDiagLinear b S rotPow diagPt ct) v_lin hph_lin
    refine ⟨v', hrs_ph, fun j => ?_⟩
    let r : ℝ := (q' : ℝ) / (q : ℝ)
    have hsum : ∑ l : Fin (2 ^ m), |(s.coeffs l : ℝ)| ≤ ((2 ^ m : ℕ) : ℝ) * B_s :=
      (Finset.sum_le_sum fun l _ => (by exact_mod_cast hs hSne l : _ ≤ (B_s : ℝ))).trans_eq
        (by simp)
    rw [show embedInt hd v' j - (Δ' : ℂ) * M.mulVec z j =
        (r : ℂ) * (embedInt hd v_lin j - ((Δ₁ ^ 2 : ℝ) : ℂ) * M.mulVec z j) +
          canonicalEmbed (2 ^ m) hd (mapPoly Complex.ofRealHom e_rs) j by
      simp only [embedInt_eq_canonicalEmbedReal, canonicalEmbedReal_apply, hrs_eq, map_add,
        mapPoly_smul, Complex.ofRealHom_eq_coe, canonicalEmbed_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, (by exact_mod_cast hstep hSne : (Δ' : ℂ) = (r : ℂ) * ((Δ₁ ^ 2 : ℝ) : ℂ)), r]
      ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((hrs_emb j).trans (by
      simp only [rescaleNoiseOfBound]
      nlinarith)))
    simpa [r, abs_of_nonneg (by positivity : 0 ≤ r)] using
      mul_le_mul_of_nonneg_left (hE_lin j) (by positivity : 0 ≤ r)

/-! ### 4. Depth-3 Homomorphic CKKS Matrix Multiplication -/

/-- Reindexes an `(r * r) × (r * r)` matrix onto CKKS slots `Fin (2 ^ m / 2)` along
`hr : r * r = 2 ^ m / 2`. -/
@[expose] def castMat {R : Type*} {r m : ℕ} (hr : r * r = 2 ^ m / 2)
    (M : Matrix (Fin (r * r)) (Fin (r * r)) R) :
    Matrix (Fin (2 ^ m / 2)) (Fin (2 ^ m / 2)) R :=
  M.reindex (finCongr hr) (finCongr hr)

/-- Maps a set of diagonal offsets on `Fin (r * r)` onto `Fin (2 ^ m / 2)` along
`hr : r * r = 2 ^ m / 2`. -/
@[expose] def castDiags {r m : ℕ} (hr : r * r = 2 ^ m / 2) (S : Finset (Fin (r * r))) :
    Finset (Fin (2 ^ m / 2)) :=
  S.map (finCongr hr).toEmbedding

/-- Evaluation keys for depth-3 homomorphic matrix multiplication from level `ℓ + 3` down to
level `ℓ`: rotation keys at levels `ℓ + 3` and `ℓ + 2`, plus one relinearization key at level
`ℓ + 1`. -/
structure MatMulKeys {m : ℕ} (P : LeveledParams m) (ℓ : ℕ) where
  /-- Power-of-5 rotation keys at level `ℓ + 3` (used on `sigmaDiags r ∪ tauDiags r`). -/
  rotTop : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 3)) (P.ksLen (ℓ + 3))
  /-- Power-of-5 rotation keys at level `ℓ + 2` (used on `sigmaDiags r ∪ tauDiags r`). -/
  rotMid : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (ℓ + 2)) (P.ksLen (ℓ + 2))
  /-- Relinearization key at level `ℓ + 1`. -/
  rlk : KeySwitchKey (2 ^ m) (P.q (ℓ + 1)) (P.ksLen (ℓ + 1))

/-- Validity predicate for `MatMulKeys`: requires secret coefficient bound `P.secretBound` and
relinearization-key validity at level `ℓ + 1` when `0 < r`, and rotation-key validity only on
active offsets `castDiags hr (sigmaDiags r ∪ tauDiags r)` at levels `ℓ + 3` and `ℓ + 2`. -/
structure ValidMatMulKeys {m r : ℕ} (P : LeveledParams m) (ℓ : ℕ) (hr : r * r = 2 ^ m / 2)
    (s : Negacyclic ℤ (2 ^ m)) (keys : MatMulKeys P ℓ) : Prop where
  /-- Every coefficient of `s` has absolute value at most `P.secretBound` when `0 < r`. -/
  secret_le : 0 < r → ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ P.secretBound
  /-- Active rotation keys at level `ℓ + 3` are valid with noise at most `P.kskBound`. -/
  rotTop_valid : ∀ k ∈ castDiags hr (sigmaDiags r ∪ tauDiags r),
    ∃ e : Fin (P.ksLen (ℓ + 3)) → Negacyclic ℤ (2 ^ m),
      IsKSK P.b (castPoly (q := P.q (ℓ + 3)) s)
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q (ℓ + 3)) s))
        (keys.rotTop k) e ∧
      ∀ j i, |(e j).coeffs i| ≤ P.kskBound
  /-- Active rotation keys at level `ℓ + 2` are valid with noise at most `P.kskBound`. -/
  rotMid_valid : ∀ k ∈ castDiags hr (sigmaDiags r ∪ tauDiags r),
    ∃ e : Fin (P.ksLen (ℓ + 2)) → Negacyclic ℤ (2 ^ m),
      IsKSK P.b (castPoly (q := P.q (ℓ + 2)) s)
        (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q (ℓ + 2)) s))
        (keys.rotMid k) e ∧
      ∀ j i, |(e j).coeffs i| ≤ P.kskBound
  /-- Relinearization key at level `ℓ + 1` is valid with noise at most `P.kskBound` when `0 < r`. -/
  rlk_valid : 0 < r → ∃ e : Fin (P.ksLen (ℓ + 1)) → Negacyclic ℤ (2 ^ m),
    IsKSK P.b (castPoly (q := P.q (ℓ + 1)) s) ((castPoly (q := P.q (ℓ + 1)) s) ^ 2)
      keys.rlk e ∧
    ∀ j i, |(e j).coeffs i| ≤ P.kskBound

/-- Plaintext diagonal polynomials for the four sparse linear transforms of `ckksMatMul`. -/
structure MatMulDiags (m r : ℕ) where
  /-- Encoded diagonals of `matSigma r` at scale `P.Δ (ℓ + 3)`. -/
  diagSigma : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)
  /-- Encoded diagonals of `matTau r` at scale `P.Δ (ℓ + 3)`. -/
  diagTau : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)
  /-- Encoded diagonals of `matPhi r k` at scale `P.Δ (ℓ + 2)`. -/
  diagPhi : Fin r → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)
  /-- Encoded diagonals of `matPsi r k` at scale `P.Δ (ℓ + 2)`. -/
  diagPsi : Fin r → Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)

/-- Approximation predicate for `MatMulDiags`: requires slotwise encoding error at most `ε_diag`
only on the active diagonal offsets of each row-selection matrix. -/
structure ValidMatMulDiags {m r : ℕ} (P : LeveledParams m) (ℓ : ℕ) (hr : r * r = 2 ^ m / 2)
    (ε_diag : ℝ) (diags : MatMulDiags m r) : Prop where
  /-- Approximation bound for `diagSigma` on `castDiags hr (sigmaDiags r)`. -/
  sigma_approx : ∀ δ ∈ castDiags hr (sigmaDiags r), ∀ j : Fin (2 ^ m / 2),
    ‖embedInt (pow_ne_zero m two_ne_zero) (diags.diagSigma δ) j -
      (P.Δ (ℓ + 3) : ℂ) * castMat hr (matSigma (R := ℂ) r) j (j + δ)‖ ≤ ε_diag
  /-- Approximation bound for `diagTau` on `castDiags hr (tauDiags r)`. -/
  tau_approx : ∀ δ ∈ castDiags hr (tauDiags r), ∀ j : Fin (2 ^ m / 2),
    ‖embedInt (pow_ne_zero m two_ne_zero) (diags.diagTau δ) j -
      (P.Δ (ℓ + 3) : ℂ) * castMat hr (matTau (R := ℂ) r) j (j + δ)‖ ≤ ε_diag
  /-- Approximation bound for `diagPhi k` on `castDiags hr (phiDiags r k)`. -/
  phi_approx : ∀ (k : Fin r), ∀ δ ∈ castDiags hr (phiDiags r k), ∀ j : Fin (2 ^ m / 2),
    ‖embedInt (pow_ne_zero m two_ne_zero) (diags.diagPhi k δ) j -
      (P.Δ (ℓ + 2) : ℂ) * castMat hr (matPhi (R := ℂ) r k) j (j + δ)‖ ≤ ε_diag
  /-- Approximation bound for `diagPsi k` on `castDiags hr (psiDiags r k)`. -/
  psi_approx : ∀ (k : Fin r), ∀ δ ∈ castDiags hr (psiDiags r k), ∀ j : Fin (2 ^ m / 2),
    ‖embedInt (pow_ne_zero m two_ne_zero) (diags.diagPsi k δ) j -
      (P.Δ (ℓ + 2) : ℂ) * castMat hr (matPsi (R := ℂ) r k) j (j + δ)‖ ≤ ε_diag

/-- Canonical CKKS encoding of the four diagonal families via `CKKS.encode`. -/
noncomputable def encodeMatMulDiags {m r : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (ℓ : ℕ) (hr : r * r = 2 ^ m / 2) : MatMulDiags m r where
  diagSigma δ := encode hm (P.Δ (ℓ + 3)) fun j => castMat hr (matSigma (R := ℂ) r) j (j + δ)
  diagTau δ := encode hm (P.Δ (ℓ + 3)) fun j => castMat hr (matTau (R := ℂ) r) j (j + δ)
  diagPhi k δ := encode hm (P.Δ (ℓ + 2)) fun j => castMat hr (matPhi (R := ℂ) r k) j (j + δ)
  diagPsi k δ := encode hm (P.Δ (ℓ + 2)) fun j => castMat hr (matPsi (R := ℂ) r k) j (j + δ)

/-- `encodeMatMulDiags` satisfies `ValidMatMulDiags` with `ε_diag = 2 ^ m / 2`. -/
theorem validMatMulDiags_encodeMatMulDiags {m r : ℕ} (hm : 1 ≤ m) (P : LeveledParams m)
    (ℓ : ℕ) (hr : r * r = 2 ^ m / 2) :
    ValidMatMulDiags P ℓ hr (((2 ^ m : ℕ) : ℝ) / 2) (encodeMatMulDiags hm P ℓ hr) where
  sigma_approx _ _ j := norm_embedInt_encode_sub_le hm (P.Δ (ℓ + 3)) _ j
  tau_approx _ _ j := norm_embedInt_encode_sub_le hm (P.Δ (ℓ + 3)) _ j
  phi_approx _ _ _ j := norm_embedInt_encode_sub_le hm (P.Δ (ℓ + 2)) _ j
  psi_approx _ _ _ j := norm_embedInt_encode_sub_le hm (P.Δ (ℓ + 2)) _ j

/-- Depth-3 homomorphic CKKS matrix multiplication from level `ℓ + 3` down to level `ℓ`,
materializing intermediate ciphertexts via `RLWE.materializeCiphertext`:
1. `ℓ + 3 → ℓ + 2`: applies `matSigma` to `ct_A` and `matTau` to `ct_B` via
   `sparseDiagLinearRescale`.
2. `ℓ + 2 → ℓ + 1`: for each `k : Fin r`, applies `matPhi r k` and `matPsi r k` via
   `sparseDiagLinearRescale`.
3. `ℓ + 1 → ℓ`: multiplies and rescales each pair `(ct_Ak, ct_Bk)` using `keys.rlk` and sums
   over `k : Fin r`. -/
def ckksMatMul {m r : ℕ} (P : LeveledParams m) (ℓ : ℕ) (hr : r * r = 2 ^ m / 2)
    (keys : MatMulKeys P ℓ) (diags : MatMulDiags m r)
    (ct_A ct_B : Ciphertext (2 ^ m) (P.q (ℓ + 3))) : Ciphertext (2 ^ m) (P.q ℓ) :=
  let ct_A0 := materializeCiphertext (sparseDiagLinearRescale (P.q (ℓ + 3)) (P.q (ℓ + 2)) P.b
    (castDiags hr (sigmaDiags r)) keys.rotTop diags.diagSigma ct_A)
  let ct_B0 := materializeCiphertext (sparseDiagLinearRescale (P.q (ℓ + 3)) (P.q (ℓ + 2)) P.b
    (castDiags hr (tauDiags r)) keys.rotTop diags.diagTau ct_B)
  let prod (k : Fin r) : Ciphertext (2 ^ m) (P.q ℓ) :=
    let ct_Ak := materializeCiphertext (sparseDiagLinearRescale (P.q (ℓ + 2)) (P.q (ℓ + 1)) P.b
      (castDiags hr (phiDiags r k)) keys.rotMid (diags.diagPhi k) ct_A0)
    let ct_Bk := materializeCiphertext (sparseDiagLinearRescale (P.q (ℓ + 2)) (P.q (ℓ + 1)) P.b
      (castDiags hr (psiDiags r k)) keys.rotMid (diags.diagPsi k) ct_B0)
    materializeCiphertext (mulRescaleWith P ℓ keys.rlk ct_Ak ct_Bk)
  ⟨∑ k : Fin r, (prod k).mask, ∑ k : Fin r, (prod k).body⟩

/-- Closed-form worst-case canonical-embedding error bound for `ckksMatMul` at level `ℓ`, using
active diagonal count bounds `2 * r - 1`, `r`, `min r 2`, and `1` across the three levels. -/
@[expose] noncomputable def ckksMatMulErr {m : ℕ} (P : LeveledParams m) (ℓ r : ℕ)
    (M_A M_B E_A E_B ε_diag : ℝ) : ℝ :=
  let E_A0 := sparseDiagLinearRescaleErr m (P.q (ℓ + 3)) (P.q (ℓ + 2)) P.b (P.ksLen (ℓ + 3))
    P.kskBound P.secretBound (2 * r - 1) (P.Δ (ℓ + 3)) 1 M_A E_A ε_diag
  let E_B0 := sparseDiagLinearRescaleErr m (P.q (ℓ + 3)) (P.q (ℓ + 2)) P.b (P.ksLen (ℓ + 3))
    P.kskBound P.secretBound r (P.Δ (ℓ + 3)) 1 M_B E_B ε_diag
  let E_A1 := sparseDiagLinearRescaleErr m (P.q (ℓ + 2)) (P.q (ℓ + 1)) P.b (P.ksLen (ℓ + 2))
    P.kskBound P.secretBound (min r 2) (P.Δ (ℓ + 2)) 1 M_A E_A0 ε_diag
  let E_B1 := sparseDiagLinearRescaleErr m (P.q (ℓ + 2)) (P.q (ℓ + 1)) P.b (P.ksLen (ℓ + 2))
    P.kskBound P.secretBound 1 (P.Δ (ℓ + 2)) 1 M_B E_B0 ε_diag
  (r : ℝ) * mulRescaleErr P ℓ M_A M_B E_A1 E_B1

private theorem finCongr_add {a b : ℕ} (h : a = b) (x y : Fin a) :
    finCongr h (x + y) = finCongr h x + finCongr h y := by
  subst h
  rfl

private theorem sparseDiagLinearRescale_sel_phase_and_error_le {m r : ℕ}
    (P : LeveledParams m) (k : ℕ) (hr : r * r = 2 ^ m / 2)
    (s : Negacyclic ℤ (2 ^ m)) (hs : ∀ i : Fin (2 ^ m), |s.coeffs i| ≤ P.secretBound)
    (π : Fin (r * r) → Fin (r * r)) (S : Finset (Fin (r * r))) (c : ℕ) (hc : S.card ≤ c)
    (hzero : ∀ idx δ : Fin (r * r), δ ∉ S → rowSelectMatrix (R := ℂ) π idx (idx + δ) = 0)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) (P.q (k + 1)) (P.ksLen (k + 1)))
    (hrk : ∀ δ ∈ castDiags hr S, ∃ e : Fin (P.ksLen (k + 1)) → Negacyclic ℤ (2 ^ m),
      IsKSK P.b (castPoly (q := P.q (k + 1)) s)
        (galoisAutomorph (5 ^ δ.val) (Odd.pow odd_five) (castPoly (q := P.q (k + 1)) s))
        (rotPow δ) e ∧
      ∀ j i, |(e j).coeffs i| ≤ P.kskBound)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) {M_z E_in ε_diag : ℝ}
    (happrox : ∀ δ ∈ castDiags hr S, ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt δ) j -
        (P.Δ (k + 1) : ℂ) * castMat hr (rowSelectMatrix (R := ℂ) π) j (j + δ)‖ ≤ ε_diag)
    (hε : S.card < c → ∀ _ : Fin (2 ^ m / 2), 0 ≤ ε_diag)
    (ct : Ciphertext (2 ^ m) (P.q (k + 1))) (v : Negacyclic ℤ (2 ^ m)) (z : Fin (r * r) → ℂ)
    (hph : ct.phase (castPoly (q := P.q (k + 1)) s) = castPoly (q := P.q (k + 1)) v)
    (hM_z : ∀ idx : Fin (r * r), ‖z idx‖ ≤ M_z)
    (hE_in : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v j -
        (P.Δ (k + 1) : ℂ) * z ((finCongr hr).symm j)‖ ≤ E_in) :
    ∃ v' : Negacyclic ℤ (2 ^ m),
      (sparseDiagLinearRescale (P.q (k + 1)) (P.q k) P.b (castDiags hr S) rotPow diagPt ct).phase
        (castPoly (q := P.q k) s) = castPoly (q := P.q k) v' ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
          (P.Δ k : ℂ) * ((rowSelectMatrix (R := ℂ) π).mulVec z) ((finCongr hr).symm j)‖ ≤
          sparseDiagLinearRescaleErr m (P.q (k + 1)) (P.q k) P.b (P.ksLen (k + 1)) P.kskBound
            P.secretBound c (P.Δ (k + 1)) 1 M_z E_in ε_diag := by
  have hzero' : ∀ j δ : Fin (2 ^ m / 2), δ ∉ castDiags hr S →
      castMat hr (rowSelectMatrix (R := ℂ) π) j (j + δ) = 0 := fun j δ hδ => by
    have hnot : (finCongr hr).symm δ ∉ S := fun hm =>
      hδ (Finset.mem_map.mpr ⟨(finCongr hr).symm δ, hm, (finCongr hr).apply_symm_apply δ⟩)
    have hadd : (finCongr hr).symm (j + δ) = (finCongr hr).symm j + (finCongr hr).symm δ := by
      apply (finCongr hr).injective
      rw [finCongr_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simpa only [castMat, Matrix.reindex_apply, Matrix.submatrix_apply, hadd] using
      hzero ((finCongr hr).symm j) ((finCongr hr).symm δ) hnot
  have hrow' : ∀ j : Fin (2 ^ m / 2),
      ∑ i : Fin (2 ^ m / 2), ‖castMat hr (rowSelectMatrix (R := ℂ) π) j i‖ = 1 := fun j => by
    rw [← Equiv.sum_comp (finCongr hr)]
    simpa only [castMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] using
      rowSelectMatrix_row_l1_norm π ((finCongr hr).symm j)
  obtain ⟨v', hph', hE'⟩ := sparseDiagLinearRescale_phase_and_error_le P.b (P.ksLen (k + 1))
    P.kskBound P.secretBound (castDiags hr S) (fun _ => P.q_pos (k + 1))
    (fun _ => P.q_le_gadget (k + 1)) (fun _ => (P.Δ_pos (k + 1)).le) (fun _ => P.scale_step k) s
    (fun _ => hs) rotPow hrk diagPt (castMat hr (rowSelectMatrix (R := ℂ) π)) hzero' happrox
    ct v (z ∘ (finCongr hr).symm) (fun _ => hph) (fun _ j => hM_z ((finCongr hr).symm j))
    (fun _ => hE_in)
  refine ⟨v', hph', fun j => ?_⟩
  have hbound : ‖embedInt (pow_ne_zero m two_ne_zero) v' j -
      (P.Δ k : ℂ) * ((rowSelectMatrix (R := ℂ) π).mulVec z) ((finCongr hr).symm j)‖ ≤
      sparseDiagLinearRescaleErr m (P.q (k + 1)) (P.q k) P.b (P.ksLen (k + 1)) P.kskBound
        P.secretBound S.card (P.Δ (k + 1)) 1 M_z E_in ε_diag := by
    have hEj := hE' j
    rw [hrow' j, castMat, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm,
      Function.comp_apply, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at hEj
    simpa only [castDiags, Finset.card_map] using hEj
  rcases eq_or_lt_of_le hc with heq | hlt
  · rwa [← heq]
  · refine hbound.trans ?_
    have hε0 : 0 ≤ ε_diag := hε hlt j
    have hcard : (S.card : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hc
    have hnn : 0 ≤ P.Δ (k + 1) * M_z + E_in +
        ((2 ^ m : ℕ) : ℝ) * (P.ksLen (k + 1) : ℝ) * ((2 ^ m : ℕ) : ℝ) *
          ((2 ^ P.b - 1 : ℕ) : ℝ) * (P.kskBound : ℝ) :=
      add_nonneg (add_nonneg (mul_nonneg (P.Δ_pos (k + 1)).le
        ((norm_nonneg _).trans (hM_z ((finCongr hr).symm j))))
        ((norm_nonneg _).trans (hE_in j))) (by positivity)
    dsimp only [sparseDiagLinearRescaleErr, sparseDiagLinearErr]
    gcongr

/-- End-to-end phase identity and canonical-embedding error bound for `ckksMatMul`: given
level-`ℓ + 3` ciphertexts `ct_A, ct_B` approximating `matToVec A` and `matToVec B` within
`E_A, E_B` under entry bounds `M_A, M_B` (with input phase premises gated on `0 < r`), `ckksMatMul`
produces a level-`ℓ` ciphertext approximating `matToVec (A * B)` within
`ckksMatMulErr P ℓ r M_A M_B E_A E_B ε_diag`. -/
theorem ckksMatMul_phase_and_error_le {m r : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (hr : r * r = 2 ^ m / 2) (s : Negacyclic ℤ (2 ^ m))
    (keys : MatMulKeys P ℓ) (diags : MatMulDiags m r) {ε_diag M_A M_B E_A E_B : ℝ}
    (hkeys : ValidMatMulKeys P ℓ hr s keys) (hdiags : ValidMatMulDiags P ℓ hr ε_diag diags)
    (ct_A ct_B : Ciphertext (2 ^ m) (P.q (ℓ + 3))) (v_A v_B : Negacyclic ℤ (2 ^ m))
    (A B : Matrix (Fin r) (Fin r) ℂ)
    (hph_A : 0 < r → ct_A.phase (castPoly (q := P.q (ℓ + 3)) s) = castPoly (q := P.q (ℓ + 3)) v_A)
    (hph_B : 0 < r → ct_B.phase (castPoly (q := P.q (ℓ + 3)) s) = castPoly (q := P.q (ℓ + 3)) v_B)
    (hM_A : ∀ i j : Fin r, ‖A i j‖ ≤ M_A) (hM_B : ∀ i j : Fin r, ‖B i j‖ ≤ M_B)
    (hE_A : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_A j -
        (P.Δ (ℓ + 3) : ℂ) * matToVec A ((finCongr hr).symm j)‖ ≤ E_A)
    (hE_B : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_B j -
        (P.Δ (ℓ + 3) : ℂ) * matToVec B ((finCongr hr).symm j)‖ ≤ E_B) :
    ∃ v_C : Negacyclic ℤ (2 ^ m),
      (ckksMatMul P ℓ hr keys diags ct_A ct_B).phase (castPoly (q := P.q ℓ) s) =
        castPoly (q := P.q ℓ) v_C ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_C j -
          (P.Δ ℓ : ℂ) * matToVec (A * B) ((finCongr hr).symm j)‖ ≤
          ckksMatMulErr P ℓ r M_A M_B E_A E_B ε_diag := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact ⟨0, by simp [ckksMatMul, Ciphertext.phase], fun j => ((finCongr hr).symm j).elim0⟩
  · let ct_A0 := sparseDiagLinearRescale (P.q (ℓ + 3)) (P.q (ℓ + 2)) P.b
      (castDiags hr (sigmaDiags r)) keys.rotTop diags.diagSigma ct_A
    let ct_B0 := sparseDiagLinearRescale (P.q (ℓ + 3)) (P.q (ℓ + 2)) P.b
      (castDiags hr (tauDiags r)) keys.rotTop diags.diagTau ct_B
    obtain ⟨v_A0, hph_A0, hE_A0⟩ := sparseDiagLinearRescale_sel_phase_and_error_le P (ℓ + 2) hr s
      (hkeys.secret_le hr_pos) (sigmaPerm r) (sigmaDiags r) (2 * r - 1) (card_sigmaDiags r).le
      matSigma_diag_eq_zero keys.rotTop
      (fun δ h => hkeys.rotTop_valid δ
        (Finset.map_subset_map.mpr Finset.subset_union_left h))
      diags.diagSigma hdiags.sigma_approx
      (fun hlt _ => (lt_irrefl _ (card_sigmaDiags r ▸ hlt)).elim)
      ct_A v_A (matToVec A) (hph_A hr_pos) (fun _ => hM_A _ _) hE_A
    obtain ⟨v_B0, hph_B0, hE_B0⟩ := sparseDiagLinearRescale_sel_phase_and_error_le P (ℓ + 2) hr s
      (hkeys.secret_le hr_pos) (tauPerm r) (tauDiags r) r (card_tauDiags r).le
      matTau_diag_eq_zero keys.rotTop
      (fun δ h => hkeys.rotTop_valid δ
        (Finset.map_subset_map.mpr Finset.subset_union_right h))
      diags.diagTau hdiags.tau_approx (fun hlt _ => (lt_irrefl _ (card_tauDiags r ▸ hlt)).elim)
      ct_B v_B (matToVec B) (hph_B hr_pos) (fun _ => hM_B _ _) hE_B
    have hstep_k := fun k : Fin r =>
      haveI : NeZero (P.q (ℓ + 1)) := ⟨(P.q_pos (ℓ + 1)).ne'⟩
      let ⟨v_Ak, hph_Ak, hE_Ak⟩ := sparseDiagLinearRescale_sel_phase_and_error_le (M_z := M_A)
        P (ℓ + 1) hr s (hkeys.secret_le hr_pos) (phiPerm r k) (phiDiags r k) (min r 2)
        (card_phiDiags_le r k) (matPhi_diag_eq_zero k) keys.rotMid (fun δ h => hkeys.rotMid_valid δ
          (Finset.map_subset_map.mpr ((phiDiags_subset_sigmaDiags r k).trans
            Finset.subset_union_left) h))
        (diags.diagPhi k) (hdiags.phi_approx k) (fun _ j => (norm_nonneg _).trans
          (hdiags.psi_approx k _ (Finset.mem_map.mpr ⟨_, Finset.mem_singleton_self _, rfl⟩) j))
        ct_A0 v_A0 _ hph_A0
          (fun _ => by simpa [matSigma, matToVec, Matrix.vec] using hM_A _ _) hE_A0
      let ⟨v_Bk, hph_Bk, hE_Bk⟩ := sparseDiagLinearRescale_sel_phase_and_error_le
        (M_z := M_B) P (ℓ + 1) hr s (hkeys.secret_le hr_pos) (psiPerm r k) (psiDiags r k) 1
        (card_psiDiags r k).le
        (matPsi_diag_eq_zero k) keys.rotMid (fun δ h => hkeys.rotMid_valid δ
          (Finset.map_subset_map.mpr ((psiDiags_subset_tauDiags r k).trans
            Finset.subset_union_right) h))
        (diags.diagPsi k) (hdiags.psi_approx k)
        (fun hlt _ => (lt_irrefl _ (card_psiDiags r k ▸ hlt)).elim)
        ct_B0 v_B0 _ hph_B0 (fun _ => by simpa [matTau, matToVec, Matrix.vec] using hM_B _ _) hE_B0
      let ⟨e_rlk, hrlk, he_rlk⟩ := hkeys.rlk_valid hr_pos
      mulRescale_phase_and_error_le (pow_ne_zero m two_ne_zero) P.b (P.ksLen (ℓ + 1))
        P.kskBound P.secretBound (P.q_le_gadget (ℓ + 1)) (P.Δ_pos (ℓ + 1)) (P.scale_step ℓ) s
        (hkeys.secret_le hr_pos) keys.rlk e_rlk hrlk he_rlk _ _ v_Ak v_Bk _ _ hph_Ak hph_Bk
        (fun _ => by simpa [matPhi, matSigma, matToVec, Matrix.vec] using hM_A _ _)
        (fun _ => by simpa [matPsi, matTau, matToVec, Matrix.vec] using hM_B _ _) hE_Ak hE_Bk
    choose v_k hv_ph hv_E using hstep_k
    refine ⟨∑ k : Fin r, v_k k, ?_, fun j => ?_⟩
    · simp only [Ciphertext.phase, ckksMatMul, materializeCiphertext_eq, Finset.sum_mul,
        ← Finset.sum_sub_distrib, map_sum]
      exact Finset.sum_congr rfl fun k _ => hv_ph k
    · rw [← congrFun (diagMatMul_eq_mul A B) ((finCongr hr).symm j), Finset.sum_apply, map_sum,
        Finset.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hv_E k j).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl))

/-- End-to-end approximate decryption error bound for `ckksMatMul`: under the level-`ℓ` no-wrap
inequality `P.Δ ℓ * (r * (M_A * M_B)) + ckksMatMulErr ... < P.q ℓ / 2` (with input phase and
no-wrap premises gated on `0 < r`), decrypting the output at slot `(i, j)` approximates
`(A * B) i j` within `ckksMatMulErr ... / P.Δ ℓ`. -/
theorem decrypt_ckksMatMul_error_le {m r : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (hr : r * r = 2 ^ m / 2) (s : Negacyclic ℤ (2 ^ m))
    (keys : MatMulKeys P ℓ) (diags : MatMulDiags m r) {ε_diag M_A M_B E_A E_B : ℝ}
    (hkeys : ValidMatMulKeys P ℓ hr s keys) (hdiags : ValidMatMulDiags P ℓ hr ε_diag diags)
    (ct_A ct_B : Ciphertext (2 ^ m) (P.q (ℓ + 3))) (v_A v_B : Negacyclic ℤ (2 ^ m))
    (A B : Matrix (Fin r) (Fin r) ℂ)
    (hph_A : 0 < r → ct_A.phase (castPoly (q := P.q (ℓ + 3)) s) = castPoly (q := P.q (ℓ + 3)) v_A)
    (hph_B : 0 < r → ct_B.phase (castPoly (q := P.q (ℓ + 3)) s) = castPoly (q := P.q (ℓ + 3)) v_B)
    (hM_A : ∀ i j : Fin r, ‖A i j‖ ≤ M_A) (hM_B : ∀ i j : Fin r, ‖B i j‖ ≤ M_B)
    (hE_A : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_A j -
        (P.Δ (ℓ + 3) : ℂ) * matToVec A ((finCongr hr).symm j)‖ ≤ E_A)
    (hE_B : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) v_B j -
        (P.Δ (ℓ + 3) : ℂ) * matToVec B ((finCongr hr).symm j)‖ ≤ E_B)
    (hnowrap : 0 < r → P.Δ ℓ * ((r : ℝ) * (M_A * M_B)) +
      ckksMatMulErr P ℓ r M_A M_B E_A E_B ε_diag < (P.q ℓ : ℝ) / 2)
    (i j : Fin r) :
    ‖decrypt (pow_ne_zero m two_ne_zero) (P.Δ ℓ) (castPoly (q := P.q ℓ) s)
        (ckksMatMul P ℓ hr keys diags ct_A ct_B) (finCongr hr (finProdFinEquiv (i, j))) -
      (A * B) i j‖ ≤
      ckksMatMulErr P ℓ r M_A M_B E_A E_B ε_diag / P.Δ ℓ := by
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (n := m) fun h0 => by
    subst h0
    have := Nat.mul_pos i.pos i.pos
    omega
  obtain ⟨v_C, hph_C, hE_C⟩ := ckksMatMul_phase_and_error_le P ℓ hr s keys diags hkeys hdiags
    ct_A ct_B v_A v_B A B hph_A hph_B hM_A hM_B hE_A hE_B
  have hM_AB : ∀ idx : Fin (2 ^ m / 2),
      ‖matToVec (A * B) ((finCongr hr).symm idx)‖ ≤ (r : ℝ) * (M_A * M_B) := fun idx => by
    obtain ⟨⟨i', j'⟩, heq⟩ := finProdFinEquiv.surjective ((finCongr hr).symm idx)
    rw [← heq, matToVec_finProdFinEquiv, Matrix.mul_apply]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ =>
      norm_mul_le_of_le (hM_A i' k) (hM_B k j')).trans_eq (by simp))
  simpa only [Equiv.symm_apply_apply, matToVec_finProdFinEquiv] using
    decrypt_approx_error_le (pow_ne_zero m two_ne_zero) (P.Δ_pos ℓ) (castPoly s) _ v_C
      (fun idx => matToVec (A * B) ((finCongr hr).symm idx)) hph_C
      (fun l => (abs_coeffs_int_le_of_approx hm (P.Δ_pos ℓ).le v_C _ hM_AB hE_C l).trans_lt
        (hnowrap i.pos))
      hE_C (finCongr hr (finProdFinEquiv (i, j)))

/-! ### 5. Non-Degenerate Instantiation Witnesses -/

private noncomputable def witMatMulParams (m : ℕ) : LeveledParams m where
  q k := 2 ^ (50 + 30 * k)
  q_pos _ := by positivity
  Δ _ := (2 : ℝ) ^ 30
  Δ_pos _ := by positivity
  scale_step ℓ := by
    have hq : ((2 ^ (50 + 30 * (ℓ + 1)) : ℕ) : ℝ) =
        ((2 ^ (50 + 30 * ℓ) : ℕ) : ℝ) * (2 : ℝ) ^ 30 := by
      rw [show 50 + 30 * (ℓ + 1) = (50 + 30 * ℓ) + 30 by omega, pow_add]
      push_cast
      norm_num
    rw [hq]
    field_simp [show ((2 ^ (50 + 30 * ℓ) : ℕ) : ℝ) ≠ 0 by positivity]
  b := 1
  ksLen k := 50 + 30 * k
  q_le_gadget k := by simp
  kskBound := 1
  secretBound := 1
  freshBound := 12

private theorem witMatMulParams_q_div (m ℓ : ℕ) :
    ((witMatMulParams m).q ℓ : ℝ) / ((witMatMulParams m).q (ℓ + 1) : ℝ) = 1 / (2 : ℝ) ^ 30 := by
  have h := (witMatMulParams m).scale_step ℓ
  dsimp only [witMatMulParams] at h ⊢
  field_simp at h ⊢
  linarith

private theorem witMatMul_nowrap {m r : ℕ} {M_A M_B E : ℝ}
    (hM : (r : ℝ) * (M_A * M_B) ≤ 10)
    (hE : E / (witMatMulParams m).Δ 0 < 1 / 1000) :
    (witMatMulParams m).Δ 0 * ((r : ℝ) * (M_A * M_B)) + E <
      ((witMatMulParams m).q 0 : ℝ) / 2 := by
  have hE_bd : E < (witMatMulParams m).Δ 0 := by
    have hpos : 0 < (witMatMulParams m).Δ 0 := (witMatMulParams m).Δ_pos 0
    nlinarith [(div_lt_iff₀ hpos).mp hE]
  simp only [witMatMulParams, Nat.cast_pow, Nat.cast_ofNat] at hE_bd ⊢
  norm_num at hE_bd ⊢
  nlinarith

private def witMatMulKeys {m : ℕ} (P : LeveledParams m) (ℓ : ℕ) (s : Negacyclic ℤ (2 ^ m))
    (a_ksk : (k : ℕ) → Negacyclic (ZMod (P.q k)) (2 ^ m)) (e_ksk : Negacyclic ℤ (2 ^ m)) :
    MatMulKeys P ℓ where
  rotTop k := kskEncrypt P.b (castPoly (q := P.q (ℓ + 3)) s)
    (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q (ℓ + 3)) s))
    (fun _ => a_ksk (ℓ + 3)) (fun _ => e_ksk)
  rotMid k := kskEncrypt P.b (castPoly (q := P.q (ℓ + 2)) s)
    (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) (castPoly (q := P.q (ℓ + 2)) s))
    (fun _ => a_ksk (ℓ + 2)) (fun _ => e_ksk)
  rlk := kskEncrypt P.b (castPoly (q := P.q (ℓ + 1)) s) ((castPoly (q := P.q (ℓ + 1)) s) ^ 2)
    (fun _ => a_ksk (ℓ + 1)) (fun _ => e_ksk)

private theorem validMatMulKeys_wit {m r : ℕ} (P : LeveledParams m) (ℓ : ℕ)
    (hr : r * r = 2 ^ m / 2) (s : Negacyclic ℤ (2 ^ m))
    (a_ksk : (k : ℕ) → Negacyclic (ZMod (P.q k)) (2 ^ m)) (e_ksk : Negacyclic ℤ (2 ^ m))
    (hs : ∀ i, |s.coeffs i| ≤ P.secretBound) (he : ∀ i, |e_ksk.coeffs i| ≤ P.kskBound) :
    ValidMatMulKeys P ℓ hr s (witMatMulKeys P ℓ s a_ksk e_ksk) where
  secret_le _ := hs
  rotTop_valid _ _ := ⟨fun _ => e_ksk, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩
  rotMid_valid _ _ := ⟨fun _ => e_ksk, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩
  rlk_valid _ := ⟨fun _ => e_ksk, isKSK_kskEncrypt _ _ _ _ _, fun _ => he⟩

-- Witness 1: full `2 × 2` non-commuting homomorphic `ckksMatMul` (`r = 2`, `m = 3`, `d = 8`) on
-- `A = [[1, 0], [1, -1]]`, `B = [[1, -1], [0, 1]]` (`AB = [[1, -1], [1, -2]]`, `BA₀₀ = 0`, where
-- every nonempty subset of skipped `{σ, τ, φ, ψ}` transforms changes the product), with nonzero
-- ternary secret, distinct nonzero masks and distinct nonzero errors, and nonzero KSK/RLK noise.
private example :
    let P := witMatMulParams 3
    let hr : 2 * 2 = 2 ^ 3 / 2 := rfl
    let A : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![1, -1]]
    let B : Matrix (Fin 2) (Fin 2) ℂ := ![![1, -1], ![0, 1]]
    let s : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs ![1, 0, -1, 1, 0, 1, -1, 0]
    let a_A : Negacyclic (ZMod (P.q 3)) (2 ^ 3) :=
      Negacyclic.ofCoeffs ![3, 5, 7, 11, 13, 17, 19, 23]
    let a_B : Negacyclic (ZMod (P.q 3)) (2 ^ 3) :=
      Negacyclic.ofCoeffs ![2, 4, 6, 8, 10, 12, 14, 16]
    let e_A : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs ![1, -1, 0, 1, 0, 0, -1, 0]
    let e_B : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs ![2, 0, -1, 0, 1, -2, 0, 1]
    let ct_A := encrypt (castPoly (q := P.q 3) s) a_A
      (encode (m := 3) (by decide) (P.Δ 3) (matToVec A ∘ (finCongr hr).symm)) e_A
    let ct_B := encrypt (castPoly (q := P.q 3) s) a_B
      (encode (m := 3) (by decide) (P.Δ 3) (matToVec B ∘ (finCongr hr).symm)) e_B
    let keys := witMatMulKeys P 0 s (fun _ => Negacyclic.ofCoeffs ![5, 3, 7, 2, 11, 13, 17, 19]) e_A
    let diags := encodeMatMulDiags (m := 3) (by decide) P 0 hr
    let E := ckksMatMulErr P 0 2 1 1 12 20 4
    A * B ≠ B * A ∧ E / P.Δ 0 < 1 / 1000 ∧
      ∀ i j : Fin 2, ‖decrypt (pow_ne_zero 3 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) s)
        (ckksMatMul P 0 hr keys diags ct_A ct_B) (finCongr hr (finProdFinEquiv (i, j))) -
        (A * B) i j‖ ≤ E / P.Δ 0 := by
  intro P hr A B s a_A a_B e_A e_B ct_A ct_B keys diags E
  have hnc : A * B ≠ B * A := by
    intro h
    have h00 : (A * B) 0 0 = (B * A) 0 0 := by rw [h]
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
    norm_num [A, B] at h00
  have hs : ∀ i : Fin (2 ^ 3), |s.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have heA : ∀ i : Fin (2 ^ 3), |e_A.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have heB : ∀ i : Fin (2 ^ 3), |e_B.coeffs i| ≤ (2 : ℕ) := fun i => by fin_cases i <;> decide
  have hMA : ∀ i j : Fin 2, ‖A i j‖ ≤ (1 : ℝ) := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hMB : ∀ i j : Fin 2, ‖B i j‖ ≤ (1 : ℝ) := fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [B]
  have hE_lt : E / P.Δ 0 < 1 / 1000 := by
    dsimp only [E, ckksMatMulErr, mulRescaleErr, rescaleNoise, sparseDiagLinearRescaleErr,
      sparseDiagLinearErr]
    rw [witMatMulParams_q_div 3 2, witMatMulParams_q_div 3 1, witMatMulParams_q_div 3 0]
    simp only [P, witMatMulParams]
    norm_num
  refine ⟨hnc, hE_lt, decrypt_ckksMatMul_error_le P 0 hr s keys diags
    (validMatMulKeys_wit P 0 hr s _ e_A hs heA)
    (by
      convert validMatMulDiags_encodeMatMulDiags (m := 3) (by decide) P 0 hr using 1
      norm_num)
    ct_A ct_B _ _ A B (fun _ => phase_encrypt _ _ _ _) (fun _ => phase_encrypt _ _ _ _) hMA hMB
    (fun j => (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 3) (by decide) (P.Δ 3) _ e_A
      (B := 1) (fun i => by exact_mod_cast heA i) j).trans (by norm_num))
    (fun j => (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 3) (by decide) (P.Δ 3) _ e_B
      (B := 2) (fun i => by exact_mod_cast heB i) j).trans (by norm_num))
    (fun _ => witMatMul_nowrap (by norm_num) hE_lt)⟩

-- Witness 2: scalar `r = 1`, `m = 1` boundary with nonzero secret, distinct nonzero masks and
-- errors, and nonzero KSK/RLK noise.
private example :
    let P := witMatMulParams 1
    let hr : 1 * 1 = 2 ^ 1 / 2 := rfl
    let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => 3
    let B : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => 2
    let s : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, -1]
    let a_A : Negacyclic (ZMod (P.q 3)) (2 ^ 1) := Negacyclic.ofCoeffs ![3, 5]
    let a_B : Negacyclic (ZMod (P.q 3)) (2 ^ 1) := Negacyclic.ofCoeffs ![7, 11]
    let e_A : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![1, 0]
    let e_B : Negacyclic ℤ (2 ^ 1) := Negacyclic.ofCoeffs ![0, -1]
    let ct_A := encrypt (castPoly (q := P.q 3) s) a_A
      (encode (m := 1) (by decide) (P.Δ 3) (matToVec A ∘ (finCongr hr).symm)) e_A
    let ct_B := encrypt (castPoly (q := P.q 3) s) a_B
      (encode (m := 1) (by decide) (P.Δ 3) (matToVec B ∘ (finCongr hr).symm)) e_B
    let keys := witMatMulKeys P 0 s (fun _ => Negacyclic.ofCoeffs ![5, 13]) e_A
    let diags := encodeMatMulDiags (m := 1) (by decide) P 0 hr
    let E := ckksMatMulErr P 0 1 3 2 3 3 1
    E / P.Δ 0 < 1 / 1000 ∧
      ∀ i j : Fin 1, ‖decrypt (pow_ne_zero 1 two_ne_zero) (P.Δ 0) (castPoly (q := P.q 0) s)
        (ckksMatMul P 0 hr keys diags ct_A ct_B) (finCongr hr (finProdFinEquiv (i, j))) -
        (A * B) i j‖ ≤ E / P.Δ 0 := by
  intro P hr A B s a_A a_B e_A e_B ct_A ct_B keys diags E
  have hs : ∀ i : Fin (2 ^ 1), |s.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have heA : ∀ i : Fin (2 ^ 1), |e_A.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have heB : ∀ i : Fin (2 ^ 1), |e_B.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hE_lt : E / P.Δ 0 < 1 / 1000 := by
    dsimp only [E, ckksMatMulErr, mulRescaleErr, rescaleNoise, sparseDiagLinearRescaleErr,
      sparseDiagLinearErr]
    rw [witMatMulParams_q_div 1 2, witMatMulParams_q_div 1 1, witMatMulParams_q_div 1 0]
    simp only [P, witMatMulParams]
    norm_num
  refine ⟨hE_lt, decrypt_ckksMatMul_error_le P 0 hr s keys diags
    (validMatMulKeys_wit P 0 hr s _ e_A hs heA)
    (by
      convert validMatMulDiags_encodeMatMulDiags (m := 1) (by decide) P 0 hr using 1
      norm_num)
    ct_A ct_B _ _ A B (fun _ => phase_encrypt _ _ _ _) (fun _ => phase_encrypt _ _ _ _)
    (fun _ _ => by simp [A]) (fun _ _ => by simp [B])
    (fun j => (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 1) (by decide) (P.Δ 3) _ e_A
      (B := 1) (fun i => by exact_mod_cast heA i) j).trans (by norm_num))
    (fun j => (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 1) (by decide) (P.Δ 3) _ e_B
      (B := 1) (fun i => by exact_mod_cast heB i) j).trans (by norm_num))
    (fun _ => witMatMul_nowrap (by norm_num) hE_lt)⟩

-- Witness 3: active-subset keys-only-on-`S` witness for `sparseDiagLinearRescale` on `phiDiags 2 1`
-- (`S = {1, 3} ⊂ Fin 4`, `S.card = 2 < 4`), replacing all off-`S` rotation keys and diagonals with
-- universally quantified arbitrary values `badKey`, `badDiag` and verifying the `S.card = 2` bound.
private example
    (badKey : Fin (2 ^ 3 / 2) → KeySwitchKey (2 ^ 3) ((witMatMulParams 3).q 2)
      ((witMatMulParams 3).ksLen 2))
    (badDiag : Fin (2 ^ 3 / 2) → Negacyclic ℤ (2 ^ 3)) :
    let P := witMatMulParams 3
    let hr : 2 * 2 = 2 ^ 3 / 2 := rfl
    let S := castDiags hr (phiDiags 2 ⟨1, by decide⟩)
    let M := castMat hr (matPhi (R := ℂ) 2 ⟨1, by decide⟩)
    let s : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs ![1, 0, -1, 1, 0, 1, -1, 0]
    let e : Negacyclic ℤ (2 ^ 3) := Negacyclic.ofCoeffs ![1, -1, 0, 1, 0, 0, -1, 0]
    let goodKeys := witMatMulKeys P 0 s
      (fun _ => Negacyclic.ofCoeffs ![5, 3, 7, 2, 11, 13, 17, 19]) e
    let goodDiags := (encodeMatMulDiags (m := 3) (by decide) P 0 hr).diagPhi ⟨1, by decide⟩
    let rotPow (k : Fin (2 ^ 3 / 2)) := if k ∈ S then goodKeys.rotMid k else badKey k
    let diagPt (k : Fin (2 ^ 3 / 2)) := if k ∈ S then goodDiags k else badDiag k
    let z : Fin (2 ^ 3 / 2) → ℂ := ![1, 0, 1, -1]
    let ct := encrypt (castPoly (q := P.q 2) s) (Negacyclic.ofCoeffs ![3, 5, 7, 11, 13, 17, 19, 23])
      (encode (m := 3) (by decide) (P.Δ 2) z) e
    S.card = 2 ∧ ∃ v' : Negacyclic ℤ (2 ^ 3),
      (sparseDiagLinearRescale (P.q 2) (P.q 1) P.b S rotPow diagPt ct).phase
          (castPoly (q := P.q 1) s) = castPoly (q := P.q 1) v' ∧
      ∀ j : Fin (2 ^ 3 / 2),
        ‖embedInt (pow_ne_zero 3 two_ne_zero) v' j - (P.Δ 1 : ℂ) * M.mulVec z j‖ ≤
        sparseDiagLinearRescaleErr 3 (P.q 2) (P.q 1) P.b (P.ksLen 2) P.kskBound P.secretBound 2
          (P.Δ 2) 1 1 12 4 := by
  intro P hr S M s e goodKeys goodDiags rotPow diagPt z ct
  have hs : ∀ i : Fin (2 ^ 3), |s.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have he : ∀ i : Fin (2 ^ 3), |e.coeffs i| ≤ (1 : ℕ) := fun i => by fin_cases i <;> decide
  have hcard : S.card = 2 := by
    simp only [S, castDiags, Finset.card_map, card_phiDiags]
    decide
  have hrow (j : Fin (2 ^ 3 / 2)) : ∑ i : Fin (2 ^ 3 / 2), ‖M j i‖ = 1 := by
    rw [← Equiv.sum_comp (finCongr hr) (fun i => ‖M j i‖)]
    simpa only [M, castMat, matPhi, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply] using rowSelectMatrix_row_l1_norm _ ((finCongr hr).symm j)
  refine ⟨hcard, ?_⟩
  simpa only [hcard, hrow] using sparseDiagLinearRescale_phase_and_error_le P.b (P.ksLen 2)
    P.kskBound P.secretBound S (fun _ => P.q_pos 2) (fun _ => P.q_le_gadget 2)
    (fun _ => (P.Δ_pos 2).le) (fun _ => P.scale_step 1) s (fun _ => hs) rotPow
    (fun k hk => ⟨fun _ => e,
      (by simpa [rotPow, hk, goodKeys, witMatMulKeys] using isKSK_kskEncrypt _ _ _ _ _),
      fun _ => he⟩)
    diagPt M (M_z := 1) (E_in := 12) (ε_diag := 4)
    (fun j δ hδ => by
      have hnot : (finCongr hr).symm δ ∉ phiDiags 2 ⟨1, by decide⟩ := fun hm =>
        hδ (Finset.mem_map.mpr ⟨_, hm, (finCongr hr).apply_symm_apply δ⟩)
      have hadd : (finCongr hr).symm (j + δ) = (finCongr hr).symm j + (finCongr hr).symm δ := by
        apply (finCongr hr).injective
        rw [finCongr_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simpa only [M, castMat, Matrix.reindex_apply, Matrix.submatrix_apply, hadd] using
        matPhi_diag_eq_zero ⟨1, by decide⟩ ((finCongr hr).symm j) ((finCongr hr).symm δ) hnot)
    (fun k hk j => by
      simpa only [diagPt, hk, ↓reduceIte, goodDiags, encodeMatMulDiags] using
        (norm_embedInt_encode_sub_le (m := 3) (by decide) (P.Δ 2) _ j).trans (by norm_num))
    ct _ z (fun _ => phase_encrypt _ _ _ _)
    (fun _ j => by fin_cases j <;> simp [z])
    (fun _ j => (norm_embedInt_encode_add_sub_le_of_coeff_le (m := 3) (by decide) (P.Δ 2) z e
      (B := 1) (fun i => by exact_mod_cast he i) j).trans (by norm_num))

end Cslib.Crypto.RLWE.CKKS
