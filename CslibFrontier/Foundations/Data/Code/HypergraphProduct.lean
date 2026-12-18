/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ParityCheck
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Equiv.Fin.Basic

import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
import CslibFrontier.Foundations.Combinatorics.Expander.BipartiteTanner
import CslibFrontier.Foundations.Combinatorics.Expander.Power
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Code.Varshamov
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tillich–Zémor hypergraph product and binary quantum LDPC parity-check family

Given two binary parity-check matrices `H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)` and
`H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)`, the **Tillich–Zémor hypergraph product**
[TillichZemor2014] produces a commuting binary CSS parity-check pair [CalderbankShor1996]
[Steane1996]
`H_X = [H₁ ⊗ I_{n₂} | I_{r₁} ⊗ H₂ᵀ]` (`Cslib.Code.hgpHX`) and
`H_Z = [I_{n₁} ⊗ H₂ | H₁ᵀ ⊗ I_{r₂}]` (`Cslib.Code.hgpHZ`) satisfying `H_X * H_Zᵀ = 0`
(`Cslib.Code.hgpHX_mul_hgpHZ_transpose`), together with `Fin`-indexed realizations
`Cslib.Code.hgpHXFin` and `Cslib.Code.hgpHZFin`.

Via a rank normal form over a field (`P * H * Q = rankDiag r n H.rank`), this module proves:
* the exact `𝔽₂` Künneth logical dimension formula ([TillichZemor2014], Proposition 14;
  `Cslib.Code.hgp_kunneth_finrank`, `Cslib.Code.hgpFin_kunneth_finrank`),
* Tillich–Zémor Theorem 15 on minimum X- and Z-logical weights ([TillichZemor2014], Theorem 15;
  `Cslib.Code.hgp_distZ`, `Cslib.Code.hgp_distX`, `Cslib.Code.hgpFin_distZ`,
  `Cslib.Code.hgpFin_distX`, and the full-row-rank self-product specializations
  `Cslib.Code.hgpFin_self_distZ`, `Cslib.Code.hgpFin_self_distX`), and
* a concrete `noncomputable` `O(1)`-LDPC `[[N, Θ(N), Θ(√N)]]` binary parity-check family
  (`Cslib.Code.tzHX`, `Cslib.Code.tzHZ`) obtained by taking the self-hypergraph product of
  full-row-rank bipartite Tanner codes [SipserSpielman1996] built from powered
  `RotationMap.arithmeticExpander` graphs [ReingoldVadhanWigderson2002] and a constant-size
  Gilbert–Varshamov local code [Varshamov1957; MacWilliamsSloane1977]. While
  `RotationMap.arithmeticExpander` is executable on `Fin m`, the `tz*` family definitions are
  `noncomputable` and use `Classical.choose` for the fixed walk power, port numbering, constant-size
  GV local check matrix, and per-`m` full-row-rank row extraction (no computability or runtime
  certificate is proved). For `m ≥ 1`, the dimension is at least `N / 18`
  (`Cslib.Code.tz_rate_lb`), and both the `X`- and `Z`-logical minimum weights lie between
  `√N / 4096` (`Cslib.Code.tz_distZ`, `Cslib.Code.tz_distX`, `Cslib.Code.tz_sqrt_le_distLB`) and
  `√N` (`Cslib.Code.tz_distZ_le_sqrt`, `Cslib.Code.tz_distX_le_sqrt`).

## Main definitions

* `Cslib.Code.hgpHX`, `Cslib.Code.hgpHZ`: block-indexed hypergraph product parity-check matrices.
* `Cslib.Code.hgpQubitEquiv`, `Cslib.Code.hgpHXFin`, `Cslib.Code.hgpHZFin`: `Fin`-indexed
  hypergraph product matrices.
* `Cslib.Code.tzDegree`, `Cslib.Code.tzBaseRank`, `Cslib.Code.tzNumQubits`,
  `Cslib.Code.tzNumChecksX`, `Cslib.Code.tzNumChecksZ`, `Cslib.Code.tzHX`, `Cslib.Code.tzHZ`,
  `Cslib.Code.tzDistLB`: concrete `noncomputable` `[[N, Θ(N), Θ(√N)]]` `O(1)`-LDPC CSS
  parity-check family.

## References

* [J.-P. Tillich, G. Zémor, *Quantum LDPC codes with positive rate and minimum distance
  proportional to the square root of the blocklength*][TillichZemor2014]
* [M. Sipser, D. A. Spielman, *Expander codes*][SipserSpielman1996]
* [R. R. Varshamov, *Estimate of the number of signals in error correcting codes*][Varshamov1957]
* [O. Reingold, S. Vadhan, A. Wigderson, *Entropy waves, the zig-zag graph product, and new
  constant-degree expanders*][ReingoldVadhanWigderson2002]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
* [A. R. Calderbank, P. W. Shor, *Good quantum error-correcting codes exist*][CalderbankShor1996]
* [A. M. Steane, *Multiple-particle interference and quantum error correction*][Steane1996]
-/

public section

namespace Cslib.Code

open Matrix Finset

/-! ### Helper lemmas for Hamming weight and equivalence reindexing -/

private theorem hammingNorm_comp_equiv {ι ι' α : Type*} [Fintype ι] [Fintype ι']
    [Zero α] [DecidableEq α] (e : ι' ≃ ι) (v : ι → α) :
    hammingNorm (v ∘ e) = hammingNorm v := by
  simp only [hammingNorm]
  refine Finset.card_bij (fun i _ => e i) (fun i hi => ?_) (fun _ _ _ _ h => e.injective h)
    (fun j hj => ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hj ⊢
    exact hj

/-! ### Section 1: Hypergraph product block matrices, CSS orthogonality, and LDPC weights -/

section BlockMatrices

variable {r₁ n₁ r₂ n₂ : ℕ}

/-- X-check matrix `H_X = [H₁ ⊗ I_{n₂} | I_{r₁} ⊗ H₂ᵀ]` of the Tillich–Zémor hypergraph product
[TillichZemor2014]. -/
@[expose]
def hgpHX (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    Matrix (Fin r₁ × Fin n₂) ((Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂)) (ZMod 2) :=
  Matrix.of fun (i₁, j₂') q =>
    match q with
    | .inl (j₁, j₂) => if j₂' = j₂ then H₁ i₁ j₁ else 0
    | .inr (i₁', i₂) => if i₁ = i₁' then H₂ i₂ j₂' else 0

/-- Z-check matrix `H_Z = [I_{n₁} ⊗ H₂ | H₁ᵀ ⊗ I_{r₂}]` of the Tillich–Zémor hypergraph product
[TillichZemor2014]. -/
@[expose]
def hgpHZ (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    Matrix (Fin n₁ × Fin r₂) ((Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂)) (ZMod 2) :=
  Matrix.of fun (j₁', i₂) q =>
    match q with
    | .inl (j₁, j₂) => if j₁' = j₁ then H₂ i₂ j₂ else 0
    | .inr (i₁, i₂') => if i₂ = i₂' then H₁ i₁ j₁' else 0

/-- Explicit `Fin`-reindexing of hypergraph product qubit coordinates. -/
@[expose]
def hgpQubitEquiv (r₁ n₁ r₂ n₂ : ℕ) :
    (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) ≃ Fin (n₁ * n₂ + r₁ * r₂) :=
  (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

/-- `Fin`-indexed X-check matrix of the Tillich–Zémor hypergraph product. -/
@[expose]
def hgpHXFin (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    Matrix (Fin (r₁ * n₂)) (Fin (n₁ * n₂ + r₁ * r₂)) (ZMod 2) :=
  (hgpHX H₁ H₂).submatrix finProdFinEquiv.symm (hgpQubitEquiv r₁ n₁ r₂ n₂).symm

/-- `Fin`-indexed Z-check matrix of the Tillich–Zémor hypergraph product. -/
@[expose]
def hgpHZFin (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    Matrix (Fin (n₁ * r₂)) (Fin (n₁ * n₂ + r₁ * r₂)) (ZMod 2) :=
  (hgpHZ H₁ H₂).submatrix finProdFinEquiv.symm (hgpQubitEquiv r₁ n₁ r₂ n₂).symm

/-- **CSS orthogonality** of the hypergraph product: `H_X * H_Zᵀ = 0` over `ZMod 2`. -/
theorem hgpHX_mul_hgpHZ_transpose (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    hgpHX H₁ H₂ * (hgpHZ H₁ H₂)ᵀ = 0 := by
  ext ⟨i₁, j₂'⟩ ⟨j₁', i₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, Fintype.sum_sum_type,
    Fintype.sum_prod_type, hgpHX, hgpHZ, Matrix.of_apply, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [mul_comm (H₂ i₂ j₂') (H₁ i₁ j₁')]
  exact CharTwo.add_eq_zero.mpr rfl

/-- **CSS orthogonality** of the `Fin`-indexed hypergraph product: `H_X * H_Zᵀ = 0`. -/
theorem hgpHXFin_mul_hgpHZFin_transpose (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    hgpHXFin H₁ H₂ * (hgpHZFin H₁ H₂)ᵀ = 0 := by
  ext i j
  simp only [hgpHXFin, hgpHZFin, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.zero_apply]
  rw [Fintype.sum_equiv (hgpQubitEquiv r₁ n₁ r₂ n₂).symm
    (fun q => hgpHX H₁ H₂ (finProdFinEquiv.symm i) ((hgpQubitEquiv r₁ n₁ r₂ n₂).symm q) *
      hgpHZ H₁ H₂ (finProdFinEquiv.symm j) ((hgpQubitEquiv r₁ n₁ r₂ n₂).symm q))
    (fun q => hgpHX H₁ H₂ (finProdFinEquiv.symm i) q *
      hgpHZ H₁ H₂ (finProdFinEquiv.symm j) q)
    (fun _ => rfl)]
  have h0 := congrFun (congrFun (hgpHX_mul_hgpHZ_transpose H₁ H₂) (finProdFinEquiv.symm i))
    (finProdFinEquiv.symm j)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] using h0

/-- Row weight of `hgpHX H₁ H₂` at `(i₁, j₂')` is
`hammingNorm (H₁ i₁) + hammingNorm (fun i₂ => H₂ i₂ j₂')`. -/
theorem hammingNorm_hgpHX_row (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) (i₁ : Fin r₁) (j₂' : Fin n₂) :
    hammingNorm (hgpHX H₁ H₂ (i₁, j₂')) =
      hammingNorm (H₁ i₁) + hammingNorm (fun i₂ => H₂ i₂ j₂') := by
  rw [hammingNorm_sum_type]
  congr 1
  · simp_rw [hammingNorm, Finset.card_filter]
    simp only [hgpHX, Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_eq_single j₂']
    · simp only [↓reduceIte]
    · intro j₂ _ hj₂
      simp only [Ne.symm hj₂, ↓reduceIte, ne_eq, not_true_eq_false]
    · intro h
      exact absurd (Finset.mem_univ j₂') h
  · simp_rw [hammingNorm, Finset.card_filter]
    simp only [hgpHX, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i₁]
    · simp only [↓reduceIte]
    · intro i₁' _ hi₁'
      refine Finset.sum_eq_zero fun i₂ _ => ?_
      simp only [Ne.symm hi₁', ↓reduceIte, ne_eq, not_true_eq_false]
    · intro h
      exact absurd (Finset.mem_univ i₁) h

/-- Row weight bound for `hgpHX H₁ H₂`: `≤ w₁r + w₂c`. -/
theorem hammingNorm_hgpHX_row_le (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) {w₁r w₂c : ℕ}
    (h₁ : ∀ i₁, hammingNorm (H₁ i₁) ≤ w₁r)
    (h₂ : ∀ j₂, hammingNorm (fun i₂ => H₂ i₂ j₂) ≤ w₂c) (i : Fin r₁ × Fin n₂) :
    hammingNorm (hgpHX H₁ H₂ i) ≤ w₁r + w₂c := by
  rcases i with ⟨i₁, j₂'⟩
  rw [hammingNorm_hgpHX_row]
  exact Nat.add_le_add (h₁ i₁) (h₂ j₂')

/-- Row weight of `hgpHZ H₁ H₂` at `(j₁', i₂)` is
`hammingNorm (H₂ i₂) + hammingNorm (fun i₁ => H₁ i₁ j₁')`. -/
theorem hammingNorm_hgpHZ_row (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) (j₁' : Fin n₁) (i₂ : Fin r₂) :
    hammingNorm (hgpHZ H₁ H₂ (j₁', i₂)) =
      hammingNorm (H₂ i₂) + hammingNorm (fun i₁ => H₁ i₁ j₁') := by
  rw [hammingNorm_sum_type]
  congr 1
  · simp_rw [hammingNorm, Finset.card_filter]
    simp only [hgpHZ, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j₁']
    · simp only [↓reduceIte]
    · intro j₁ _ hj₁
      refine Finset.sum_eq_zero fun j₂ _ => ?_
      simp only [Ne.symm hj₁, ↓reduceIte, ne_eq, not_true_eq_false]
    · intro h
      exact absurd (Finset.mem_univ j₁') h
  · simp_rw [hammingNorm, Finset.card_filter]
    simp only [hgpHZ, Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_eq_single i₂]
    · simp only [↓reduceIte]
    · intro i₂' _ hi₂'
      simp only [Ne.symm hi₂', ↓reduceIte, ne_eq, not_true_eq_false]
    · intro h
      exact absurd (Finset.mem_univ i₂) h

/-- Row weight bound for `hgpHZ H₁ H₂`: `≤ w₂r + w₁c`. -/
theorem hammingNorm_hgpHZ_row_le (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) {w₂r w₁c : ℕ}
    (h₂ : ∀ i₂, hammingNorm (H₂ i₂) ≤ w₂r)
    (h₁ : ∀ j₁, hammingNorm (fun i₁ => H₁ i₁ j₁) ≤ w₁c) (j : Fin n₁ × Fin r₂) :
    hammingNorm (hgpHZ H₁ H₂ j) ≤ w₂r + w₁c := by
  rcases j with ⟨j₁', i₂⟩
  rw [hammingNorm_hgpHZ_row]
  exact Nat.add_le_add (h₂ i₂) (h₁ j₁')

/-- Column weight bound for `hgpHX H₁ H₂`: `≤ max w₁c w₂r`. -/
theorem hammingNorm_hgpHX_col_le (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) {w₁c w₂r : ℕ}
    (h₁ : ∀ j₁, hammingNorm (fun i₁ => H₁ i₁ j₁) ≤ w₁c)
    (h₂ : ∀ i₂, hammingNorm (H₂ i₂) ≤ w₂r)
    (q : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂)) :
    hammingNorm (fun i => hgpHX H₁ H₂ i q) ≤ max w₁c w₂r := by
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁', i₂⟩
  · have heq : hammingNorm (fun i => hgpHX H₁ H₂ i (.inl (j₁, j₂))) =
        hammingNorm (fun i₁ => H₁ i₁ j₁) := by
      simp_rw [hammingNorm, Finset.card_filter]
      simp only [hgpHX, Matrix.of_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_eq_single j₂]
      · simp only [↓reduceIte]
      · intro j₂' _ hj₂'
        simp only [hj₂', ↓reduceIte, ne_eq, not_true_eq_false]
      · intro h
        exact absurd (Finset.mem_univ j₂) h
    rw [heq]
    exact (h₁ j₁).trans (le_max_left _ _)
  · have heq : hammingNorm (fun i => hgpHX H₁ H₂ i (.inr (i₁', i₂))) = hammingNorm (H₂ i₂) := by
      simp_rw [hammingNorm, Finset.card_filter]
      simp only [hgpHX, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i₁']
      · simp only [↓reduceIte]
      · intro i₁ _ hi₁
        refine Finset.sum_eq_zero fun j₂' _ => ?_
        simp only [hi₁, ↓reduceIte, ne_eq, not_true_eq_false]
      · intro h
        exact absurd (Finset.mem_univ i₁') h
    rw [heq]
    exact (h₂ i₂).trans (le_max_right _ _)

/-- Column weight bound for `hgpHZ H₁ H₂`: `≤ max w₂c w₁r`. -/
theorem hammingNorm_hgpHZ_col_le (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) {w₂c w₁r : ℕ}
    (h₂ : ∀ j₂, hammingNorm (fun i₂ => H₂ i₂ j₂) ≤ w₂c)
    (h₁ : ∀ i₁, hammingNorm (H₁ i₁) ≤ w₁r)
    (q : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂)) :
    hammingNorm (fun j => hgpHZ H₁ H₂ j q) ≤ max w₂c w₁r := by
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂'⟩
  · have heq : hammingNorm (fun j => hgpHZ H₁ H₂ j (.inl (j₁, j₂))) =
        hammingNorm (fun i₂ => H₂ i₂ j₂) := by
      simp_rw [hammingNorm, Finset.card_filter]
      simp only [hgpHZ, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j₁]
      · simp only [↓reduceIte]
      · intro j₁' _ hj₁'
        refine Finset.sum_eq_zero fun i₂ _ => ?_
        simp only [hj₁', ↓reduceIte, ne_eq, not_true_eq_false]
      · intro h
        exact absurd (Finset.mem_univ j₁) h
    rw [heq]
    exact (h₂ j₂).trans (le_max_left _ _)
  · have heq : hammingNorm (fun j => hgpHZ H₁ H₂ j (.inr (i₁, i₂'))) = hammingNorm (H₁ i₁) := by
      simp_rw [hammingNorm, Finset.card_filter]
      simp only [hgpHZ, Matrix.of_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j₁' _ => ?_
      rw [Finset.sum_eq_single i₂']
      · simp only [↓reduceIte]
      · intro i₂ _ hi₂
        simp only [hi₂, ↓reduceIte, ne_eq, not_true_eq_false]
      · intro h
        exact absurd (Finset.mem_univ i₂') h
    rw [heq]
    exact (h₁ i₁).trans (le_max_right _ _)

/-- Row weight bound for `hgpHXFin H₁ H₂`: `≤ w₁r + w₂c`. -/
theorem hammingNorm_hgpHXFin_row_le (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) {w₁r w₂c : ℕ}
    (h₁ : ∀ i₁, hammingNorm (H₁ i₁) ≤ w₁r)
    (h₂ : ∀ j₂, hammingNorm (fun i₂ => H₂ i₂ j₂) ≤ w₂c) (i : Fin (r₁ * n₂)) :
    hammingNorm (hgpHXFin H₁ H₂ i) ≤ w₁r + w₂c := by
  have heq : hgpHXFin H₁ H₂ i = hgpHX H₁ H₂ (finProdFinEquiv.symm i) ∘
      (hgpQubitEquiv r₁ n₁ r₂ n₂).symm := rfl
  rw [heq, hammingNorm_comp_equiv]
  exact hammingNorm_hgpHX_row_le H₁ H₂ h₁ h₂ _

/-- Row weight bound for `hgpHZFin H₁ H₂`: `≤ w₂r + w₁c`. -/
theorem hammingNorm_hgpHZFin_row_le (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) {w₂r w₁c : ℕ}
    (h₂ : ∀ i₂, hammingNorm (H₂ i₂) ≤ w₂r)
    (h₁ : ∀ j₁, hammingNorm (fun i₁ => H₁ i₁ j₁) ≤ w₁c) (j : Fin (n₁ * r₂)) :
    hammingNorm (hgpHZFin H₁ H₂ j) ≤ w₂r + w₁c := by
  have heq : hgpHZFin H₁ H₂ j = hgpHZ H₁ H₂ (finProdFinEquiv.symm j) ∘
      (hgpQubitEquiv r₁ n₁ r₂ n₂).symm := rfl
  rw [heq, hammingNorm_comp_equiv]
  exact hammingNorm_hgpHZ_row_le H₁ H₂ h₂ h₁ _

/-- Column weight bound for `hgpHXFin H₁ H₂`: `≤ max w₁c w₂r`. -/
theorem hammingNorm_hgpHXFin_col_le (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) {w₁c w₂r : ℕ}
    (h₁ : ∀ j₁, hammingNorm (fun i₁ => H₁ i₁ j₁) ≤ w₁c)
    (h₂ : ∀ i₂, hammingNorm (H₂ i₂) ≤ w₂r) (q : Fin (n₁ * n₂ + r₁ * r₂)) :
    hammingNorm (fun i => hgpHXFin H₁ H₂ i q) ≤ max w₁c w₂r := by
  have heq : (fun i => hgpHXFin H₁ H₂ i q) =
      (fun i => hgpHX H₁ H₂ i ((hgpQubitEquiv r₁ n₁ r₂ n₂).symm q)) ∘
        finProdFinEquiv.symm := rfl
  rw [heq, hammingNorm_comp_equiv]
  exact hammingNorm_hgpHX_col_le H₁ H₂ h₁ h₂ _

/-- Column weight bound for `hgpHZFin H₁ H₂`: `≤ max w₂c w₁r`. -/
theorem hammingNorm_hgpHZFin_col_le (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) {w₂c w₁r : ℕ}
    (h₂ : ∀ j₂, hammingNorm (fun i₂ => H₂ i₂ j₂) ≤ w₂c)
    (h₁ : ∀ i₁, hammingNorm (H₁ i₁) ≤ w₁r) (q : Fin (n₁ * n₂ + r₁ * r₂)) :
    hammingNorm (fun j => hgpHZFin H₁ H₂ j q) ≤ max w₂c w₁r := by
  have heq : (fun j => hgpHZFin H₁ H₂ j q) =
      (fun j => hgpHZ H₁ H₂ j ((hgpQubitEquiv r₁ n₁ r₂ n₂).symm q)) ∘
        finProdFinEquiv.symm := rfl
  rw [heq, hammingNorm_comp_equiv]
  exact hammingNorm_hgpHZ_col_le H₁ H₂ h₂ h₁ _

end BlockMatrices

/-! ### Section 2: Rank normal form, exact `𝔽₂` Künneth formula, and Tillich–Zémor Theorem 15 -/

section RankNormalForm

/-- Canonical rank-`k` normal-form matrix: `1` on diagonal entries `(i, i)` with `i < k`, and `0`
elsewhere. -/
private def rankDiag {R : Type*} [Zero R] [One R] (r n k : ℕ) : Matrix (Fin r) (Fin n) R :=
  Matrix.of fun i j => if i.val = j.val ∧ i.val < k then 1 else 0

private lemma sum_piSingle_sum_elim {F : Type*} [Field F] {ι α β γ : Type*} [DecidableEq ι]
    [Fintype α] [Fintype β] [AddCommMonoid γ] [Module F γ]
    (e : ι ≃ α ⊕ β) (f : α → γ) (g : β → γ) (x : α ⊕ β) :
    (∑ t' : α, Pi.single (M := fun _ => F) (e.symm x) (1 : F) (e.symm (.inl t')) • f t') +
      (∑ s' : β, Pi.single (M := fun _ => F) (e.symm x) (1 : F) (e.symm (.inr s')) • g s') =
      Sum.elim f g x := by
  have hsum : (∑ t' : α, Pi.single (M := fun _ => F) (e.symm x) (1 : F) (e.symm (.inl t')) • f t') +
      (∑ s' : β, Pi.single (M := fun _ => F) (e.symm x) (1 : F) (e.symm (.inr s')) • g s') =
      ∑ y : α ⊕ β, Pi.single (M := fun _ => F) (e.symm x) (1 : F) (e.symm y) • Sum.elim f g y := by
    simpa only [Sum.elim_inl, Sum.elim_inr] using
      (Fintype.sum_sum_type fun y : α ⊕ β =>
        Pi.single (M := fun _ => F) (e.symm x) (1 : F) (e.symm y) • Sum.elim f g y).symm
  rw [hsum, Finset.sum_eq_single x]
  · simp only [Pi.single_eq_same, one_smul]
  · intro y _ hy
    have hne : e.symm y ≠ e.symm x := fun h => hy (e.symm.injective h)
    simp only [Pi.single_eq_of_ne hne, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ x) h

private def sumBasisEndo {F : Type*} [Field F] {m k : ℕ} (e : Fin m ≃ Fin k ⊕ Fin (m - k))
    (u : Fin k → (Fin m → F)) (w : Fin (m - k) → (Fin m → F)) :
    (Fin m → F) →ₗ[F] (Fin m → F) where
  toFun y :=
    ∑ t : Fin k, y (e.symm (.inl t)) • u t + ∑ s : Fin (m - k), y (e.symm (.inr s)) • w s
  map_add' y₁ y₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c y := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add, Finset.smul_sum]

private theorem linIndep_subtype_coeffs_zero {F : Type*} [Field F] {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module F V] {S : Submodule F V} {b : Module.Basis ι F S}
    {c : ι → F} (h : ∑ i : ι, c i • (b i).val = 0) : ∀ i, c i = 0 := by
  have hsum : ∑ i : ι, c i • b i = 0 :=
    Subtype.ext (by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero] using h)
  exact Fintype.linearIndependent_iff.mp b.linearIndependent c hsum

private theorem sumBasisEndo_cod_injective {F : Type*} [Field F] {r k : ℕ}
    {U W : Submodule F (Fin r → F)} (hW : IsCompl U W)
    (e_r : Fin r ≃ Fin k ⊕ Fin (r - k))
    (b_im : Module.Basis (Fin k) F U) (b_W : Module.Basis (Fin (r - k)) F W) :
    Function.Injective (sumBasisEndo e_r (fun t => (b_im t).val) (fun s => (b_W s).val)) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  let u := ∑ t : Fin k, y (e_r.symm (.inl t)) • (b_im t).val
  let w := ∑ s : Fin (r - k), y (e_r.symm (.inr s)) • (b_W s).val
  have hu_mem : u ∈ U := Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (b_im t).property
  have hw_mem : w ∈ W := Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (b_W s).property
  have huw : u + w = 0 := hy
  have hu0 : u = 0 := by
    have hmem : u ∈ U ⊓ W := by
      refine ⟨hu_mem, ?_⟩
      rw [eq_neg_of_add_eq_zero_left huw]
      exact W.neg_mem hw_mem
    rw [hW.inf_eq_bot, Submodule.mem_bot] at hmem
    exact hmem
  have hw0 : w = 0 := by
    rw [hu0, zero_add] at huw
    exact huw
  have h_inl := linIndep_subtype_coeffs_zero (b := b_im) hu0
  have h_inr := linIndep_subtype_coeffs_zero (b := b_W) hw0
  funext i
  rw [(e_r.symm_apply_apply i).symm]
  rcases e_r i with t | s
  · exact h_inl t
  · exact h_inr s

private theorem sumBasisEndo_dom_injective {F : Type*} [Field F] {r n k : ℕ}
    (T : (Fin n → F) →ₗ[F] (Fin r → F)) (e_n : Fin n ≃ Fin k ⊕ Fin (n - k))
    (b_im : Module.Basis (Fin k) F (LinearMap.range T))
    (b_ker : Module.Basis (Fin (n - k)) F (LinearMap.ker T))
    (v : Fin k → (Fin n → F)) (hv : ∀ t, T (v t) = (b_im t).val) :
    Function.Injective (sumBasisEndo e_n v (fun s => (b_ker s).val)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hTx : T (sumBasisEndo e_n v (fun s => (b_ker s).val) x) = 0 := by rw [hx, map_zero]
  have hT_eq : T (sumBasisEndo e_n v (fun s => (b_ker s).val) x) =
      ∑ t : Fin k, x (e_n.symm (.inl t)) • (b_im t).val := by
    simp only [sumBasisEndo, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul, hv]
    have hker0 : ∑ s : Fin (n - k), x (e_n.symm (.inr s)) • T (b_ker s).val = 0 :=
      Finset.sum_eq_zero fun s _ => by
        rw [LinearMap.mem_ker.mp (b_ker s).property, smul_zero]
    rw [hker0, add_zero]
  have h_inl := linIndep_subtype_coeffs_zero (b := b_im) (hT_eq.symm.trans hTx)
  have hrest : ∑ s : Fin (n - k), x (e_n.symm (.inr s)) • (b_ker s).val = 0 := by
    have hv0 : ∑ t : Fin k, x (e_n.symm (.inl t)) • v t = 0 :=
      Finset.sum_eq_zero fun t _ => by rw [h_inl t, zero_smul]
    simpa only [sumBasisEndo, LinearMap.coe_mk, AddHom.coe_mk, hv0, zero_add] using hx
  have h_inr := linIndep_subtype_coeffs_zero (b := b_ker) hrest
  funext j
  rw [(e_n.symm_apply_apply j).symm]
  rcases e_n j with t | s
  · exact h_inl t
  · exact h_inr s

private theorem rankNormalForm_mul_eq {F : Type*} [Field F] {r n k : ℕ}
    (H : Matrix (Fin r) (Fin n) F)
    (e_r : Fin r ≃ Fin k ⊕ Fin (r - k)) (e_n : Fin n ≃ Fin k ⊕ Fin (n - k))
    (he_r_inl : ∀ t : Fin k, (e_r.symm (.inl t)).val = t.val)
    (he_n_inl : ∀ t : Fin k, (e_n.symm (.inl t)).val = t.val)
    (he_n_inr : ∀ s : Fin (n - k), (e_n.symm (.inr s)).val = k + s.val)
    {W : Submodule F (Fin r → F)}
    (b_im : Module.Basis (Fin k) F (LinearMap.range H.mulVecLin))
    (b_W : Module.Basis (Fin (r - k)) F W)
    (b_ker : Module.Basis (Fin (n - k)) F (LinearMap.ker H.mulVecLin))
    (v : Fin k → (Fin n → F)) (hv : ∀ t, H.mulVecLin (v t) = (b_im t).val)
    (E_cod : (Fin r → F) ≃ₗ[F] (Fin r → F)) (E_dom : (Fin n → F) ≃ₗ[F] (Fin n → F))
    (hE_cod : ∀ y, E_cod y = sumBasisEndo e_r (fun t => (b_im t).val) (fun s => (b_W s).val) y)
    (hE_dom : ∀ x, E_dom x = sumBasisEndo e_n v (fun s => (b_ker s).val) x) :
    H * LinearMap.toMatrix' E_dom.toLinearMap =
      LinearMap.toMatrix' E_cod.toLinearMap * rankDiag r n k := by
  let P' := LinearMap.toMatrix' E_cod.toLinearMap
  let Q := LinearMap.toMatrix' E_dom.toLinearMap
  suffices hcol : ∀ j : Fin n,
      (H * Q) *ᵥ Pi.single j (1 : F) = (P' * rankDiag r n k) *ᵥ Pi.single j (1 : F) by
    ext i j
    simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] using
      congrFun (hcol j) i
  intro j
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hQ_single : Q *ᵥ Pi.single j (1 : F) = E_dom (Pi.single j 1) :=
    LinearMap.toMatrix'_mulVec E_dom.toLinearMap (Pi.single j 1)
  have hP'_mulVec : ∀ y : Fin r → F, P' *ᵥ y = E_cod y :=
    LinearMap.toMatrix'_mulVec E_cod.toLinearMap
  rw [hQ_single, hP'_mulVec, hE_dom, hE_cod]
  have hj : j = e_n.symm (e_n j) := (e_n.symm_apply_apply j).symm
  rcases h_en : e_n j with t | s
  · rw [h_en] at hj
    have hdom_eq : sumBasisEndo e_n v (fun s => (b_ker s).val) (Pi.single j 1) = v t := by
      simpa only [sumBasisEndo, LinearMap.coe_mk, AddHom.coe_mk, hj, Sum.elim_inl] using
        sum_piSingle_sum_elim e_n v (fun s => (b_ker s).val) (.inl t)
    have hdiag_eq : rankDiag r n k *ᵥ Pi.single j (1 : F) = Pi.single (e_r.symm (.inl t)) 1 := by
      funext i
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
        rankDiag, Matrix.of_apply, hj, he_n_inl]
      by_cases hi : i = e_r.symm (.inl t)
      · subst hi
        simp only [he_r_inl, t.isLt, and_self, ↓reduceIte, Pi.single_eq_same]
      · have hval : i.val ≠ t.val := fun h => hi (Fin.ext (h.trans (he_r_inl t).symm))
        simp only [hval, false_and, ↓reduceIte, Pi.single_eq_of_ne hi]
    have hcod_eq : sumBasisEndo e_r (fun t' => (b_im t').val) (fun s' => (b_W s').val)
        (Pi.single (e_r.symm (.inl t)) 1) = (b_im t).val := by
      simpa only [sumBasisEndo, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl] using
        sum_piSingle_sum_elim e_r (fun t' => (b_im t').val) (fun s' => (b_W s').val) (.inl t)
    rw [hdom_eq, hdiag_eq, hcod_eq]
    exact hv t
  · rw [h_en] at hj
    have hdom_eq :
        sumBasisEndo e_n v (fun s' => (b_ker s').val) (Pi.single j 1) = (b_ker s).val := by
      simpa only [sumBasisEndo, LinearMap.coe_mk, AddHom.coe_mk, hj, Sum.elim_inr] using
        sum_piSingle_sum_elim e_n v (fun s' => (b_ker s').val) (.inr s)
    have hdiag_eq : rankDiag r n k *ᵥ Pi.single j (1 : F) = 0 := by
      funext i
      simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
        rankDiag, Matrix.of_apply, hj, he_n_inr, Pi.zero_apply]
      split_ifs with h
      · omega
      · rfl
    rw [hdom_eq, hdiag_eq, map_zero]
    exact LinearMap.mem_ker.mp (b_ker s).property

/-- Every matrix `H : Matrix (Fin r) (Fin n) F` over a field `F` admits invertible matrices `P` and
`Q` such that `P * H * Q = rankDiag r n H.rank`. -/
private theorem exists_rank_normal_form {F : Type*} [Field F] {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) F) :
    ∃ (P P' : Matrix (Fin r) (Fin r) F) (Q Q' : Matrix (Fin n) (Fin n) F),
      P * P' = 1 ∧ P' * P = 1 ∧ Q * Q' = 1 ∧ Q' * Q = 1 ∧
      P * H * Q = rankDiag r n H.rank := by
  classical
  set k := H.rank
  have hk_r : k ≤ r := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_height H
  have hk_n : k ≤ n := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_width H
  let T : (Fin n → F) →ₗ[F] (Fin r → F) := H.mulVecLin
  have hfin_im : Module.finrank F (LinearMap.range T) = k := Matrix.finrank_range_mulVecLin H
  let b_im : Module.Basis (Fin k) F (LinearMap.range T) :=
    (Module.finBasis F (LinearMap.range T)).reindex (finCongr hfin_im)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range T)
  have hfin_W : Module.finrank F W = r - k := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range T) W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun, hfin_im] at h1
    omega
  let b_W : Module.Basis (Fin (r - k)) F W := (Module.finBasis F W).reindex (finCongr hfin_W)
  have hfin_ker : Module.finrank F (LinearMap.ker T) = n - k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    rw [Module.finrank_fin_fun, hfin_im] at h1
    omega
  let b_ker : Module.Basis (Fin (n - k)) F (LinearMap.ker T) :=
    (Module.finBasis F (LinearMap.ker T)).reindex (finCongr hfin_ker)
  choose v hv using fun t : Fin k => (b_im t).property
  let e_r : Fin r ≃ Fin k ⊕ Fin (r - k) :=
    (finCongr (by omega : r = k + (r - k))).trans finSumFinEquiv.symm
  let e_n : Fin n ≃ Fin k ⊕ Fin (n - k) :=
    (finCongr (by omega : n = k + (n - k))).trans finSumFinEquiv.symm
  let E_cod := LinearEquiv.ofInjectiveEndo _ (sumBasisEndo_cod_injective hW e_r b_im b_W)
  let E_dom := LinearEquiv.ofInjectiveEndo _ (sumBasisEndo_dom_injective T e_n b_im b_ker v hv)
  let P := LinearMap.toMatrix' E_cod.symm.toLinearMap
  let P' := LinearMap.toMatrix' E_cod.toLinearMap
  let Q := LinearMap.toMatrix' E_dom.toLinearMap
  let Q' := LinearMap.toMatrix' E_dom.symm.toLinearMap
  have hPP' : P * P' = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
  have hHQ : H * Q = P' * rankDiag r n k :=
    rankNormalForm_mul_eq H e_r e_n
      (fun t => by
        simp only [e_r, Equiv.symm_trans_apply, Equiv.symm_symm, finSumFinEquiv_apply_left,
          finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castAdd])
      (fun t => by
        simp only [e_n, Equiv.symm_trans_apply, Equiv.symm_symm, finSumFinEquiv_apply_left,
          finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castAdd])
      (fun s => by
        simp only [e_n, Equiv.symm_trans_apply, Equiv.symm_symm, finSumFinEquiv_apply_right,
          finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_natAdd])
      b_im b_W b_ker v hv E_cod E_dom (fun _ => rfl) (fun _ => rfl)
  refine ⟨P, P', Q, Q', hPP',
    by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id],
    by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id],
    by rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id], ?_⟩
  calc P * H * Q = P * (H * Q) := Matrix.mul_assoc P H Q
    _ = P * (P' * rankDiag r n k) := by rw [hHQ]
    _ = (P * P') * rankDiag r n k := (Matrix.mul_assoc P P' _).symm
    _ = rankDiag r n k := by rw [hPP', Matrix.one_mul]

end RankNormalForm

section HgpAlgebra

variable {r₁ n₁ r₂ n₂ : ℕ}

/-- Linear equivalence identifying qubit vectors of a hypergraph product with pairs of binary
matrices `(A, B)`. -/
private def hgpVecEquiv (r₁ n₁ r₂ n₂ : ℕ) :
    (((Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂)) → ZMod 2) ≃ₗ[ZMod 2]
      Matrix (Fin n₁) (Fin n₂) (ZMod 2) × Matrix (Fin r₁) (Fin r₂) (ZMod 2) where
  toFun v := (Matrix.of fun j₁ j₂ => v (.inl (j₁, j₂)), Matrix.of fun i₁ i₂ => v (.inr (i₁, i₂)))
  invFun p
    | .inl (j₁, j₂) => p.1 j₁ j₂
    | .inr (i₁, i₂) => p.2 i₁ i₂
  left_inv v := by
    funext q
    rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂⟩ <;> rfl
  right_inv p := by
    rcases p with ⟨A, B⟩
    ext i j <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear equivalence identifying vectors on `Fin a × Fin b` with `a × b` binary matrices. -/
private def hgpMatEquiv (a b : ℕ) :
    (Fin a × Fin b → ZMod 2) ≃ₗ[ZMod 2] Matrix (Fin a) (Fin b) (ZMod 2) where
  toFun v := Matrix.of fun i j => v (i, j)
  invFun M p := M p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private theorem hgpVecEquiv_apply_fst (v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2)
    (j₁ : Fin n₁) (j₂ : Fin n₂) :
    (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 j₁ j₂ = v (.inl (j₁, j₂)) := rfl

@[simp]
private theorem hgpVecEquiv_apply_snd (v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2)
    (i₁ : Fin r₁) (i₂ : Fin r₂) :
    (hgpVecEquiv r₁ n₁ r₂ n₂ v).2 i₁ i₂ = v (.inr (i₁, i₂)) := rfl

@[simp]
private theorem hgpVecEquiv_symm_inl (A : Matrix (Fin n₁) (Fin n₂) (ZMod 2))
    (B : Matrix (Fin r₁) (Fin r₂) (ZMod 2)) (j₁ : Fin n₁) (j₂ : Fin n₂) :
    (hgpVecEquiv r₁ n₁ r₂ n₂).symm (A, B) (.inl (j₁, j₂)) = A j₁ j₂ := rfl

@[simp]
private theorem hgpVecEquiv_symm_inr (A : Matrix (Fin n₁) (Fin n₂) (ZMod 2))
    (B : Matrix (Fin r₁) (Fin r₂) (ZMod 2)) (i₁ : Fin r₁) (i₂ : Fin r₂) :
    (hgpVecEquiv r₁ n₁ r₂ n₂).symm (A, B) (.inr (i₁, i₂)) = B i₁ i₂ := rfl

@[simp]
private theorem hgpMatEquiv_apply {a b : ℕ} (v : Fin a × Fin b → ZMod 2) (i : Fin a) (j : Fin b) :
    hgpMatEquiv a b v i j = v (i, j) := rfl

@[simp]
private theorem hgpMatEquiv_symm_apply {a b : ℕ} (M : Matrix (Fin a) (Fin b) (ZMod 2))
    (p : Fin a × Fin b) :
    (hgpMatEquiv a b).symm M p = M p.1 p.2 := rfl

/-- Matrix-pair formula for `hgpHZ H₁ H₂ *ᵥ (A, B) = A * H₂ᵀ + H₁ᵀ * B`. -/
private theorem hgpHZ_mulVec_symm (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (A : Matrix (Fin n₁) (Fin n₂) (ZMod 2)) (B : Matrix (Fin r₁) (Fin r₂) (ZMod 2)) :
    hgpMatEquiv n₁ r₂ (hgpHZ H₁ H₂ *ᵥ (hgpVecEquiv r₁ n₁ r₂ n₂).symm (A, B)) =
      A * H₂ᵀ + H₁ᵀ * B := by
  ext j₁ i₂
  simp only [hgpMatEquiv_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, hgpHZ, Matrix.of_apply, hgpVecEquiv_symm_inl, hgpVecEquiv_symm_inr,
    Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  congr 1
  · rw [Finset.sum_eq_single j₁]
    · refine Finset.sum_congr rfl fun j₂ _ => ?_
      simp only [↓reduceIte, mul_comm]
    · intro j₁' _ hj₁'
      refine Finset.sum_eq_zero fun j₂ _ => ?_
      simp only [Ne.symm hj₁', ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j₁) h
  · refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_eq_single i₂]
    · simp only [↓reduceIte]
    · intro i₂' _ hi₂'
      simp only [Ne.symm hi₂', ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i₂) h

/-- Matrix-pair formula for `(hgpHX H₁ H₂)ᵀ *ᵥ C = (H₁ᵀ * C, C * H₂ᵀ)`. -/
private theorem hgpHX_transpose_mulVec_symm (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) (C : Matrix (Fin r₁) (Fin n₂) (ZMod 2)) :
    hgpVecEquiv r₁ n₁ r₂ n₂ ((hgpHX H₁ H₂)ᵀ *ᵥ (hgpMatEquiv r₁ n₂).symm C) =
      (H₁ᵀ * C, C * H₂ᵀ) := by
  apply Prod.ext
  · ext j₁ j₂
    simp only [hgpVecEquiv_apply_fst, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.transpose_apply, hgpHX, Matrix.of_apply, hgpMatEquiv_symm_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_eq_single j₂]
    · simp only [↓reduceIte]
    · intro j₂' _ hj₂'
      simp only [hj₂', ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j₂) h
  · ext i₁ i₂
    simp only [hgpVecEquiv_apply_snd, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.transpose_apply, hgpHX, Matrix.of_apply, hgpMatEquiv_symm_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single i₁]
    · refine Finset.sum_congr rfl fun j₂' _ => ?_
      simp only [↓reduceIte, mul_comm]
    · intro i₁' _ hi₁'
      refine Finset.sum_eq_zero fun j₂' _ => ?_
      simp only [hi₁', ↓reduceIte, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i₁) h

/-- Characterization of `parityCheckCode (hgpHZ H₁ H₂)` in matrix-pair coordinates. -/
private theorem mem_parityCheckCode_hgpHZ_iff (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2) :
    v ∈ parityCheckCode (hgpHZ H₁ H₂) ↔
      (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * H₂ᵀ + H₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2 = 0 := by
  rw [mem_parityCheckCode, ← (hgpMatEquiv n₁ r₂).map_eq_zero_iff]
  conv_lhs => rw [← (hgpVecEquiv r₁ n₁ r₂ n₂).symm_apply_apply v]
  exact (hgpHZ_mulVec_symm H₁ H₂ _ _).congr_left

/-- Characterization of `LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin` in matrix-pair coordinates. -/
private theorem mem_range_hgpHX_transpose_iff (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2) :
    v ∈ LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin ↔
      ∃ C : Matrix (Fin r₁) (Fin n₂) (ZMod 2),
        hgpVecEquiv r₁ n₁ r₂ n₂ v = (H₁ᵀ * C, C * H₂ᵀ) := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨hgpMatEquiv r₁ n₂ c, ?_⟩
    conv_lhs => rw [← (hgpMatEquiv r₁ n₂).symm_apply_apply c]
    exact hgpHX_transpose_mulVec_symm H₁ H₂ _
  · rintro ⟨C, hC⟩
    refine ⟨(hgpMatEquiv r₁ n₂).symm C, (hgpVecEquiv r₁ n₁ r₂ n₂).injective ?_⟩
    rw [hC]
    exact hgpHX_transpose_mulVec_symm H₁ H₂ C

private theorem rankDiag_transpose {R : Type*} [Zero R] [One R] (r n ρ : ℕ) :
    (rankDiag r n ρ : Matrix (Fin r) (Fin n) R)ᵀ = rankDiag n r ρ := by
  ext j i
  simp only [Matrix.transpose_apply, rankDiag, Matrix.of_apply]
  by_cases hij : i.val = j.val
  · simp [hij]
  · have hji : j.val ≠ i.val := fun h => hij h.symm
    simp [hij, hji]

private theorem rankDiag_transpose_mul_apply {r n m ρ : ℕ} (hρr : ρ ≤ r)
    (M : Matrix (Fin r) (Fin m) (ZMod 2)) (j : Fin n) (l : Fin m) :
    ((rankDiag r n ρ : Matrix (Fin r) (Fin n) (ZMod 2))ᵀ * M) j l =
      if h : j.val < ρ then M ⟨j.val, by omega⟩ l else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rankDiag, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin r)]
    · simp only [h, and_self, ↓reduceIte, one_mul]
    · intro i _ hi
      have hne : i.val ≠ j.val := fun hv => hi (Fin.ext hv)
      simp only [hne, false_and, ↓reduceIte, zero_mul]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : ¬ (i.val = j.val ∧ i.val < ρ) := fun ⟨hv, hl⟩ => h (hv ▸ hl)
    simp only [hnot, ↓reduceIte, zero_mul]

private theorem mul_rankDiag_transpose_apply {m r n ρ : ℕ} (hρn : ρ ≤ n)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (l : Fin m) (i : Fin r) :
    (M * (rankDiag r n ρ : Matrix (Fin r) (Fin n) (ZMod 2))ᵀ) l i =
      if h : i.val < ρ then M l ⟨i.val, by omega⟩ else 0 := by
  have h1 : (M * (rankDiag r n ρ : Matrix (Fin r) (Fin n) (ZMod 2))ᵀ) l i =
      ((rankDiag n r ρ : Matrix (Fin n) (Fin r) (ZMod 2))ᵀ * Mᵀ) i l := by
    have htr : (M * (rankDiag r n ρ : Matrix (Fin r) (Fin n) (ZMod 2))ᵀ)ᵀ =
        (rankDiag n r ρ : Matrix (Fin n) (Fin r) (ZMod 2))ᵀ * Mᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, rankDiag_transpose]
    exact congrFun (congrFun htr i) l
  rw [h1, rankDiag_transpose_mul_apply hρn Mᵀ i l]
  split_ifs <;> rfl

private theorem mem_range_hgpHX_transpose_rankDiag_iff {ρ₁ ρ₂ : ℕ}
    (hρ₁r : ρ₁ ≤ r₁) (hρ₁n : ρ₁ ≤ n₁) (hρ₂r : ρ₂ ≤ r₂) (hρ₂n : ρ₂ ≤ n₂)
    (A' : Matrix (Fin n₁) (Fin n₂) (ZMod 2)) (B' : Matrix (Fin r₁) (Fin r₂) (ZMod 2))
    (hker : A' * (rankDiag r₂ n₂ ρ₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))ᵀ +
      (rankDiag r₁ n₁ ρ₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))ᵀ * B' = 0) :
    (∃ C' : Matrix (Fin r₁) (Fin n₂) (ZMod 2),
        A' = (rankDiag r₁ n₁ ρ₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))ᵀ * C' ∧
        B' = C' * (rankDiag r₂ n₂ ρ₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))ᵀ) ↔
      (∀ (j₁ : Fin n₁) (j₂ : Fin n₂), ρ₁ ≤ j₁.val → ρ₂ ≤ j₂.val → A' j₁ j₂ = 0) ∧
      (∀ (i₁ : Fin r₁) (i₂ : Fin r₂), ρ₁ ≤ i₁.val → ρ₂ ≤ i₂.val → B' i₁ i₂ = 0) := by
  constructor
  · rintro ⟨C', rfl, rfl⟩
    refine ⟨fun j₁ j₂ hj₁ _ => ?_, fun i₁ i₂ _ hi₂ => ?_⟩
    · rw [rankDiag_transpose_mul_apply hρ₁r]
      simp only [not_lt.mpr hj₁, ↓reduceDIte]
    · rw [mul_rankDiag_transpose_apply hρ₂n]
      simp only [not_lt.mpr hi₂, ↓reduceDIte]
  · rintro ⟨hA22, hB22⟩
    let C' : Matrix (Fin r₁) (Fin n₂) (ZMod 2) := Matrix.of fun i₁ j₂ =>
      if hi : i₁.val < ρ₁ then A' ⟨i₁.val, by omega⟩ j₂
      else if hj : j₂.val < ρ₂ then B' i₁ ⟨j₂.val, by omega⟩
      else 0
    have hker_pt : ∀ (j₁ : Fin n₁) (i₂ : Fin r₂),
        (if h : i₂.val < ρ₂ then A' j₁ ⟨i₂.val, by omega⟩ else 0) +
          (if h : j₁.val < ρ₁ then B' ⟨j₁.val, by omega⟩ i₂ else 0) = 0 := by
      intro j₁ i₂
      have h0 := congrFun (congrFun hker j₁) i₂
      simpa only [Matrix.add_apply, Matrix.zero_apply, mul_rankDiag_transpose_apply hρ₂n,
        rankDiag_transpose_mul_apply hρ₁r] using h0
    refine ⟨C', ?_, ?_⟩
    · ext j₁ j₂
      rw [rankDiag_transpose_mul_apply hρ₁r]
      split_ifs with hj₁
      · simp only [C', Matrix.of_apply, hj₁, ↓reduceDIte]
      · by_cases hj₂ : j₂.val < ρ₂
        · have h0 := hker_pt j₁ ⟨j₂.val, by omega⟩
          simp only [hj₂, hj₁, ↓reduceDIte, add_zero] at h0
          exact h0
        · exact hA22 j₁ j₂ (not_lt.mp hj₁) (not_lt.mp hj₂)
    · ext i₁ i₂
      rw [mul_rankDiag_transpose_apply hρ₂n]
      split_ifs with hi₂
      · simp only [C', Matrix.of_apply]
        split_ifs with hi₁
        · have h0 := hker_pt ⟨i₁.val, by omega⟩ i₂
          simp only [hi₂, hi₁, ↓reduceDIte, CharTwo.add_eq_zero] at h0
          exact h0.symm
        · rfl
      · by_cases hi₁ : i₁.val < ρ₁
        · have h0 := hker_pt ⟨i₁.val, by omega⟩ i₂
          simp only [hi₂, hi₁, ↓reduceDIte, zero_add] at h0
          exact h0
        · exact hB22 i₁ i₂ (not_lt.mp hi₁) (not_lt.mp hi₂)

private theorem range_transpose_le_parityCheckCode_of_mul_transpose_eq_zero
    {α β γ : Type*} [Fintype α] [Fintype γ]
    {HX : Matrix α γ (ZMod 2)} {HZ : Matrix β γ (ZMod 2)} (h : HX * HZᵀ = 0) :
    LinearMap.range HXᵀ.mulVecLin ≤ parityCheckCode HZ := by
  rintro v ⟨c, rfl⟩
  rw [mem_parityCheckCode]
  change HZ *ᵥ (HXᵀ *ᵥ c) = 0
  rw [Matrix.mulVec_mulVec]
  have h0 : HZ * HXᵀ = 0 := by
    have ht := congrArg Matrix.transpose h
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using ht
  rw [h0, Matrix.zero_mulVec]

/-- The X-check row space `range (hgpHX H₁ H₂)ᵀ.mulVecLin` is contained in
`parityCheckCode (hgpHZ H₁ H₂)`. -/
theorem range_hgpHX_transpose_le_parityCheckCode_hgpHZ
    (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin ≤ parityCheckCode (hgpHZ H₁ H₂) :=
  range_transpose_le_parityCheckCode_of_mul_transpose_eq_zero (hgpHX_mul_hgpHZ_transpose H₁ H₂)

/-- Non-truncation bound for the hypergraph product Künneth dimension:
`(hgpHX H₁ H₂).rank ≤ finrank (ZMod 2) (parityCheckCode (hgpHZ H₁ H₂))`. -/
theorem hgp_rank_le_finrank_parityCheckCode (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    (hgpHX H₁ H₂).rank ≤ Module.finrank (ZMod 2) (parityCheckCode (hgpHZ H₁ H₂)) := by
  rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin]
  exact Submodule.finrank_mono (range_hgpHX_transpose_le_parityCheckCode_hgpHZ H₁ H₂)

private theorem exists_rank_normal_form_transpose {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) (ZMod 2)) :
    ∃ (P P' : Matrix (Fin r) (Fin r) (ZMod 2)) (Q Q' : Matrix (Fin n) (Fin n) (ZMod 2)),
      P' * P = 1 ∧ Q * Q' = 1 ∧ P * H * Q = rankDiag r n H.rank ∧
      H.rank ≤ r ∧ H.rank ≤ n ∧
      P'ᵀ * Pᵀ = 1 ∧ Pᵀ * P'ᵀ = 1 ∧ Qᵀ * Q'ᵀ = 1 ∧ Q'ᵀ * Qᵀ = 1 ∧
      Hᵀ = Q'ᵀ * (rankDiag r n H.rank)ᵀ * P'ᵀ := by
  obtain ⟨P, P', Q, Q', hP, hP', hQ, hQ', hNF⟩ := exists_rank_normal_form H
  have hH_eq : H = P' * rankDiag r n H.rank * Q' := by
    calc H = (P' * P) * H * (Q * Q') := by rw [hP', hQ, Matrix.one_mul, Matrix.mul_one]
      _ = P' * (P * H * Q) * Q' := by simp only [Matrix.mul_assoc]
      _ = P' * rankDiag r n H.rank * Q' := by rw [hNF]
  exact ⟨P, P', Q, Q', hP', hQ, hNF,
    by simpa only [Fintype.card_fin] using Matrix.rank_le_card_height H,
    by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width H,
    by rw [← Matrix.transpose_mul, hP, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, hP', Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, hQ', Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, hQ, Matrix.transpose_one],
    by conv_lhs => rw [hH_eq]
       rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]⟩

private theorem matrix_conj_cancel {a b : ℕ} {U U' : Matrix (Fin a) (Fin a) (ZMod 2)}
    {V V' : Matrix (Fin b) (Fin b) (ZMod 2)} (hU : U * U' = 1) (hV : V * V' = 1)
    (M : Matrix (Fin a) (Fin b) (ZMod 2)) :
    U * (U' * M * V) * V' = M := by
  calc U * (U' * M * V) * V' = (U * U') * M * (V * V') := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]

private theorem hgp_nf_ker_iff {H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    {P₁' : Matrix (Fin r₁) (Fin r₁) (ZMod 2)} {Q₁ Q₁' : Matrix (Fin n₁) (Fin n₁) (ZMod 2)}
    {P₂ P₂' : Matrix (Fin r₂) (Fin r₂) (ZMod 2)} {Q₂' : Matrix (Fin n₂) (Fin n₂) (ZMod 2)}
    (hQ₁T : Q₁ᵀ * Q₁'ᵀ = 1) (hQ₁T' : Q₁'ᵀ * Q₁ᵀ = 1)
    (hP₂T' : P₂'ᵀ * P₂ᵀ = 1) (hP₂T : P₂ᵀ * P₂'ᵀ = 1)
    (hH₁T : H₁ᵀ = Q₁'ᵀ * (rankDiag r₁ n₁ H₁.rank : Matrix (Fin r₁) (Fin n₁) (ZMod 2))ᵀ * P₁'ᵀ)
    (hH₂T : H₂ᵀ = Q₂'ᵀ * (rankDiag r₂ n₂ H₂.rank : Matrix (Fin r₂) (Fin n₂) (ZMod 2))ᵀ * P₂'ᵀ)
    (v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2) :
    v ∈ parityCheckCode (hgpHZ H₁ H₂) ↔
      (Q₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * Q₂'ᵀ) *
          (rankDiag r₂ n₂ H₂.rank : Matrix (Fin r₂) (Fin n₂) (ZMod 2))ᵀ +
        (rankDiag r₁ n₁ H₁.rank : Matrix (Fin r₁) (Fin n₁) (ZMod 2))ᵀ *
          (P₁'ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2 * P₂ᵀ) = 0 := by
  have hconj : Q₁ᵀ * ((hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * H₂ᵀ + H₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2) *
      P₂ᵀ =
      (Q₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * Q₂'ᵀ) *
          (rankDiag r₂ n₂ H₂.rank : Matrix (Fin r₂) (Fin n₂) (ZMod 2))ᵀ +
        (rankDiag r₁ n₁ H₁.rank : Matrix (Fin r₁) (Fin n₁) (ZMod 2))ᵀ *
          (P₁'ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2 * P₂ᵀ) := by
    rw [Matrix.mul_add, Matrix.add_mul, hH₁T, hH₂T]
    congr 1
    · calc Q₁ᵀ * ((hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * (Q₂'ᵀ *
            (rankDiag r₂ n₂ H₂.rank : Matrix (Fin r₂) (Fin n₂) (ZMod 2))ᵀ * P₂'ᵀ)) * P₂ᵀ
          = (Q₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * Q₂'ᵀ) *
              (rankDiag r₂ n₂ H₂.rank : Matrix (Fin r₂) (Fin n₂) (ZMod 2))ᵀ * (P₂'ᵀ * P₂ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hP₂T', Matrix.mul_one]
    · calc Q₁ᵀ * (Q₁'ᵀ * (rankDiag r₁ n₁ H₁.rank : Matrix (Fin r₁) (Fin n₁) (ZMod 2))ᵀ * P₁'ᵀ *
            (hgpVecEquiv r₁ n₁ r₂ n₂ v).2) * P₂ᵀ
          = (Q₁ᵀ * Q₁'ᵀ) * ((rankDiag r₁ n₁ H₁.rank : Matrix (Fin r₁) (Fin n₁) (ZMod 2))ᵀ *
              (P₁'ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2 * P₂ᵀ)) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hQ₁T, Matrix.one_mul]
  rw [mem_parityCheckCode_hgpHZ_iff]
  constructor
  · intro h
    rw [← hconj, h, Matrix.mul_zero, Matrix.zero_mul]
  · intro h
    rw [← matrix_conj_cancel hQ₁T' hP₂T
      ((hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * H₂ᵀ + H₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2),
      hconj, h, Matrix.mul_zero, Matrix.zero_mul]

private theorem hgp_nf_range_iff {H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    {P₁ P₁' : Matrix (Fin r₁) (Fin r₁) (ZMod 2)} {Q₁ Q₁' : Matrix (Fin n₁) (Fin n₁) (ZMod 2)}
    {P₂ P₂' : Matrix (Fin r₂) (Fin r₂) (ZMod 2)} {Q₂ Q₂' : Matrix (Fin n₂) (Fin n₂) (ZMod 2)}
    (hP₁T : P₁'ᵀ * P₁ᵀ = 1) (hP₁T' : P₁ᵀ * P₁'ᵀ = 1)
    (hQ₁T : Q₁ᵀ * Q₁'ᵀ = 1) (hQ₁T' : Q₁'ᵀ * Q₁ᵀ = 1)
    (hP₂T' : P₂'ᵀ * P₂ᵀ = 1) (hP₂T : P₂ᵀ * P₂'ᵀ = 1)
    (hQ₂T : Q₂ᵀ * Q₂'ᵀ = 1) (hQ₂T' : Q₂'ᵀ * Q₂ᵀ = 1)
    (hH₁T : H₁ᵀ = Q₁'ᵀ * (rankDiag r₁ n₁ H₁.rank : Matrix (Fin r₁) (Fin n₁) (ZMod 2))ᵀ * P₁'ᵀ)
    (hH₂T : H₂ᵀ = Q₂'ᵀ * (rankDiag r₂ n₂ H₂.rank : Matrix (Fin r₂) (Fin n₂) (ZMod 2))ᵀ * P₂'ᵀ)
    (v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2) :
    (∃ C' : Matrix (Fin r₁) (Fin n₂) (ZMod 2),
        Q₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * Q₂'ᵀ =
          (rankDiag r₁ n₁ H₁.rank : Matrix (Fin r₁) (Fin n₁) (ZMod 2))ᵀ * C' ∧
        P₁'ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2 * P₂ᵀ =
          C' * (rankDiag r₂ n₂ H₂.rank : Matrix (Fin r₂) (Fin n₂) (ZMod 2))ᵀ) ↔
      v ∈ LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin := by
  rw [mem_range_hgpHX_transpose_iff]
  set A := (hgpVecEquiv r₁ n₁ r₂ n₂ v).1
  set B := (hgpVecEquiv r₁ n₁ r₂ n₂ v).2
  set D₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2) := rankDiag r₁ n₁ H₁.rank
  set D₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2) := rankDiag r₂ n₂ H₂.rank
  constructor
  · rintro ⟨C', hA', hB'⟩
    refine ⟨P₁ᵀ * C' * Q₂ᵀ, Prod.ext ?_ ?_⟩
    · calc A = Q₁'ᵀ * (Q₁ᵀ * A * Q₂'ᵀ) * Q₂ᵀ := (matrix_conj_cancel hQ₁T' hQ₂T' A).symm
        _ = Q₁'ᵀ * (D₁ᵀ * C') * Q₂ᵀ := by rw [hA']
        _ = (Q₁'ᵀ * D₁ᵀ * (P₁'ᵀ * P₁ᵀ)) * C' * Q₂ᵀ := by
          rw [hP₁T, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
        _ = H₁ᵀ * (P₁ᵀ * C' * Q₂ᵀ) := by
          rw [hH₁T]
          simp only [Matrix.mul_assoc]
    · calc B = P₁ᵀ * (P₁'ᵀ * B * P₂ᵀ) * P₂'ᵀ := (matrix_conj_cancel hP₁T' hP₂T B).symm
        _ = P₁ᵀ * (C' * D₂ᵀ) * P₂'ᵀ := by rw [hB']
        _ = P₁ᵀ * C' * ((Q₂ᵀ * Q₂'ᵀ) * D₂ᵀ * P₂'ᵀ) := by
          rw [hQ₂T, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
        _ = (P₁ᵀ * C' * Q₂ᵀ) * H₂ᵀ := by
          rw [hH₂T]
          simp only [Matrix.mul_assoc]
  · rintro ⟨C, hC⟩
    have hAC : A = H₁ᵀ * C := congrArg Prod.fst hC
    have hBC : B = C * H₂ᵀ := congrArg Prod.snd hC
    refine ⟨P₁'ᵀ * C * Q₂'ᵀ, ?_, ?_⟩
    · calc Q₁ᵀ * A * Q₂'ᵀ = Q₁ᵀ * (Q₁'ᵀ * D₁ᵀ * P₁'ᵀ * C) * Q₂'ᵀ := by rw [hAC, hH₁T]
        _ = (Q₁ᵀ * Q₁'ᵀ) * (D₁ᵀ * (P₁'ᵀ * C * Q₂'ᵀ)) := by simp only [Matrix.mul_assoc]
        _ = D₁ᵀ * (P₁'ᵀ * C * Q₂'ᵀ) := by rw [hQ₁T, Matrix.one_mul]
    · calc P₁'ᵀ * B * P₂ᵀ = P₁'ᵀ * (C * (Q₂'ᵀ * D₂ᵀ * P₂'ᵀ)) * P₂ᵀ := by rw [hBC, hH₂T]
        _ = (P₁'ᵀ * C * Q₂'ᵀ) * D₂ᵀ * (P₂'ᵀ * P₂ᵀ) := by simp only [Matrix.mul_assoc]
        _ = (P₁'ᵀ * C * Q₂'ᵀ) * D₂ᵀ := by rw [hP₂T', Matrix.mul_one]

private noncomputable def hgpKunnethProj (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (P₁' : Matrix (Fin r₁) (Fin r₁) (ZMod 2)) (Q₁ : Matrix (Fin n₁) (Fin n₁) (ZMod 2))
    (P₂ : Matrix (Fin r₂) (Fin r₂) (ZMod 2)) (Q₂' : Matrix (Fin n₂) (Fin n₂) (ZMod 2)) :
    parityCheckCode (hgpHZ H₁ H₂) →ₗ[ZMod 2]
      ((Fin (n₁ - H₁.rank) × Fin (n₂ - H₂.rank)) → ZMod 2) ×
        ((Fin (r₁ - H₁.rank) × Fin (r₂ - H₂.rank)) → ZMod 2) where
  toFun := fun ⟨v, _⟩ =>
    let p := hgpVecEquiv r₁ n₁ r₂ n₂ v
    let A' := Q₁ᵀ * p.1 * Q₂'ᵀ
    let B' := P₁'ᵀ * p.2 * P₂ᵀ
    (fun a => A' ⟨H₁.rank + a.1.val, by omega⟩ ⟨H₂.rank + a.2.val, by omega⟩,
     fun b => B' ⟨H₁.rank + b.1.val, by omega⟩ ⟨H₂.rank + b.2.val, by omega⟩)
  map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => by
    apply Prod.ext <;> funext x <;>
      simp only [map_add, Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul,
        Matrix.add_apply, Pi.add_apply]
  map_smul' := fun _ ⟨_, _⟩ => by
    apply Prod.ext <;> funext x <;>
      simp only [Submodule.coe_smul_of_tower, map_smul, Prod.smul_fst, Prod.smul_snd,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply]

private def padLowerBlock {m n ρ₁ ρ₂ : ℕ}
    (X : Fin (m - ρ₁) × Fin (n - ρ₂) → ZMod 2) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun i j =>
    if h : ρ₁ ≤ i.val ∧ ρ₂ ≤ j.val then X (⟨i.val - ρ₁, by omega⟩, ⟨j.val - ρ₂, by omega⟩) else 0

private theorem lowerBlock_eq_zero_iff {m n ρ₁ ρ₂ : ℕ} (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    (∀ a : Fin (m - ρ₁) × Fin (n - ρ₂),
        M ⟨ρ₁ + a.1.val, by omega⟩ ⟨ρ₂ + a.2.val, by omega⟩ = 0) ↔
      ∀ (i : Fin m) (j : Fin n), ρ₁ ≤ i.val → ρ₂ ≤ j.val → M i j = 0 := by
  constructor
  · intro h i j hi hj
    have h' := h (⟨i.val - ρ₁, by omega⟩, ⟨j.val - ρ₂, by omega⟩)
    have hi' : (⟨ρ₁ + (i.val - ρ₁), by omega⟩ : Fin m) = i := Fin.ext (Nat.add_sub_of_le hi)
    have hj' : (⟨ρ₂ + (j.val - ρ₂), by omega⟩ : Fin n) = j := Fin.ext (Nat.add_sub_of_le hj)
    simpa only [hi', hj'] using h'
  · intro h ⟨a, b⟩
    exact h ⟨ρ₁ + a.val, by omega⟩ ⟨ρ₂ + b.val, by omega⟩ (Nat.le_add_right _ _)
      (Nat.le_add_right _ _)

private theorem hgpKunnethProj_surjective {H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    {P₁ P₁' : Matrix (Fin r₁) (Fin r₁) (ZMod 2)} {Q₁ Q₁' : Matrix (Fin n₁) (Fin n₁) (ZMod 2)}
    {P₂ P₂' : Matrix (Fin r₂) (Fin r₂) (ZMod 2)} {Q₂ Q₂' : Matrix (Fin n₂) (Fin n₂) (ZMod 2)}
    (hρ₁r : H₁.rank ≤ r₁) (hρ₂n : H₂.rank ≤ n₂)
    (hP₁T : P₁'ᵀ * P₁ᵀ = 1) (hQ₁T : Q₁ᵀ * Q₁'ᵀ = 1) (hQ₁T' : Q₁'ᵀ * Q₁ᵀ = 1)
    (hP₂T' : P₂'ᵀ * P₂ᵀ = 1) (hP₂T : P₂ᵀ * P₂'ᵀ = 1) (hQ₂T : Q₂ᵀ * Q₂'ᵀ = 1)
    (hH₁T : H₁ᵀ = Q₁'ᵀ * (rankDiag r₁ n₁ H₁.rank)ᵀ * P₁'ᵀ)
    (hH₂T : H₂ᵀ = Q₂'ᵀ * (rankDiag r₂ n₂ H₂.rank)ᵀ * P₂'ᵀ) :
    Function.Surjective (hgpKunnethProj H₁ H₂ P₁' Q₁ P₂ Q₂') := by
  rintro ⟨X, Y⟩
  let A' : Matrix (Fin n₁) (Fin n₂) (ZMod 2) := padLowerBlock X
  let B' : Matrix (Fin r₁) (Fin r₂) (ZMod 2) := padLowerBlock Y
  let v := (hgpVecEquiv r₁ n₁ r₂ n₂).symm (Q₁'ᵀ * A' * Q₂ᵀ, P₁ᵀ * B' * P₂'ᵀ)
  have hA_back : Q₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * Q₂'ᵀ = A' := by
    simp only [v, LinearEquiv.apply_symm_apply]
    exact matrix_conj_cancel hQ₁T hQ₂T A'
  have hB_back : P₁'ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2 * P₂ᵀ = B' := by
    simp only [v, LinearEquiv.apply_symm_apply]
    exact matrix_conj_cancel hP₁T hP₂T' B'
  have hv_ker : v ∈ parityCheckCode (hgpHZ H₁ H₂) := by
    rw [hgp_nf_ker_iff hQ₁T hQ₁T' hP₂T' hP₂T hH₁T hH₂T, hA_back, hB_back]
    ext j₁ i₂
    rw [Matrix.add_apply, mul_rankDiag_transpose_apply hρ₂n, rankDiag_transpose_mul_apply hρ₁r,
      Matrix.zero_apply]
    have h1 : (if h : i₂.val < H₂.rank then A' j₁ ⟨i₂.val, by omega⟩ else 0) = 0 := by
      split_ifs with h
      · simp only [A', padLowerBlock, Matrix.of_apply]
        split_ifs with h'
        · omega
        · rfl
      · rfl
    have h2 : (if h : j₁.val < H₁.rank then B' ⟨j₁.val, by omega⟩ i₂ else 0) = 0 := by
      split_ifs with h
      · simp only [B', padLowerBlock, Matrix.of_apply]
        split_ifs with h'
        · omega
        · rfl
      · rfl
    rw [h1, h2, add_zero]
  refine ⟨⟨v, hv_ker⟩, Prod.ext ?_ ?_⟩
  · funext ⟨a, b⟩
    dsimp only [hgpKunnethProj, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hA_back]
    simp only [A', padLowerBlock, Matrix.of_apply, Nat.le_add_right, and_self, ↓reduceDIte,
      Nat.add_sub_cancel_left]
  · funext ⟨c, d⟩
    dsimp only [hgpKunnethProj, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hB_back]
    simp only [B', padLowerBlock, Matrix.of_apply, Nat.le_add_right, and_self, ↓reduceDIte,
      Nat.add_sub_cancel_left]

private theorem hgpKunnethProj_mem_ker_iff {H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    {P₁ P₁' : Matrix (Fin r₁) (Fin r₁) (ZMod 2)} {Q₁ Q₁' : Matrix (Fin n₁) (Fin n₁) (ZMod 2)}
    {P₂ P₂' : Matrix (Fin r₂) (Fin r₂) (ZMod 2)} {Q₂ Q₂' : Matrix (Fin n₂) (Fin n₂) (ZMod 2)}
    (hρ₁r : H₁.rank ≤ r₁) (hρ₁n : H₁.rank ≤ n₁) (hρ₂r : H₂.rank ≤ r₂) (hρ₂n : H₂.rank ≤ n₂)
    (hP₁T : P₁'ᵀ * P₁ᵀ = 1) (hP₁T' : P₁ᵀ * P₁'ᵀ = 1)
    (hQ₁T : Q₁ᵀ * Q₁'ᵀ = 1) (hQ₁T' : Q₁'ᵀ * Q₁ᵀ = 1)
    (hP₂T' : P₂'ᵀ * P₂ᵀ = 1) (hP₂T : P₂ᵀ * P₂'ᵀ = 1)
    (hQ₂T : Q₂ᵀ * Q₂'ᵀ = 1) (hQ₂T' : Q₂'ᵀ * Q₂ᵀ = 1)
    (hH₁T : H₁ᵀ = Q₁'ᵀ * (rankDiag r₁ n₁ H₁.rank)ᵀ * P₁'ᵀ)
    (hH₂T : H₂ᵀ = Q₂'ᵀ * (rankDiag r₂ n₂ H₂.rank)ᵀ * P₂'ᵀ)
    (x : parityCheckCode (hgpHZ H₁ H₂)) :
    x ∈ LinearMap.ker (hgpKunnethProj H₁ H₂ P₁' Q₁ P₂ Q₂') ↔
      x.val ∈ LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin := by
  rcases x with ⟨v, hv⟩
  set A' := Q₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * Q₂'ᵀ
  set B' := P₁'ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2 * P₂ᵀ
  have hker' := (hgp_nf_ker_iff hQ₁T hQ₁T' hP₂T' hP₂T hH₁T hH₂T v).mp hv
  have hπ0 : (⟨v, hv⟩ : parityCheckCode (hgpHZ H₁ H₂)) ∈
      LinearMap.ker (hgpKunnethProj H₁ H₂ P₁' Q₁ P₂ Q₂') ↔
      (∀ (j₁ : Fin n₁) (j₂ : Fin n₂), H₁.rank ≤ j₁.val → H₂.rank ≤ j₂.val → A' j₁ j₂ = 0) ∧
      (∀ (i₁ : Fin r₁) (i₂ : Fin r₂), H₁.rank ≤ i₁.val → H₂.rank ≤ i₂.val → B' i₁ i₂ = 0) := by
    rw [LinearMap.mem_ker, Prod.ext_iff, funext_iff, funext_iff]
    exact and_congr (lowerBlock_eq_zero_iff A') (lowerBlock_eq_zero_iff B')
  rw [hπ0, ← mem_range_hgpHX_transpose_rankDiag_iff hρ₁r hρ₁n hρ₂r hρ₂n A' B' hker',
    hgp_nf_range_iff hP₁T hP₁T' hQ₁T hQ₁T' hP₂T' hP₂T hQ₂T hQ₂T' hH₁T hH₂T v]

/-- **Exact `𝔽₂` Künneth logical dimension formula** for the Tillich–Zémor hypergraph product
([TillichZemor2014], Proposition 14):
`dim (ker H_Z) - rank H_X = k₁ k₂ + k₁ᵀ k₂ᵀ`. -/
theorem hgp_kunneth_finrank (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    Module.finrank (ZMod 2) (parityCheckCode (hgpHZ H₁ H₂)) - (hgpHX H₁ H₂).rank =
      Module.finrank (ZMod 2) (parityCheckCode H₁) *
        Module.finrank (ZMod 2) (parityCheckCode H₂) +
      Module.finrank (ZMod 2) (parityCheckCode H₁ᵀ) *
        Module.finrank (ZMod 2) (parityCheckCode H₂ᵀ) := by
  obtain ⟨P₁, P₁', Q₁, Q₁', _, _, _, hρ₁r, hρ₁n, hP₁T, hP₁T', hQ₁T, hQ₁T', hH₁T⟩ :=
    exists_rank_normal_form_transpose H₁
  obtain ⟨P₂, P₂', Q₂, Q₂', _, _, _, hρ₂r, hρ₂n, hP₂T', hP₂T, hQ₂T, hQ₂T', hH₂T⟩ :=
    exists_rank_normal_form_transpose H₂
  let π := hgpKunnethProj H₁ H₂ P₁' Q₁ P₂ Q₂'
  have hπ_surj := hgpKunnethProj_surjective hρ₁r hρ₂n hP₁T hQ₁T hQ₁T' hP₂T' hP₂T hQ₂T hH₁T hH₂T
  have hmem_ker := hgpKunnethProj_mem_ker_iff hρ₁r hρ₁n hρ₂r hρ₂n hP₁T hP₁T' hQ₁T hQ₁T'
    hP₂T' hP₂T hQ₂T hQ₂T' hH₁T hH₂T
  let eKer : LinearMap.ker π ≃ₗ[ZMod 2] LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin :=
    { toFun := fun ⟨x, hx⟩ => ⟨x.val, (hmem_ker x).mp hx⟩
      invFun := fun ⟨v, hv⟩ =>
        ⟨⟨v, range_hgpHX_transpose_le_parityCheckCode_hgpHZ H₁ H₂ hv⟩,
          (hmem_ker ⟨v, _⟩).mpr hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfin_ker_π : Module.finrank (ZMod 2) (LinearMap.ker π) = (hgpHX H₁ H₂).rank := by
    rw [eKer.finrank_eq, Matrix.finrank_range_mulVecLin]
    exact Matrix.rank_transpose (hgpHX H₁ H₂)
  have hfin_range_π : Module.finrank (ZMod 2) (LinearMap.range π) =
      (n₁ - H₁.rank) * (n₂ - H₂.rank) + (r₁ - H₁.rank) * (r₂ - H₂.rank) := by
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, Module.finrank_prod,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [hfin_range_π, hfin_ker_π] at hrn
  have hk₁ : Module.finrank (ZMod 2) (parityCheckCode H₁) = n₁ - H₁.rank := by
    have h := finrank_parityCheckCode_add_rank H₁
    rw [Fintype.card_fin] at h
    omega
  have hk₂ : Module.finrank (ZMod 2) (parityCheckCode H₂) = n₂ - H₂.rank := by
    have h := finrank_parityCheckCode_add_rank H₂
    rw [Fintype.card_fin] at h
    omega
  have hk₁T : Module.finrank (ZMod 2) (parityCheckCode H₁ᵀ) = r₁ - H₁.rank := by
    have h := finrank_parityCheckCode_add_rank H₁ᵀ
    rw [Fintype.card_fin, Matrix.rank_transpose] at h
    omega
  have hk₂T : Module.finrank (ZMod 2) (parityCheckCode H₂ᵀ) = r₂ - H₂.rank := by
    have h := finrank_parityCheckCode_add_rank H₂ᵀ
    rw [Fintype.card_fin, Matrix.rank_transpose] at h
    omega
  rw [hk₁, hk₂, hk₁T, hk₂T]
  omega

private theorem rankNormalForm_col_ker {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {P P' : Matrix (Fin r) (Fin r) (ZMod 2)} {Q : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hP' : P' * P = 1) (hNF : P * H * Q = rankDiag r n H.rank)
    {j : Fin n} (hj : H.rank ≤ j.val) :
    H *ᵥ (fun a => Q a j) = 0 := by
  have hPx : P *ᵥ (H *ᵥ fun a => Q a j) = 0 := by
    funext i
    have h1 : (P *ᵥ (H *ᵥ fun a => Q a j)) i = (P * H * Q) i j := by
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [h1, hNF]
    simp only [rankDiag, Matrix.of_apply, Pi.zero_apply]
    split_ifs with h
    · omega
    · rfl
  calc H *ᵥ (fun a => Q a j) = (P' * P) *ᵥ (H *ᵥ fun a => Q a j) := by rw [hP', Matrix.one_mulVec]
    _ = P' *ᵥ (P *ᵥ (H *ᵥ fun a => Q a j)) := by rw [← Matrix.mulVec_mulVec]
    _ = 0 := by rw [hPx, Matrix.mulVec_zero]

private theorem hgp_distZ_of_A22 {H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    {P₁ P₁' : Matrix (Fin r₁) (Fin r₁) (ZMod 2)} {Q₁ : Matrix (Fin n₁) (Fin n₁) (ZMod 2)}
    {Q₂' : Matrix (Fin n₂) (Fin n₂) (ZMod 2)}
    (hP₁' : P₁' * P₁ = 1) (hNF₁ : P₁ * H₁ * Q₁ = rankDiag r₁ n₁ H₁.rank)
    {v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2}
    (hkerAB_eq : (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * H₂ᵀ = H₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2)
    {j₁ : Fin n₁} {j₂ : Fin n₂} (hj₁ : H₁.rank ≤ j₁.val)
    (hne : (Q₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * Q₂'ᵀ) j₁ j₂ ≠ 0) :
    ∃ u ∈ parityCheckCode H₂, u ≠ 0 ∧ hammingNorm u ≤ hammingNorm v := by
  classical
  set A := (hgpVecEquiv r₁ n₁ r₂ n₂ v).1
  let x : Fin n₁ → ZMod 2 := fun a => Q₁ a j₁
  have hx_ker : H₁ *ᵥ x = 0 := rankNormalForm_col_ker hP₁' hNF₁ hj₁
  let u : Fin n₂ → ZMod 2 := x ᵥ* A
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hne
    have hA'_eq : (Q₁ᵀ * A * Q₂'ᵀ) j₁ j₂ = ∑ b : Fin n₂, u b * Q₂' j₂ b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, u, Matrix.vecMul, dotProduct, x]
    rw [hA'_eq, hu0]
    exact Finset.sum_eq_zero fun b _ => by simp only [Pi.zero_apply, zero_mul]
  have hu_mem : u ∈ parityCheckCode H₂ := by
    rw [mem_parityCheckCode]
    funext i₂
    have hstep : (H₂ *ᵥ u) i₂ = (x ᵥ* (A * H₂ᵀ)) i₂ := by
      simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, u, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hstep, hkerAB_eq, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose, hx_ker,
      Matrix.zero_vecMul]
  have hex : ∀ b : Fin n₂, u b ≠ 0 → ∃ a : Fin n₁, v (.inl (a, b)) ≠ 0 := by
    intro b hb
    by_contra hall
    push Not at hall
    apply hb
    change ∑ a : Fin n₁, x a * v (.inl (a, b)) = 0
    exact Finset.sum_eq_zero fun a _ => by rw [hall a, mul_zero]
  let f : Fin n₂ → (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) := fun b =>
    if hb : u b ≠ 0 then .inl (Classical.choose (hex b hb), b) else .inl (⟨0, by omega⟩, b)
  refine ⟨u, hu_mem, hu_ne, ?_⟩
  rw [hammingNorm, hammingNorm]
  refine Finset.card_le_card_of_injOn f (fun b hb => ?_) (fun b₁ hb₁ b₂ hb₂ hEq => ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    dsimp only [f]
    split_ifs
    exact Classical.choose_spec (hex b hb)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
    dsimp only [f] at hEq
    split_ifs at hEq
    exact congrArg Prod.snd (Sum.inl.inj hEq)

private theorem hgp_distZ_of_B22 {H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    {P₁' : Matrix (Fin r₁) (Fin r₁) (ZMod 2)}
    {P₂ : Matrix (Fin r₂) (Fin r₂) (ZMod 2)} {Q₂ Q₂' : Matrix (Fin n₂) (Fin n₂) (ZMod 2)}
    (hQ₂ : Q₂ * Q₂' = 1) (hNF₂ : P₂ * H₂ * Q₂ = rankDiag r₂ n₂ H₂.rank)
    {v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2}
    (hkerAB_eq : (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * H₂ᵀ = H₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2)
    {i₁ : Fin r₁} {i₂ : Fin r₂} (hi₂ : H₂.rank ≤ i₂.val)
    (hne : (P₁'ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2 * P₂ᵀ) i₁ i₂ ≠ 0) :
    ∃ w ∈ parityCheckCode H₁ᵀ, w ≠ 0 ∧ hammingNorm w ≤ hammingNorm v := by
  classical
  set B := (hgpVecEquiv r₁ n₁ r₂ n₂ v).2
  have hQ₂T : Q₂'ᵀ * Q₂ᵀ = 1 := by rw [← Matrix.transpose_mul, hQ₂, Matrix.transpose_one]
  have hNF₂T : Q₂ᵀ * H₂ᵀ * P₂ᵀ = rankDiag n₂ r₂ H₂ᵀ.rank := by
    rw [Matrix.rank_transpose, ← rankDiag_transpose, ← hNF₂, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.mul_assoc]
  have hy_ker : H₂ᵀ *ᵥ (fun b => P₂ i₂ b) = 0 :=
    rankNormalForm_col_ker hQ₂T hNF₂T (by simpa only [Matrix.rank_transpose] using hi₂)
  let y : Fin r₂ → ZMod 2 := fun b => P₂ i₂ b
  let w : Fin r₁ → ZMod 2 := B *ᵥ y
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hne
    have hB'_eq : (P₁'ᵀ * B * P₂ᵀ) i₁ i₂ = ∑ a : Fin r₁, P₁' a i₁ * w a := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, w, Matrix.mulVec, dotProduct, y,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hB'_eq, hw0]
    exact Finset.sum_eq_zero fun a _ => by simp only [Pi.zero_apply, mul_zero]
  have hw_mem : w ∈ parityCheckCode H₁ᵀ := by
    rw [mem_parityCheckCode]
    calc H₁ᵀ *ᵥ w = (H₁ᵀ * B) *ᵥ y := by rw [Matrix.mulVec_mulVec]
      _ = (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 *ᵥ (H₂ᵀ *ᵥ y) := by rw [← hkerAB_eq, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hy_ker, Matrix.mulVec_zero]
  have hex : ∀ a : Fin r₁, w a ≠ 0 → ∃ b : Fin r₂, v (.inr (a, b)) ≠ 0 := by
    intro a ha
    by_contra hall
    push Not at hall
    apply ha
    change ∑ b : Fin r₂, v (.inr (a, b)) * y b = 0
    exact Finset.sum_eq_zero fun b _ => by rw [hall b, zero_mul]
  let f : Fin r₁ → (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) := fun a =>
    if ha : w a ≠ 0 then .inr (a, Classical.choose (hex a ha)) else .inr (a, ⟨0, by omega⟩)
  refine ⟨w, hw_mem, hw_ne, ?_⟩
  rw [hammingNorm, hammingNorm]
  refine Finset.card_le_card_of_injOn f (fun a ha => ?_) (fun a₁ ha₁ a₂ ha₂ hEq => ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    dsimp only [f]
    split_ifs
    exact Classical.choose_spec (hex a ha)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    dsimp only [f] at hEq
    split_ifs at hEq
    exact congrArg Prod.fst (Sum.inr.inj hEq)

/-- **Tillich–Zémor Theorem 15 (`Z`-check / `X`-logical distance)** ([TillichZemor2014],
Theorem 15): every nontrivial `X`-type logical vector `v ∈ ker H_Z \ im H_Xᵀ` (commuting with all
`Z`-checks `H_Z`; denoted `distZ` by check-matrix subscript) has Hamming weight at least the weight
of some nonzero codeword in either `parityCheckCode H₂` or `parityCheckCode H₁ᵀ`. -/
theorem hgp_distZ (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    {v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2}
    (hv : v ∈ parityCheckCode (hgpHZ H₁ H₂))
    (hnt : v ∉ LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin) :
    (∃ u ∈ parityCheckCode H₂, u ≠ 0 ∧ hammingNorm u ≤ hammingNorm v) ∨
      (∃ w ∈ parityCheckCode H₁ᵀ, w ≠ 0 ∧ hammingNorm w ≤ hammingNorm v) := by
  obtain ⟨P₁, P₁', Q₁, Q₁', hP₁', _, hNF₁, hρ₁r, hρ₁n, hP₁T, hP₁T', hQ₁T, hQ₁T', hH₁T⟩ :=
    exists_rank_normal_form_transpose H₁
  obtain ⟨P₂, P₂', Q₂, Q₂', _, hQ₂, hNF₂, hρ₂r, hρ₂n, hP₂T', hP₂T, hQ₂T, hQ₂T', hH₂T⟩ :=
    exists_rank_normal_form_transpose H₂
  have hkerAB : (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * H₂ᵀ + H₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2 = 0 :=
    (mem_parityCheckCode_hgpHZ_iff H₁ H₂ v).mp hv
  have hkerAB_eq : (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * H₂ᵀ = H₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2 := by
    ext i j
    exact CharTwo.add_eq_zero.mp (congrFun (congrFun hkerAB i) j)
  have hker' := (hgp_nf_ker_iff hQ₁T hQ₁T' hP₂T' hP₂T hH₁T hH₂T v).mp hv
  have hnot_range' : ¬ (∃ C' : Matrix (Fin r₁) (Fin n₂) (ZMod 2),
      Q₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * Q₂'ᵀ = (rankDiag r₁ n₁ H₁.rank)ᵀ * C' ∧
      P₁'ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).2 * P₂ᵀ = C' * (rankDiag r₂ n₂ H₂.rank)ᵀ) := fun h =>
    hnt ((hgp_nf_range_iff hP₁T hP₁T' hQ₁T hQ₁T' hP₂T' hP₂T hQ₂T hQ₂T' hH₁T hH₂T v).mp h)
  rw [mem_range_hgpHX_transpose_rankDiag_iff hρ₁r hρ₁n hρ₂r hρ₂n _ _ hker'] at hnot_range'
  push Not at hnot_range'
  by_cases hA22 : ∃ (j₁ : Fin n₁) (j₂ : Fin n₂), H₁.rank ≤ j₁.val ∧ H₂.rank ≤ j₂.val ∧
      (Q₁ᵀ * (hgpVecEquiv r₁ n₁ r₂ n₂ v).1 * Q₂'ᵀ) j₁ j₂ ≠ 0
  · rcases hA22 with ⟨j₁, j₂, hj₁, _, hne⟩
    exact Or.inl (hgp_distZ_of_A22 hP₁' hNF₁ hkerAB_eq hj₁ hne)
  · push Not at hA22
    rcases hnot_range' hA22 with ⟨i₁, i₂, _, hi₂, hne⟩
    exact Or.inr (hgp_distZ_of_B22 hQ₂ hNF₂ hkerAB_eq hi₂ hne)

/-- Transport of `parityCheckCode` across row/column reindexing equivalences. -/
private theorem mem_parityCheckCode_submatrix_equiv {α β α' β' R : Type*}
    [Fintype β] [Fintype β'] [CommRing R] (M : Matrix α β R) (eR : α' ≃ α) (eC : β' ≃ β)
    (v : β' → R) :
    v ∈ parityCheckCode (M.submatrix eR eC) ↔ v ∘ eC.symm ∈ parityCheckCode M := by
  simp only [mem_parityCheckCode, funext_iff, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    Pi.zero_apply]
  constructor
  · intro h i
    have hi := h (eR.symm i)
    rw [Equiv.apply_symm_apply] at hi
    rw [← Fintype.sum_equiv eC (fun j => M i (eC j) * v j)
      (fun k => M i k * (v ∘ eC.symm) k) (fun j => by simp only [Function.comp_apply,
        Equiv.symm_apply_apply])]
    exact hi
  · intro h i'
    rw [Fintype.sum_equiv eC (fun j => M (eR i') (eC j) * v j)
      (fun k => M (eR i') k * (v ∘ eC.symm) k) (fun j => by simp only [Function.comp_apply,
        Equiv.symm_apply_apply])]
    exact h (eR i')

/-- Transport of `LinearMap.range Mᵀ.mulVecLin` across row/column reindexing equivalences. -/
private theorem mem_range_transpose_submatrix_equiv {α β α' β' R : Type*}
    [Fintype α] [Fintype α'] [CommRing R] (M : Matrix α β R) (eR : α' ≃ α) (eC : β' ≃ β)
    (v : β' → R) :
    v ∈ LinearMap.range (M.submatrix eR eC)ᵀ.mulVecLin ↔
      v ∘ eC.symm ∈ LinearMap.range Mᵀ.mulVecLin := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c ∘ eR.symm, funext fun j => ?_⟩
    simp only [mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.submatrix_apply, Function.comp_apply]
    rw [← Fintype.sum_equiv eR (fun i => M (eR i) j * c i)
      (fun k => M k j * c (eR.symm k)) (fun i => by simp only [Equiv.symm_apply_apply])]
    simp only [Equiv.apply_symm_apply]
  · rintro ⟨c, hc⟩
    refine ⟨c ∘ eR, funext fun j' => ?_⟩
    have hj := congrFun hc (eC j')
    simp only [mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.submatrix_apply, Function.comp_apply, Equiv.symm_apply_apply] at hj ⊢
    rw [Fintype.sum_equiv eR (fun i => M (eR i) (eC j') * c (eR i))
      (fun k => M k (eC j') * c k) (fun _ => rfl)]
    exact hj

/-- Qubit reindexing that swaps the two factors of a hypergraph product. -/
private def hgpSwapEquiv (r₁ n₁ r₂ n₂ : ℕ) :
    ((Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂)) ≃ ((Fin n₂ × Fin n₁) ⊕ (Fin r₂ × Fin r₁)) :=
  Equiv.sumCongr (Equiv.prodComm _ _) (Equiv.prodComm _ _)

private theorem hgpHX_eq_submatrix_hgpHZ (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    hgpHX H₁ H₂ =
      (hgpHZ H₂ H₁).submatrix (Equiv.prodComm _ _) (hgpSwapEquiv r₁ n₁ r₂ n₂) := by
  ext ⟨i₁, j₂'⟩ q
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁', i₂⟩ <;>
    simp only [hgpHX, hgpHZ, hgpSwapEquiv, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]

private theorem hgpHZ_eq_submatrix_hgpHX (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    hgpHZ H₁ H₂ =
      (hgpHX H₂ H₁).submatrix (Equiv.prodComm _ _) (hgpSwapEquiv r₁ n₁ r₂ n₂) := by
  ext ⟨j₁', i₂⟩ q
  rcases q with ⟨j₁, j₂⟩ | ⟨i₁, i₂'⟩ <;>
    simp only [hgpHX, hgpHZ, hgpSwapEquiv, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]

/-- **Tillich–Zémor Theorem 15 (`X`-check / `Z`-logical distance)** ([TillichZemor2014],
Theorem 15): every nontrivial `Z`-type logical vector `v ∈ ker H_X \ im H_Zᵀ` (commuting with all
`X`-checks `H_X`; denoted `distX` by check-matrix subscript) has Hamming weight at least the weight
of some nonzero codeword in either `parityCheckCode H₁` or `parityCheckCode H₂ᵀ`. -/
theorem hgp_distX (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    {v : (Fin n₁ × Fin n₂) ⊕ (Fin r₁ × Fin r₂) → ZMod 2}
    (hv : v ∈ parityCheckCode (hgpHX H₁ H₂))
    (hnt : v ∉ LinearMap.range (hgpHZ H₁ H₂)ᵀ.mulVecLin) :
    (∃ u ∈ parityCheckCode H₁, u ≠ 0 ∧ hammingNorm u ≤ hammingNorm v) ∨
      (∃ w ∈ parityCheckCode H₂ᵀ, w ≠ 0 ∧ hammingNorm w ≤ hammingNorm v) := by
  rw [hgpHX_eq_submatrix_hgpHZ, mem_parityCheckCode_submatrix_equiv] at hv
  rw [hgpHZ_eq_submatrix_hgpHX, mem_range_transpose_submatrix_equiv] at hnt
  have hres := hgp_distZ H₂ H₁ hv hnt
  simpa only [hammingNorm_comp_equiv] using hres

/-- Non-truncation bound for `Fin`-indexed hypergraph product Künneth dimension. -/
theorem hgpFin_rank_le_finrank_parityCheckCode (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    (hgpHXFin H₁ H₂).rank ≤ Module.finrank (ZMod 2) (parityCheckCode (hgpHZFin H₁ H₂)) := by
  rw [← Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin]
  exact Submodule.finrank_mono
    (range_transpose_le_parityCheckCode_of_mul_transpose_eq_zero
      (hgpHXFin_mul_hgpHZFin_transpose H₁ H₂))

/-- Exact `𝔽₂` Künneth logical dimension formula for the `Fin`-indexed hypergraph product
([TillichZemor2014], Proposition 14). -/
theorem hgpFin_kunneth_finrank (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    Module.finrank (ZMod 2) (parityCheckCode (hgpHZFin H₁ H₂)) - (hgpHXFin H₁ H₂).rank =
      Module.finrank (ZMod 2) (parityCheckCode H₁) *
        Module.finrank (ZMod 2) (parityCheckCode H₂) +
      Module.finrank (ZMod 2) (parityCheckCode H₁ᵀ) *
        Module.finrank (ZMod 2) (parityCheckCode H₂ᵀ) := by
  let eQ := hgpQubitEquiv r₁ n₁ r₂ n₂
  let eX : Fin r₁ × Fin n₂ ≃ Fin (r₁ * n₂) := finProdFinEquiv
  let eZ : Fin n₁ × Fin r₂ ≃ Fin (n₁ * r₂) := finProdFinEquiv
  have hker_eq : Module.finrank (ZMod 2) (parityCheckCode (hgpHZFin H₁ H₂)) =
      Module.finrank (ZMod 2) (parityCheckCode (hgpHZ H₁ H₂)) := by
    let e : parityCheckCode (hgpHZFin H₁ H₂) ≃ₗ[ZMod 2] parityCheckCode (hgpHZ H₁ H₂) :=
      { toFun := fun ⟨v, hv⟩ =>
          ⟨v ∘ eQ, (mem_parityCheckCode_submatrix_equiv (hgpHZ H₁ H₂) eZ.symm eQ.symm v).mp hv⟩
        invFun := fun ⟨w, hw⟩ =>
          ⟨w ∘ eQ.symm, (mem_parityCheckCode_submatrix_equiv (hgpHZ H₁ H₂) eZ.symm eQ.symm
            (w ∘ eQ.symm)).mpr (by simpa only [Equiv.symm_symm, Function.comp_assoc,
              Equiv.symm_comp_self, Function.comp_id] using hw)⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun i => by
          simp only [Function.comp_apply, Equiv.apply_symm_apply])
        right_inv := fun ⟨w, _⟩ => Subtype.ext (funext fun i => by
          simp only [Function.comp_apply, Equiv.symm_apply_apply])
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  have hrank_eq : (hgpHXFin H₁ H₂).rank = (hgpHX H₁ H₂).rank := by
    rw [← Matrix.rank_transpose (hgpHXFin H₁ H₂), ← Matrix.rank_transpose (hgpHX H₁ H₂),
      ← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
    let e : LinearMap.range (hgpHXFin H₁ H₂)ᵀ.mulVecLin ≃ₗ[ZMod 2]
        LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin :=
      { toFun := fun ⟨v, hv⟩ =>
          ⟨v ∘ eQ, (mem_range_transpose_submatrix_equiv (hgpHX H₁ H₂) eX.symm eQ.symm v).mp hv⟩
        invFun := fun ⟨w, hw⟩ =>
          ⟨w ∘ eQ.symm, (mem_range_transpose_submatrix_equiv (hgpHX H₁ H₂) eX.symm eQ.symm
            (w ∘ eQ.symm)).mpr (by simpa only [Equiv.symm_symm, Function.comp_assoc,
              Equiv.symm_comp_self, Function.comp_id] using hw)⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun i => by
          simp only [Function.comp_apply, Equiv.apply_symm_apply])
        right_inv := fun ⟨w, _⟩ => Subtype.ext (funext fun i => by
          simp only [Function.comp_apply, Equiv.symm_apply_apply])
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  rw [hker_eq, hrank_eq]
  exact hgp_kunneth_finrank H₁ H₂

/-- **Tillich–Zémor Theorem 15 (`Z`-check / `X`-logical distance, `Fin`-indexed)**
([TillichZemor2014], Theorem 15). -/
theorem hgpFin_distZ (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    {v : Fin (n₁ * n₂ + r₁ * r₂) → ZMod 2}
    (hv : v ∈ parityCheckCode (hgpHZFin H₁ H₂))
    (hnt : v ∉ LinearMap.range (hgpHXFin H₁ H₂)ᵀ.mulVecLin) :
    (∃ u ∈ parityCheckCode H₂, u ≠ 0 ∧ hammingNorm u ≤ hammingNorm v) ∨
      (∃ w ∈ parityCheckCode H₁ᵀ, w ≠ 0 ∧ hammingNorm w ≤ hammingNorm v) := by
  let eQ := hgpQubitEquiv r₁ n₁ r₂ n₂
  rw [hgpHZFin, mem_parityCheckCode_submatrix_equiv] at hv
  rw [hgpHXFin, mem_range_transpose_submatrix_equiv] at hnt
  have hres := hgp_distZ H₁ H₂ hv hnt
  simpa only [Equiv.symm_symm, hammingNorm_comp_equiv] using hres

/-- **Tillich–Zémor Theorem 15 (`X`-check / `Z`-logical distance, `Fin`-indexed)**
([TillichZemor2014], Theorem 15). -/
theorem hgpFin_distX (H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    {v : Fin (n₁ * n₂ + r₁ * r₂) → ZMod 2}
    (hv : v ∈ parityCheckCode (hgpHXFin H₁ H₂))
    (hnt : v ∉ LinearMap.range (hgpHZFin H₁ H₂)ᵀ.mulVecLin) :
    (∃ u ∈ parityCheckCode H₁, u ≠ 0 ∧ hammingNorm u ≤ hammingNorm v) ∨
      (∃ w ∈ parityCheckCode H₂ᵀ, w ≠ 0 ∧ hammingNorm w ≤ hammingNorm v) := by
  rw [hgpHXFin, mem_parityCheckCode_submatrix_equiv] at hv
  rw [hgpHZFin, mem_range_transpose_submatrix_equiv] at hnt
  have hres := hgp_distX H₁ H₂ hv hnt
  simpa only [Equiv.symm_symm, hammingNorm_comp_equiv] using hres

/-- Full-row-rank self-product `Z`-check (`X`-logical) distance specialization: when
`parityCheckCode Hᵀ = ⊥` and every nonzero codeword of `parityCheckCode H` has weight at least `d`,
every nontrivial `X`-type logical `v ∈ ker H_Z \ im H_Xᵀ` of `(hgpHXFin H H, hgpHZFin H H)` has
weight at least `d`. -/
theorem hgpFin_self_distZ {r n d : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (hfull : parityCheckCode Hᵀ = ⊥)
    (hd : ∀ u ∈ parityCheckCode H, u ≠ 0 → d ≤ hammingNorm u)
    {v : Fin (n * n + r * r) → ZMod 2}
    (hv : v ∈ parityCheckCode (hgpHZFin H H))
    (hnt : v ∉ LinearMap.range (hgpHXFin H H)ᵀ.mulVecLin) :
    d ≤ hammingNorm v := by
  rcases hgpFin_distZ H H hv hnt with ⟨u, hu, hu0, hle⟩ | ⟨w, hw, hw0, _⟩
  · exact (hd u hu hu0).trans hle
  · rw [hfull, Submodule.mem_bot] at hw
    exact absurd hw hw0

/-- Full-row-rank self-product `X`-check (`Z`-logical) distance specialization: when
`parityCheckCode Hᵀ = ⊥` and every nonzero codeword of `parityCheckCode H` has weight at least `d`,
every nontrivial `Z`-type logical `v ∈ ker H_X \ im H_Zᵀ` of `(hgpHXFin H H, hgpHZFin H H)` has
weight at least `d`. -/
theorem hgpFin_self_distX {r n d : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (hfull : parityCheckCode Hᵀ = ⊥)
    (hd : ∀ u ∈ parityCheckCode H, u ≠ 0 → d ≤ hammingNorm u)
    {v : Fin (n * n + r * r) → ZMod 2}
    (hv : v ∈ parityCheckCode (hgpHXFin H H))
    (hnt : v ∉ LinearMap.range (hgpHZFin H H)ᵀ.mulVecLin) :
    d ≤ hammingNorm v := by
  rcases hgpFin_distX H H hv hnt with ⟨u, hu, hu0, hle⟩ | ⟨w, hw, hw0, _⟩
  · exact (hd u hu hu0).trans hle
  · rw [hfull, Submodule.mem_bot] at hw
    exact absurd hw hw0

/-- Low-weight `X`-type logicals: if `parityCheckCode H₁` is nontrivial, every nonzero codeword `u`
of `parityCheckCode H₂` gives a nontrivial logical `e_i ⊗ u ∈ ker H_Z \ im H_Xᵀ` of the same
weight. Here `i` is in the support of a nonzero `x ∈ parityCheckCode H₁`, so that `e_i`, not being
orthogonal to `x`, is outside the row space of `H₁`. -/
private theorem exists_logicalX_hammingNorm_eq {H₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)}
    {H₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)} {x : Fin n₁ → ZMod 2} {u : Fin n₂ → ZMod 2}
    (hx : x ∈ parityCheckCode H₁) (hx0 : x ≠ 0) (hu : u ∈ parityCheckCode H₂) (hu0 : u ≠ 0) :
    ∃ v ∈ parityCheckCode (hgpHZ H₁ H₂), v ∉ LinearMap.range (hgpHX H₁ H₂)ᵀ.mulVecLin ∧
      hammingNorm v = hammingNorm u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu0
  rw [mem_parityCheckCode] at hx hu
  let A : Matrix (Fin n₁) (Fin n₂) (ZMod 2) := vecMulVec (Pi.single i 1) u
  refine ⟨(hgpVecEquiv r₁ n₁ r₂ n₂).symm (A, 0), ?_, ?_, ?_⟩
  · rw [mem_parityCheckCode_hgpHZ_iff, LinearEquiv.apply_symm_apply]
    simp only [A, vecMulVec_mul, vecMul_transpose, hu, vecMulVec_zero, Matrix.mul_zero, add_zero]
  · rw [mem_range_hgpHX_transpose_iff, LinearEquiv.apply_symm_apply]
    rintro ⟨C, hC⟩
    have h : x ᵥ* A = 0 := by
      rw [show A = H₁ᵀ * C from congrArg Prod.fst hC, ← vecMul_vecMul, vecMul_transpose, hx,
        zero_vecMul]
    have hij := congrFun h j
    simp only [A, vecMul_vecMulVec, dotProduct_single, mul_one, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, mul_eq_zero] at hij
    exact hij.elim hi hj
  · symm
    refine Finset.card_bij (fun k _ => .inl (i, k)) (fun k hk => ?_) (fun _ _ _ _ h => ?_) ?_
    · simpa [A, vecMulVec_apply] using hk
    · simpa using h
    · rintro (⟨i', k⟩ | ⟨a, b⟩) hq
      · obtain rfl : i' = i := by
          by_contra hne
          simp [A, vecMulVec_apply, hne] at hq
        exact ⟨k, by simpa [A, vecMulVec_apply] using hq, rfl⟩
      · simp at hq

/-- `Fin`-indexed self-product form of `exists_logicalX_hammingNorm_eq`. -/
private theorem hgpFin_self_exists_logicalX {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {u : Fin n → ZMod 2} (hu : u ∈ parityCheckCode H) (hu0 : u ≠ 0) :
    ∃ v ∈ parityCheckCode (hgpHZFin H H), v ∉ LinearMap.range (hgpHXFin H H)ᵀ.mulVecLin ∧
      hammingNorm v = hammingNorm u := by
  obtain ⟨v, hv, hnt, hwt⟩ := exists_logicalX_hammingNorm_eq hu hu0 hu hu0
  refine ⟨v ∘ (hgpQubitEquiv r n r n).symm, ?_, ?_, (hammingNorm_comp_equiv _ v).trans hwt⟩
  · rw [hgpHZFin, mem_parityCheckCode_submatrix_equiv]
    simpa [Function.comp_assoc] using hv
  · rw [hgpHXFin, mem_range_transpose_submatrix_equiv]
    simpa [Function.comp_assoc] using hnt

/-- `Z`-type counterpart of `hgpFin_self_exists_logicalX`, by swapping the two factors. -/
private theorem hgpFin_self_exists_logicalZ {r n : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    {u : Fin n → ZMod 2} (hu : u ∈ parityCheckCode H) (hu0 : u ≠ 0) :
    ∃ v ∈ parityCheckCode (hgpHXFin H H), v ∉ LinearMap.range (hgpHZFin H H)ᵀ.mulVecLin ∧
      hammingNorm v = hammingNorm u := by
  obtain ⟨v, hv, hnt, hwt⟩ := exists_logicalX_hammingNorm_eq hu hu0 hu hu0
  refine ⟨(v ∘ hgpSwapEquiv r n r n) ∘ (hgpQubitEquiv r n r n).symm, ?_, ?_,
    (hammingNorm_comp_equiv _ _).trans ((hammingNorm_comp_equiv _ v).trans hwt)⟩
  · rw [hgpHXFin, mem_parityCheckCode_submatrix_equiv, hgpHX_eq_submatrix_hgpHZ,
      mem_parityCheckCode_submatrix_equiv]
    simpa [Function.comp_assoc] using hv
  · rw [hgpHZFin, mem_range_transpose_submatrix_equiv, hgpHZ_eq_submatrix_hgpHX,
      mem_range_transpose_submatrix_equiv]
    simpa [Function.comp_assoc] using hnt

end HgpAlgebra

/-! ### Section 3: Self-contained Gilbert–Varshamov local code, full-row-rank extraction,
and concrete `noncomputable` Tillich–Zémor `[[N, Θ(N), Θ(√N)]]` `O(1)`-LDPC family -/

section GilbertVarshamov

private theorem sum_choose_le_mul_pow_sixteen (D q : ℕ) :
    ((∑ i ∈ Finset.range (q + 1), D.choose i : ℕ) : ℝ) ≤
      (16 : ℝ) ^ q * ∑ i ∈ Finset.range (q + 1), (D.choose i : ℝ) * (1 / 16 : ℝ) ^ i := by
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hiq : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : (1 : ℝ) ≤ (16 : ℝ) ^ q * (1 / 16 : ℝ) ^ i := by
    have h16 : (16 : ℝ) ^ i ≤ (16 : ℝ) ^ q := pow_le_pow_right₀ (by norm_num) hiq
    have hinv : (16 : ℝ) ^ i * (1 / 16 : ℝ) ^ i = 1 := by
      rw [← mul_pow]
      norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) i]
  have hch : (0 : ℝ) ≤ D.choose i := Nat.cast_nonneg _
  nlinarith

/-- Elementary generating-function upper bound on the binary Hamming ball of radius `⌊D / 32⌋`:
for `D ≥ 32`, `∑_{i ≤ ⌊D/32⌋} C(D, i) < 2 ^ ⌊D / 3⌋`. -/
private theorem sum_choose_lt_two_pow_div_three {D : ℕ} (hD : 32 ≤ D) :
    ∑ i ∈ Finset.range (D / 32 + 1), D.choose i < 2 ^ (D / 3) := by
  set q := D / 32
  set rem := D % 32
  have hq_pos : 1 ≤ q := by omega
  have hrem : rem < 32 := Nat.mod_lt D (by norm_num)
  have hD_eq : D = 32 * q + rem := by omega
  suffices hreal : ((∑ i ∈ Finset.range (q + 1), D.choose i : ℕ) : ℝ) <
      ((2 ^ (D / 3) : ℕ) : ℝ) by
    exact_mod_cast hreal
  have hstep2 : ∑ i ∈ Finset.range (q + 1), (D.choose i : ℝ) * (1 / 16 : ℝ) ^ i ≤
      ∑ i ∈ Finset.range (D + 1), (D.choose i : ℝ) * (1 / 16 : ℝ) ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ => by positivity
  have hbinom : ∑ i ∈ Finset.range (D + 1), (D.choose i : ℝ) * (1 / 16 : ℝ) ^ i =
      (17 / 16 : ℝ) ^ D := by
    have h := add_pow (1 / 16 : ℝ) 1 D
    rw [show (1 / 16 + 1 : ℝ) = 17 / 16 by norm_num] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, mul_comm]
  have hfactor : (16 : ℝ) ^ q * (17 / 16 : ℝ) ^ D =
      ((17 / 16 : ℝ) ^ 32 * 16) ^ q * (17 / 16 : ℝ) ^ rem := by
    rw [hD_eq, pow_add, pow_mul, mul_pow]
    ring
  have h17_32 : (17 / 16 : ℝ) ^ 32 < 8 := by norm_num
  have hq_lt : ((17 / 16 : ℝ) ^ 32 * 16) ^ q < ((2 : ℝ) ^ 7) ^ q :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)
  have hrem_lt : (17 / 16 : ℝ) ^ rem < (2 : ℝ) ^ 3 := by
    have hle : (17 / 16 : ℝ) ^ rem ≤ (17 / 16 : ℝ) ^ 32 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hprod_lt : ((17 / 16 : ℝ) ^ 32 * 16) ^ q * (17 / 16 : ℝ) ^ rem <
      (2 : ℝ) ^ (7 * q + 3) := by
    calc ((17 / 16 : ℝ) ^ 32 * 16) ^ q * (17 / 16 : ℝ) ^ rem
        < ((2 : ℝ) ^ 7) ^ q * (2 : ℝ) ^ 3 :=
          mul_lt_mul'' hq_lt hrem_lt (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (7 * q + 3) := by rw [← pow_mul, ← pow_add]
  have hexp_le : (2 : ℝ) ^ (7 * q + 3) ≤ ((2 ^ (D / 3) : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc ((∑ i ∈ Finset.range (q + 1), D.choose i : ℕ) : ℝ)
      ≤ (16 : ℝ) ^ q * ∑ i ∈ Finset.range (q + 1), (D.choose i : ℝ) * (1 / 16 : ℝ) ^ i :=
        sum_choose_le_mul_pow_sixteen D q
    _ ≤ (16 : ℝ) ^ q * ∑ i ∈ Finset.range (D + 1), (D.choose i : ℝ) * (1 / 16 : ℝ) ^ i :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = ((17 / 16 : ℝ) ^ 32 * 16) ^ q * (17 / 16 : ℝ) ^ rem := by rw [hbinom, hfactor]
    _ < (2 : ℝ) ^ (7 * q + 3) := hprod_lt
    _ ≤ ((2 ^ (D / 3) : ℕ) : ℝ) := hexp_le

/-- **Gilbert–Varshamov parity-check matrix** [Varshamov1957] [MacWilliamsSloane1977]:
for every `D ≥ 32`, there exists a binary `⌊D / 3⌋ × D` parity-check matrix whose kernel has
minimum weight at least `D / 32`, obtained via `exists_mulVec_ne_zero_of_card_lt`. -/
private theorem exists_gv_parityCheck_matrix {D : ℕ} (hD : 32 ≤ D) :
    ∃ H : Matrix (Fin (D / 3)) (Fin D) (ZMod 2),
      ∀ x : Fin D → ZMod 2, x ≠ 0 → H *ᵥ x = 0 → (1 / 32 : ℝ) * D ≤ hammingNorm x := by
  classical
  let S : Finset (Fin D → ZMod 2) :=
    Finset.univ.filter fun x => x ≠ 0 ∧ hammingNorm x ≤ D / 32
  have hS_card : #S < 2 ^ (D / 3) := by
    have hsub : S ⊆ Finset.univ.filter fun y : Fin D → ZMod 2 => hammingDist 0 y ≤ D / 32 := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hammingDist_zero_left]
      exact hx.2
    have hball : #{y : Fin D → ZMod 2 | hammingDist 0 y ≤ D / 32} =
        ∑ j ∈ Finset.range (D / 32 + 1), D.choose j := by
      rw [card_filter_hammingDist_le_eq_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [card_filter_hammingDist_eq_choose_mul_pow (q := 2) (fun _ => ZMod.card 2),
        Fintype.card_fin]
      norm_num
    exact (Finset.card_le_card hsub).trans_lt (hball.symm ▸ sum_choose_lt_two_pow_div_three hD)
  obtain ⟨H, hH⟩ := exists_mulVec_ne_zero_of_card_lt (B := S) (by simp [S]) hS_card
  refine ⟨H, fun x hx0 hHx => ?_⟩
  have hgt : D / 32 < hammingNorm x := by
    by_contra hle
    exact hH x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0, not_lt.mp hle⟩) hHx
  have hnat : D ≤ 32 * hammingNorm x := by omega
  cast_linarith

end GilbertVarshamov

section FullRowRank

private theorem range_transpose_mulVecLin_eq_span_rows {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) :
    LinearMap.range Mᵀ.mulVecLin = Submodule.span (ZMod 2) (Set.range fun i : Fin m => M i) := by
  ext x
  rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun c => ?_
  have heq : Mᵀ *ᵥ c = ∑ i : Fin m, c i • M i := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  rw [← heq]
  rfl

/-- **Full-row-rank submatrix extraction**: every binary matrix
`H : Matrix (Fin r) (Fin n) (ZMod 2)` contains `H.rank` rows forming a submatrix
`H' := H.submatrix rows id` with the same parity-check code, trivial cokernel
(`parityCheckCode H'ᵀ = ⊥`), and non-increasing column weights. -/
private theorem exists_fullRowRank_submatrix {r n : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2)) :
    ∃ rows : Fin H.rank ↪ Fin r,
      parityCheckCode (H.submatrix rows id) = parityCheckCode H ∧
      parityCheckCode (H.submatrix rows id)ᵀ = ⊥ ∧
      (∀ j, hammingNorm (fun i => (H.submatrix rows id) i j) ≤
        hammingNorm (fun i => H i j)) := by
  classical
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent (ZMod 2) (Set.range fun i : Fin r => H i)
  let _ : Fintype s := Set.Finite.fintype (Set.toFinite s)
  have hs_card : Fintype.card s = H.rank := by
    have h1 := finrank_span_eq_card hs_li
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span,
      ← range_transpose_mulVecLin_eq_span_rows H, Matrix.finrank_range_mulVecLin] at h1
    exact h1.symm.trans (Matrix.rank_transpose H)
  let e : Fin H.rank ≃ s := (Fintype.equivFinOfCardEq hs_card).symm
  have hex : ∀ k : Fin H.rank, ∃ i : Fin r, H i = (e k).val := fun k => hs_sub (e k).property
  choose f hf using hex
  have hf_inj : Function.Injective f := fun k₁ k₂ h => by
    apply e.injective
    apply Subtype.ext
    rw [← hf k₁, ← hf k₂, h]
  let rows : Fin H.rank ↪ Fin r := ⟨f, hf_inj⟩
  let H' : Matrix (Fin H.rank) (Fin n) (ZMod 2) := H.submatrix rows id
  have hli' : LinearIndependent (ZMod 2) (fun k : Fin H.rank => H' k) := by
    have hfun : (fun k : Fin H.rank => H' k) = ((↑) : s → Fin n → ZMod 2) ∘ e :=
      funext fun k => hf k
    rw [hfun]
    exact hs_li.comp e e.injective
  have hrange' : LinearMap.range H'ᵀ.mulVecLin = LinearMap.range Hᵀ.mulVecLin := by
    rw [range_transpose_mulVecLin_eq_span_rows H', range_transpose_mulVecLin_eq_span_rows H,
      ← hs_span]
    congr 1
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨k, rfl⟩
      change H (f k) ∈ s
      rw [hf k]
      exact (e k).property
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      change H (f (e.symm ⟨x, hx⟩)) = x
      rw [hf, Equiv.apply_symm_apply]
  have hcode : parityCheckCode H' = parityCheckCode H := by
    rw [parityCheckCode, parityCheckCode, ← Cslib.BitString.orthogonal_range_transpose_mulVecLin H',
      ← Cslib.BitString.orthogonal_range_transpose_mulVecLin H, hrange']
  have hcoker : parityCheckCode H'ᵀ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro c hc
    rw [mem_parityCheckCode] at hc
    have hsum : ∑ k : Fin H.rank, c k • H' k = 0 := by
      funext j
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm (c _)] using congrFun hc j
    exact funext (Fintype.linearIndependent_iff.mp hli' c hsum)
  have hcol : ∀ j : Fin n, hammingNorm (fun k => H' k j) ≤ hammingNorm (fun i => H i j) := by
    intro j
    rw [hammingNorm, hammingNorm]
    exact Finset.card_le_card_of_injOn rows
      (fun k hk => Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2⟩))
      (fun _ _ _ _ h => rows.injective h)
  exact ⟨rows, hcode, hcoker, hcol⟩

end FullRowRank

section TillichZemorFamily

private theorem exists_tz_power :
    ∃ t : ℕ, (1 - 3 / (10 * (257 : ℝ) ^ 8)) ^ t ≤ 1 / 64 ∧ 1 ≤ t := by
  have hlt1 : (1 - 3 / (10 * (257 : ℝ) ^ 8)) < 1 := by norm_num
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 64) hlt1
  have ht1 : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, pow_zero] at ht
    norm_num at ht
  exact ⟨t, ht.le, ht1⟩

/-- Fixed walk-power exponent `t₀ ≥ 1` amplifying the arithmetic expander's spectral gap below
`1 / 64`. -/
private noncomputable def tzPower : ℕ :=
  Classical.choose exists_tz_power

/-- Specification of `tzPower`: `t₀ ≥ 1` and `(1 - 3 / (10 * 257 ^ 8)) ^ t₀ ≤ 1 / 64`. -/
private theorem tzPower_spec :
    (1 - 3 / (10 * (257 : ℝ) ^ 8)) ^ tzPower ≤ 1 / 64 ∧ 1 ≤ tzPower :=
  Classical.choose_spec exists_tz_power

/-- Constant bipartite Tanner degree `D_TZ = (2 * 257 ^ 12) ^ t₀` of the concrete `noncomputable`
Tillich–Zémor family. -/
noncomputable def tzDegree : ℕ :=
  (2 * 257 ^ 12) ^ tzPower

/-- The constant degree `tzDegree` strictly exceeds `2048`. -/
theorem tzDegree_ge : 2048 < tzDegree := by
  have ht : 1 ≤ tzPower := tzPower_spec.2
  have h1 : 2048 < 2 * 257 ^ 12 := by norm_num
  have h2 : 2 * 257 ^ 12 ≤ (2 * 257 ^ 12) ^ tzPower :=
    Nat.le_self_pow (by omega) (2 * 257 ^ 12)
  exact h1.trans_le h2

private theorem tzDegree_ge_32 : 32 ≤ tzDegree :=
  le_trans (by decide) tzDegree_ge.le

private theorem tzDegree_ge_8192 : 8192 ≤ tzDegree := by
  have ht : 1 ≤ tzPower := tzPower_spec.2
  have h1 : 8192 ≤ 2 * 257 ^ 12 := by norm_num
  exact h1.trans (Nat.le_self_pow (by omega) (2 * 257 ^ 12))

/-- Port label type for the powered arithmetic expander in the Tillich–Zémor construction. -/
private abbrev tzPortLabel : Type :=
  Fin tzPower → RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257

private theorem card_tzPortLabel : Fintype.card tzPortLabel = tzDegree := by
  have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  rw [Fintype.card_fun, Fintype.card_fin,
    RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm]
  rfl

private theorem nonempty_tzPortLabel : Nonempty tzPortLabel := by
  refine Fintype.card_pos_iff.mp ?_
  rw [card_tzPortLabel]
  exact lt_trans (by decide) tzDegree_ge

/-- Equivalence indexing `tzPortLabel` by `Fin tzDegree`. -/
private noncomputable def tzPortEquiv : tzPortLabel ≃ Fin tzDegree :=
  Fintype.equivFinOfCardEq card_tzPortLabel

/-- Bipartite double cover of the `tzPower`-th power of `RotationMap.arithmeticExpander m`. -/
private noncomputable def tzBipartite (m : ℕ) : BipartiteRotationMap (Fin m) (Fin m) tzPortLabel :=
  ((RotationMap.arithmeticExpander m).pow tzPower).doubleCover

private theorem tzBipartite_singularValue_le (m : ℕ) :
    (tzBipartite m).nontrivialSingularValue ≤ 1 / 64 := by
  have : Nonempty tzPortLabel := nonempty_tzPortLabel
  rw [tzBipartite, BipartiteRotationMap.nontrivialSingularValue_doubleCover]
  calc ((RotationMap.arithmeticExpander m).pow tzPower).spectralExpansion
      ≤ (RotationMap.arithmeticExpander m).spectralExpansion ^ tzPower :=
        RotationMap.spectralExpansion_pow_le _ tzPower
    _ ≤ (1 - 3 / (10 * (257 : ℝ) ^ 8)) ^ tzPower :=
        pow_le_pow_left₀ (RotationMap.arithmeticExpander m).spectralExpansion_nonneg
          (RotationMap.spectralExpansion_arithmeticExpander_le m) tzPower
    _ ≤ 1 / 64 := tzPower_spec.1

/-- Fixed Gilbert–Varshamov local parity-check matrix on `tzDegree` bits with `⌊tzDegree / 3⌋`
checks and minimum weight at least `tzDegree / 32`. -/
private noncomputable def tzLocalCheck : Matrix (Fin (tzDegree / 3)) (Fin tzDegree) (ZMod 2) :=
  Classical.choose (exists_gv_parityCheck_matrix tzDegree_ge_32)

private theorem tzLocalCheck_dist (x : Fin tzDegree → ZMod 2) (hx0 : x ≠ 0)
    (hHx : tzLocalCheck *ᵥ x = 0) : (1 / 32 : ℝ) * tzDegree ≤ hammingNorm x :=
  Classical.choose_spec (exists_gv_parityCheck_matrix tzDegree_ge_32) x hx0 hHx

/-- Local parity-check matrix reindexed to `tzPortLabel`. -/
private noncomputable def tzLocalCheckPort : Matrix (Fin (tzDegree / 3)) tzPortLabel (ZMod 2) :=
  tzLocalCheck.submatrix id tzPortEquiv

private theorem tzLocalCheckPort_dist (w : tzPortLabel → ZMod 2) (hw0 : w ≠ 0)
    (hHw : tzLocalCheckPort *ᵥ w = 0) :
    (1 / 32 : ℝ) * Fintype.card tzPortLabel ≤ hammingNorm w := by
  have hmem : w ∘ tzPortEquiv.symm ∈ parityCheckCode tzLocalCheck :=
    (mem_parityCheckCode_submatrix_equiv tzLocalCheck (Equiv.refl _) tzPortEquiv w).mp
      (mem_parityCheckCode.mpr hHw)
  have hne : w ∘ tzPortEquiv.symm ≠ 0 := fun h0 =>
    hw0 (funext fun p => by
      have hp := congrFun h0 (tzPortEquiv p)
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] using hp)
  have hd := tzLocalCheck_dist (w ∘ tzPortEquiv.symm) hne (mem_parityCheckCode.mp hmem)
  rwa [hammingNorm_comp_equiv, ← card_tzPortLabel] at hd

/-- Raw bipartite Tanner parity-check matrix on `Fin m × tzPortLabel`. -/
private noncomputable def tzRawCheck (m : ℕ) :
    Matrix (Fin m × Fin (tzDegree / 3) ⊕ Fin m × Fin (tzDegree / 3)) (Fin m × tzPortLabel)
      (ZMod 2) :=
  BipartiteTanner.checkMatrix (tzBipartite m) tzLocalCheckPort tzLocalCheckPort

/-- Row reindexing equivalence for `tzRawCheck m`. -/
private noncomputable def tzRawRowEquiv (m : ℕ) :
    (Fin m × Fin (tzDegree / 3) ⊕ Fin m × Fin (tzDegree / 3)) ≃
      Fin (m * (tzDegree / 3) + m * (tzDegree / 3)) :=
  (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

/-- Column reindexing equivalence for `tzRawCheck m`. -/
private noncomputable def tzRawColEquiv (m : ℕ) : Fin m × tzPortLabel ≃ Fin (m * tzDegree) :=
  ((Equiv.refl (Fin m)).prodCongr tzPortEquiv).trans finProdFinEquiv

/-- `Fin`-indexed raw bipartite Tanner parity-check matrix. -/
private noncomputable def tzRawCheckFin (m : ℕ) :
    Matrix (Fin (m * (tzDegree / 3) + m * (tzDegree / 3))) (Fin (m * tzDegree)) (ZMod 2) :=
  (tzRawCheck m).submatrix (tzRawRowEquiv m).symm (tzRawColEquiv m).symm

/-- Rank of the `m`-th classical expander Tanner base parity-check matrix. -/
noncomputable def tzBaseRank (m : ℕ) : ℕ :=
  (tzRawCheckFin m).rank

/-- Row-selection embedding extracting a full-row-rank submatrix of `tzRawCheckFin m`. -/
private noncomputable def tzBaseRows (m : ℕ) :
    Fin (tzBaseRank m) ↪ Fin (m * (tzDegree / 3) + m * (tzDegree / 3)) :=
  Classical.choose (exists_fullRowRank_submatrix (tzRawCheckFin m))

/-- Full-row-rank `O(1)`-LDPC classical bipartite Tanner parity-check matrix of the Tillich–Zémor
family. -/
noncomputable def tillichZemorBase (m : ℕ) :
    Matrix (Fin (tzBaseRank m)) (Fin (m * tzDegree)) (ZMod 2) :=
  (tzRawCheckFin m).submatrix (tzBaseRows m) id

/-- Number of physical qubits `N(m) = n² + r²` of the `m`-th Tillich–Zémor code. -/
@[expose]
noncomputable def tzNumQubits (m : ℕ) : ℕ :=
  (m * tzDegree) * (m * tzDegree) + tzBaseRank m * tzBaseRank m

/-- Number of X-checks `r * n` of the `m`-th Tillich–Zémor code. -/
@[expose]
noncomputable def tzNumChecksX (m : ℕ) : ℕ :=
  tzBaseRank m * (m * tzDegree)

/-- Number of Z-checks `n * r` of the `m`-th Tillich–Zémor code. -/
@[expose]
noncomputable def tzNumChecksZ (m : ℕ) : ℕ :=
  (m * tzDegree) * tzBaseRank m

/-- X-check matrix of the concrete `noncomputable` `[[N, Θ(N), Θ(√N)]]` `O(1)`-LDPC Tillich–Zémor
family [TillichZemor2014] (built from `RotationMap.arithmeticExpander` using `Classical.choose` for
the constant-size GV local code and per-`m` full-row-rank extraction). -/
@[expose]
noncomputable def tzHX (m : ℕ) : Matrix (Fin (tzNumChecksX m)) (Fin (tzNumQubits m)) (ZMod 2) :=
  hgpHXFin (tillichZemorBase m) (tillichZemorBase m)

/-- Z-check matrix of the concrete `noncomputable` `[[N, Θ(N), Θ(√N)]]` `O(1)`-LDPC Tillich–Zémor
family [TillichZemor2014]. -/
@[expose]
noncomputable def tzHZ (m : ℕ) : Matrix (Fin (tzNumChecksZ m)) (Fin (tzNumQubits m)) (ZMod 2) :=
  hgpHZFin (tillichZemorBase m) (tillichZemorBase m)

/-- Closed-form minimum-distance lower bound `⌊m * tzDegree / 2048⌋` of the `m`-th Tillich–Zémor
code. -/
@[expose]
noncomputable def tzDistLB (m : ℕ) : ℕ :=
  m * tzDegree / 2048

/-- The full-row-rank base matrix `tillichZemorBase m` defines the same parity-check code as the
raw bipartite Tanner check matrix `tzRawCheckFin m`. -/
private theorem tillichZemorBase_parityCheckCode (m : ℕ) :
    parityCheckCode (tillichZemorBase m) = parityCheckCode (tzRawCheckFin m) :=
  (Classical.choose_spec (exists_fullRowRank_submatrix (tzRawCheckFin m))).1

/-- The base parity-check matrix `tillichZemorBase m` has full row rank (`ker Hᵀ = ⊥`). -/
theorem tillichZemorBase_coker_bot (m : ℕ) :
    parityCheckCode (tillichZemorBase m)ᵀ = ⊥ := by
  obtain ⟨_, hcoker, _⟩ := Classical.choose_spec (exists_fullRowRank_submatrix (tzRawCheckFin m))
  exact hcoker

/-- Every row of `tillichZemorBase m` has Hamming weight at most `tzDegree`. -/
theorem tillichZemorBase_row_le (m : ℕ) (i : Fin (tzBaseRank m)) :
    hammingNorm (tillichZemorBase m i) ≤ tzDegree := by
  change hammingNorm (tzRawCheckFin m (tzBaseRows m i)) ≤ tzDegree
  have heq : tzRawCheckFin m (tzBaseRows m i) =
      tzRawCheck m ((tzRawRowEquiv m).symm (tzBaseRows m i)) ∘ (tzRawColEquiv m).symm := rfl
  rw [heq, hammingNorm_comp_equiv]
  change hammingNorm (BipartiteTanner.checkMatrix (tzBipartite m) tzLocalCheckPort
    tzLocalCheckPort ((tzRawRowEquiv m).symm (tzBaseRows m i))) ≤ tzDegree
  simpa only [card_tzPortLabel] using
    BipartiteTanner.hammingNorm_checkMatrix_row_le (tzBipartite m) tzLocalCheckPort
      tzLocalCheckPort _

private theorem hammingNorm_checkMatrix_col_le {L R D ιL ιR : Type*}
    [Fintype L] [Fintype R] [Fintype ιL] [Fintype ιR]
    [DecidableEq L] [DecidableEq R]
    (B : BipartiteRotationMap L R D) (HL : Matrix ιL D (ZMod 2)) (HR : Matrix ιR D (ZMod 2))
    (p : L × D) :
    hammingNorm (fun r => BipartiteTanner.checkMatrix B HL HR r p) ≤
      Fintype.card ιL + Fintype.card ιR := by
  rw [hammingNorm_sum_type]
  refine Nat.add_le_add ?_ ?_
  · rw [hammingNorm]
    refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset ιL)) Prod.snd
      (fun _ _ => Finset.mem_univ _) ?_).trans (by simp only [Finset.card_univ, le_refl])
    intro r₁ hr₁ r₂ hr₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      BipartiteTanner.checkMatrix, Matrix.of_apply, ne_eq, ite_eq_right_iff,
      Classical.not_forall] at hr₁ hr₂
    exact Prod.ext (hr₁.1.symm.trans hr₂.1) hEq
  · rw [hammingNorm]
    refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset ιR)) Prod.snd
      (fun _ _ => Finset.mem_univ _) ?_).trans (by simp only [Finset.card_univ, le_refl])
    intro r₁ hr₁ r₂ hr₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      BipartiteTanner.checkMatrix, Matrix.of_apply, ne_eq, ite_eq_right_iff,
      Classical.not_forall] at hr₁ hr₂
    exact Prod.ext (hr₁.1.symm.trans hr₂.1) hEq

/-- Every column of `tillichZemorBase m` has Hamming weight at most `tzDegree`. -/
theorem tillichZemorBase_col_le (m : ℕ) (j : Fin (m * tzDegree)) :
    hammingNorm (fun i => tillichZemorBase m i j) ≤ tzDegree := by
  obtain ⟨_, _, hcol⟩ := Classical.choose_spec (exists_fullRowRank_submatrix (tzRawCheckFin m))
  change hammingNorm (fun i => (tzRawCheckFin m).submatrix (tzBaseRows m) id i j) ≤ tzDegree
  refine (hcol j).trans ?_
  have heq : (fun i => tzRawCheckFin m i j) =
      (fun r => tzRawCheck m r ((tzRawColEquiv m).symm j)) ∘ (tzRawRowEquiv m).symm := rfl
  rw [heq, hammingNorm_comp_equiv]
  have hle := hammingNorm_checkMatrix_col_le (tzBipartite m) tzLocalCheckPort tzLocalCheckPort
    ((tzRawColEquiv m).symm j)
  rw [Fintype.card_fin] at hle
  change hammingNorm (fun r => BipartiteTanner.checkMatrix (tzBipartite m) tzLocalCheckPort
    tzLocalCheckPort r ((tzRawColEquiv m).symm j)) ≤ tzDegree
  omega

private theorem tzBaseRank_mul_three_le (m : ℕ) :
    3 * tzBaseRank m ≤ 2 * (m * tzDegree) := by
  have hle : tzBaseRank m ≤ m * (tzDegree / 3) + m * (tzDegree / 3) := by
    simpa only [tzBaseRank, Fintype.card_fin] using Matrix.rank_le_card_height (tzRawCheckFin m)
  have hdiv : 3 * (tzDegree / 3) ≤ tzDegree := Nat.mul_div_le tzDegree 3
  have hm_div : 3 * (m * (tzDegree / 3)) ≤ m * tzDegree := by
    calc 3 * (m * (tzDegree / 3)) = m * (3 * (tzDegree / 3)) := by ring
      _ ≤ m * tzDegree := Nat.mul_le_mul_left m hdiv
  omega

/-- Every nonzero classical codeword of `parityCheckCode (tillichZemorBase m)` has Hamming weight
at least `tzDistLB m`. -/
theorem tillichZemorBase_dist (m : ℕ) :
    ∀ u ∈ parityCheckCode (tillichZemorBase m), u ≠ 0 → tzDistLB m ≤ hammingNorm u := by
  intro u hu hu0
  have : Nonempty tzPortLabel := nonempty_tzPortLabel
  rw [tillichZemorBase_parityCheckCode, tzRawCheckFin, mem_parityCheckCode_submatrix_equiv] at hu
  have hu'_mem : u ∘ (tzRawColEquiv m).symm.symm ∈
      BipartiteTanner.submodule (tzBipartite m) (parityCheckCode tzLocalCheckPort)
        (parityCheckCode tzLocalCheckPort) := by
    rwa [← BipartiteTanner.parityCheckCode_checkMatrix]
  have hu'_ne : u ∘ (tzRawColEquiv m).symm.symm ≠ 0 := fun h0 =>
    hu0 (funext fun j => by
      have hj := congrFun h0 ((tzRawColEquiv m).symm j)
      simpa only [Function.comp_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        Pi.zero_apply] using hj)
  have hdist := BipartiteTanner.relDist_mul_sub_le_hammingNorm_of_submodule (tzBipartite m)
    (δ := 1 / 32) (lam := 1 / 64) (by norm_num)
    (fun w hw hw0 => tzLocalCheckPort_dist w hw0 (mem_parityCheckCode.mp hw))
    (fun w hw hw0 => tzLocalCheckPort_dist w hw0 (mem_parityCheckCode.mp hw))
    (tzBipartite_singularValue_le m) hu'_mem hu'_ne
  rw [hammingNorm_comp_equiv, Fintype.card_prod, Fintype.card_fin, card_tzPortLabel] at hdist
  have hlb : (tzDistLB m : ℝ) ≤ (1 / 32 : ℝ) * (1 / 32 - 1 / 64) * ↑(m * tzDegree) := by
    have hmul : 2048 * tzDistLB m ≤ m * tzDegree := Nat.mul_div_le (m * tzDegree) 2048
    cast_linarith
  exact_mod_cast hlb.trans hdist

/-- **CSS orthogonality** of the Tillich–Zémor family: `tzHX m * (tzHZ m)ᵀ = 0`. -/
theorem tzHX_mul_tzHZ_transpose (m : ℕ) : tzHX m * (tzHZ m)ᵀ = 0 :=
  hgpHXFin_mul_hgpHZFin_transpose (tillichZemorBase m) (tillichZemorBase m)

/-- Physical qubit count bounds: `(m * tzDegree) ^ 2 ≤ tzNumQubits m ≤ 2 * (m * tzDegree) ^ 2`. -/
theorem tzNumQubits_bounds (m : ℕ) :
    (m * tzDegree) ^ 2 ≤ tzNumQubits m ∧ tzNumQubits m ≤ 2 * (m * tzDegree) ^ 2 := by
  have hr : tzBaseRank m ≤ m * tzDegree := by
    have h := tzBaseRank_mul_three_le m
    omega
  have hr2 : tzBaseRank m * tzBaseRank m ≤ (m * tzDegree) * (m * tzDegree) :=
    Nat.mul_le_mul hr hr
  simp only [tzNumQubits, sq]
  omega

/-- For every `m ≥ 1`, the `m`-th Tillich–Zémor code has strictly positive total check count. -/
theorem tzNumChecks_pos (m : ℕ) (hm : 1 ≤ m) : 0 < tzNumChecksX m + tzNumChecksZ m := by
  have hn_pos : 0 < m * tzDegree := Nat.mul_pos (by omega) (lt_trans (by decide) tzDegree_ge)
  have hr_pos : 0 < tzBaseRank m := by
    by_contra hr0
    have hrank0 : (tillichZemorBase m).rank = 0 := by
      have h := Matrix.rank_le_card_height (tillichZemorBase m)
      rw [Fintype.card_fin] at h
      omega
    have hker_top : parityCheckCode (tillichZemorBase m) = ⊤ := by
      have h := finrank_parityCheckCode_add_rank (tillichZemorBase m)
      rw [hrank0, zero_add, Fintype.card_fin] at h
      exact Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun (ZMod 2)).symm)
    let e0 : Fin (m * tzDegree) → ZMod 2 := Pi.single ⟨0, hn_pos⟩ 1
    have he0_ne : e0 ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, hn_pos⟩
      simp only [e0, Pi.single_eq_same, Pi.zero_apply] at this
      exact one_ne_zero this
    have he0_wt : hammingNorm e0 = 1 := by
      rw [hammingNorm, Finset.card_eq_one]
      refine ⟨⟨0, hn_pos⟩, Finset.ext fun j => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e0]
      constructor
      · intro hj
        by_contra hne
        exact hj (Pi.single_eq_of_ne hne 1)
      · rintro rfl
        simp only [Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true]
    have hlb : tzDistLB m ≤ hammingNorm e0 :=
      tillichZemorBase_dist m e0 (hker_top.symm ▸ Submodule.mem_top) he0_ne
    have hdist_ge : 2 ≤ tzDistLB m := by
      have hdeg := tzDegree_ge_8192
      have hmn : 8192 ≤ m * tzDegree :=
        calc 8192 ≤ 1 * tzDegree := by omega
          _ ≤ m * tzDegree := Nat.mul_le_mul_right tzDegree hm
      simp only [tzDistLB]
      omega
    omega
  simp only [tzNumChecksX, tzNumChecksZ]
  have h1 : 0 < tzBaseRank m * (m * tzDegree) := Nat.mul_pos hr_pos hn_pos
  omega

/-- For every `m ≥ 1`, the distance lower bound `tzDistLB m` is at least `1`. -/
theorem tzDistLB_pos (m : ℕ) (hm : 1 ≤ m) : 1 ≤ tzDistLB m := by
  have hdeg := tzDegree_ge
  have hmn : 2048 < m * tzDegree :=
    calc 2048 < 1 * tzDegree := by omega
      _ ≤ m * tzDegree := Nat.mul_le_mul_right tzDegree hm
  simp only [tzDistLB]
  omega

/-- Constant X-check row weight bound: every row of `tzHX m` has weight at most `2 * tzDegree`. -/
theorem hammingNorm_tzHX_row_le (m : ℕ) (i : Fin (tzNumChecksX m)) :
    hammingNorm (tzHX m i) ≤ 2 * tzDegree := by
  have h := hammingNorm_hgpHXFin_row_le (tillichZemorBase m) (tillichZemorBase m)
    (tillichZemorBase_row_le m) (tillichZemorBase_col_le m) i
  change hammingNorm (hgpHXFin (tillichZemorBase m) (tillichZemorBase m) i) ≤ 2 * tzDegree
  omega

/-- Constant Z-check row weight bound: every row of `tzHZ m` has weight at most `2 * tzDegree`. -/
theorem hammingNorm_tzHZ_row_le (m : ℕ) (j : Fin (tzNumChecksZ m)) :
    hammingNorm (tzHZ m j) ≤ 2 * tzDegree := by
  have h := hammingNorm_hgpHZFin_row_le (tillichZemorBase m) (tillichZemorBase m)
    (tillichZemorBase_row_le m) (tillichZemorBase_col_le m) j
  change hammingNorm (hgpHZFin (tillichZemorBase m) (tillichZemorBase m) j) ≤ 2 * tzDegree
  omega

/-- Constant X-check column weight bound: every column of `tzHX m` has weight at most `tzDegree`. -/
theorem hammingNorm_tzHX_col_le (m : ℕ) (q : Fin (tzNumQubits m)) :
    hammingNorm (fun i => tzHX m i q) ≤ tzDegree := by
  change hammingNorm (fun i => hgpHXFin (tillichZemorBase m) (tillichZemorBase m) i q) ≤ tzDegree
  simpa only [max_self] using hammingNorm_hgpHXFin_col_le (tillichZemorBase m) (tillichZemorBase m)
    (tillichZemorBase_col_le m) (tillichZemorBase_row_le m) q

/-- Constant Z-check column weight bound: every column of `tzHZ m` has weight at most `tzDegree`. -/
theorem hammingNorm_tzHZ_col_le (m : ℕ) (q : Fin (tzNumQubits m)) :
    hammingNorm (fun j => tzHZ m j q) ≤ tzDegree := by
  change hammingNorm (fun j => hgpHZFin (tillichZemorBase m) (tillichZemorBase m) j q) ≤ tzDegree
  simpa only [max_self] using hammingNorm_hgpHZFin_col_le (tillichZemorBase m) (tillichZemorBase m)
    (tillichZemorBase_col_le m) (tillichZemorBase_row_le m) q

/-- **Linear logical rate `K ≥ N / 18`**: `tzNumQubits m ≤ 18 * (dim ker tzHZ - rank tzHX)`. -/
theorem tz_rate_lb (m : ℕ) :
    tzNumQubits m ≤ 18 * (Module.finrank (ZMod 2) (parityCheckCode (tzHZ m)) - (tzHX m).rank) := by
  have hkunneth :
      Module.finrank (ZMod 2) (parityCheckCode (tzHZ m)) - (tzHX m).rank =
        Module.finrank (ZMod 2) (parityCheckCode (tillichZemorBase m)) *
          Module.finrank (ZMod 2) (parityCheckCode (tillichZemorBase m)) := by
    have h := hgpFin_kunneth_finrank (tillichZemorBase m) (tillichZemorBase m)
    rw [tillichZemorBase_coker_bot, finrank_bot, mul_zero, add_zero] at h
    exact h
  rw [hkunneth]
  set k := Module.finrank (ZMod 2) (parityCheckCode (tillichZemorBase m))
  have hrk : tzBaseRank m + k = m * tzDegree := by
    have h1 := finrank_parityCheckCode_add_rank (tillichZemorBase m)
    have hrank : (tillichZemorBase m).rank = tzBaseRank m := by
      have h2 := finrank_parityCheckCode_add_rank (tillichZemorBase m)ᵀ
      rw [tillichZemorBase_coker_bot, finrank_bot, add_zero, Matrix.rank_transpose,
        Fintype.card_fin] at h2
      exact h2
    rw [hrank, Fintype.card_fin] at h1
    exact h1
  have h3r : 3 * tzBaseRank m ≤ 2 * (m * tzDegree) := tzBaseRank_mul_three_le m
  have hn_le : m * tzDegree ≤ 3 * k := by omega
  have hn2_le : (m * tzDegree) ^ 2 ≤ 9 * (k * k) := by
    have hsq := Nat.mul_le_mul hn_le hn_le
    calc (m * tzDegree) ^ 2 = (m * tzDegree) * (m * tzDegree) := sq _
      _ ≤ (3 * k) * (3 * k) := hsq
      _ = 9 * (k * k) := by ring
  have hN_le := (tzNumQubits_bounds m).2
  omega

/-- For every `m ≥ 1`, the `m`-th Tillich–Zémor code encodes at least one logical qubit:
`(tzHX m).rank < dim (parityCheckCode (tzHZ m))`. -/
theorem tz_rank_lt_finrank (m : ℕ) (hm : 1 ≤ m) :
    (tzHX m).rank < Module.finrank (ZMod 2) (parityCheckCode (tzHZ m)) := by
  have hrate := tz_rate_lb m
  have hN_pos : 0 < tzNumQubits m := by
    have hlb := (tzNumQubits_bounds m).1
    have hn_pos : 0 < m * tzDegree := Nat.mul_pos (by omega) (lt_trans (by decide) tzDegree_ge)
    have hsq_pos : 0 < (m * tzDegree) ^ 2 := by positivity
    omega
  omega

/-- **Square-root `Z`-check (`X`-logical) distance**: every nontrivial `X`-type logical vector
`v ∈ ker (tzHZ m) \ im (tzHX m)ᵀ` of `(tzHX m, tzHZ m)` has Hamming weight at least `tzDistLB m`. -/
theorem tz_distZ (m : ℕ) {v : Fin (tzNumQubits m) → ZMod 2}
    (hv : v ∈ parityCheckCode (tzHZ m)) (hnt : v ∉ LinearMap.range (tzHX m)ᵀ.mulVecLin) :
    tzDistLB m ≤ hammingNorm v :=
  hgpFin_self_distZ (tillichZemorBase m) (tillichZemorBase_coker_bot m)
    (tillichZemorBase_dist m) hv hnt

/-- **Square-root `X`-check (`Z`-logical) distance**: every nontrivial `Z`-type logical vector
`v ∈ ker (tzHX m) \ im (tzHZ m)ᵀ` of `(tzHX m, tzHZ m)` has Hamming weight at least `tzDistLB m`. -/
theorem tz_distX (m : ℕ) {v : Fin (tzNumQubits m) → ZMod 2}
    (hv : v ∈ parityCheckCode (tzHX m)) (hnt : v ∉ LinearMap.range (tzHZ m)ᵀ.mulVecLin) :
    tzDistLB m ≤ hammingNorm v :=
  hgpFin_self_distX (tillichZemorBase m) (tillichZemorBase_coker_bot m)
    (tillichZemorBase_dist m) hv hnt

/-- Asymptotic `Ω(√N)` distance scaling: `√(tzNumQubits m) / 4096 ≤ tzDistLB m`. The matching
`O(√N)` upper bounds are `tz_distZ_le_sqrt` and `tz_distX_le_sqrt`. -/
theorem tz_sqrt_le_distLB (m : ℕ) :
    Real.sqrt (tzNumQubits m : ℝ) / 4096 ≤ (tzDistLB m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [tzNumQubits, tzBaseRank, zero_mul, tzDistLB, Nat.zero_div, Nat.cast_zero]
    have hr0 : (tzRawCheckFin 0).rank = 0 := by
      have h := Matrix.rank_le_card_width (tzRawCheckFin 0)
      rw [Fintype.card_fin] at h
      omega
    rw [hr0]
    simp only [mul_zero, add_zero, Nat.cast_zero, Real.sqrt_zero, zero_div, le_refl]
  · set n := m * tzDegree
    have hn_ge : 8192 ≤ n :=
      calc 8192 ≤ 1 * tzDegree := by simpa only [one_mul] using tzDegree_ge_8192
        _ ≤ m * tzDegree := Nat.mul_le_mul_right tzDegree hm
    have hsqrt : Real.sqrt (tzNumQubits m : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hN : tzNumQubits m ≤ 2 * n ^ 2 := (tzNumQubits_bounds m).2
      cast_nlinarith
    have hdiv_nat : 3 * n ≤ 8192 * tzDistLB m := by
      have hdm : n = 2048 * (n / 2048) + n % 2048 := (Nat.div_add_mod n 2048).symm
      have hmod : n % 2048 < 2048 := Nat.mod_lt n (by norm_num)
      change 3 * n ≤ 8192 * (n / 2048)
      omega
    cast_linarith

/-- For `m ≥ 1` the base code has a nonzero codeword. Its weight is at most the length
`m * tzDegree`, hence at most `√(tzNumQubits m)`. -/
private theorem exists_mem_tillichZemorBase_le_sqrt (m : ℕ) (hm : 1 ≤ m) :
    ∃ u ∈ parityCheckCode (tillichZemorBase m), u ≠ 0 ∧
      (hammingNorm u : ℝ) ≤ Real.sqrt (tzNumQubits m : ℝ) := by
  have hne : parityCheckCode (tillichZemorBase m) ≠ ⊥ := by
    intro hbot
    have hn : 0 < m * tzDegree := Nat.mul_pos hm (lt_trans (by decide) tzDegree_ge)
    have h1 := finrank_parityCheckCode_add_rank (tillichZemorBase m)
    have h2 := Matrix.rank_le_card_height (tillichZemorBase m)
    have h3 := tzBaseRank_mul_three_le m
    rw [hbot, finrank_bot, Fintype.card_fin] at h1
    rw [Fintype.card_fin] at h2
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨u, hu, hu0, Real.le_sqrt_of_sq_le ?_⟩
  have hle : hammingNorm u ≤ m * tzDegree := by
    simpa only [Fintype.card_fin] using hammingNorm_le_card_fintype (x := u)
  exact_mod_cast (Nat.pow_le_pow_left hle 2).trans (tzNumQubits_bounds m).1

/-- **`O(√N)` upper bound on the `Z`-check (`X`-logical) distance**: for `m ≥ 1`, some nontrivial
`X`-type logical vector has Hamming weight at most `√(tzNumQubits m)`. With `tz_distZ` and
`tz_sqrt_le_distLB`, the minimum weight of such a vector is `Θ(√N)`. -/
theorem tz_distZ_le_sqrt (m : ℕ) (hm : 1 ≤ m) :
    ∃ v ∈ parityCheckCode (tzHZ m), v ∉ LinearMap.range (tzHX m)ᵀ.mulVecLin ∧
      (hammingNorm v : ℝ) ≤ Real.sqrt (tzNumQubits m : ℝ) := by
  obtain ⟨u, hu, hu0, hle⟩ := exists_mem_tillichZemorBase_le_sqrt m hm
  obtain ⟨v, hv, hnt, hwt⟩ := hgpFin_self_exists_logicalX hu hu0
  exact ⟨v, hv, hnt, hwt ▸ hle⟩

/-- **`O(√N)` upper bound on the `X`-check (`Z`-logical) distance**: for `m ≥ 1`, some nontrivial
`Z`-type logical vector has Hamming weight at most `√(tzNumQubits m)`. With `tz_distX` and
`tz_sqrt_le_distLB`, the minimum weight of such a vector is `Θ(√N)`. -/
theorem tz_distX_le_sqrt (m : ℕ) (hm : 1 ≤ m) :
    ∃ v ∈ parityCheckCode (tzHX m), v ∉ LinearMap.range (tzHZ m)ᵀ.mulVecLin ∧
      (hammingNorm v : ℝ) ≤ Real.sqrt (tzNumQubits m : ℝ) := by
  obtain ⟨u, hu, hu0, hle⟩ := exists_mem_tillichZemorBase_le_sqrt m hm
  obtain ⟨v, hv, hnt, hwt⟩ := hgpFin_self_exists_logicalZ hu hu0
  exact ⟨v, hv, hnt, hwt ▸ hle⟩

end TillichZemorFamily

end Cslib.Code
