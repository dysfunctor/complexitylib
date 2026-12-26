/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Computability.Communication.SignRank
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticForm
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Computability.Communication.Forster
import CslibFrontier.Foundations.BooleanAnalysis.QuadraticFormRank
import Mathlib.Tactic.Positivity

/-!
# Spectral, Frobenius, and sign-rank bounds for quadratic forms over `𝔽₂`

For a quadratic form `BitString.quadForm Q` over `𝔽₂` and a coordinate cut `X : Set ι`, writing each
input via `Equiv.piEquivPiSubtypeProd` across `(X, Xᶜ)` decomposes `Q(x)` into diagonal terms on `X`
and `Xᶜ` plus the bilinear cross-term `(Q + Qᵀ)[X, Xᶜ]` of rank `(Q + Qᵀ).cutRank X`.

For a real matrix `P = U_mat * V_mat` factoring through `κ`, its rank is at most `|κ|`.
The real-rank Lindsey bound therefore controls the Frobenius inner product of `P` with
the sign matrix of the quadratic form. The resulting estimate only needs the norm of the
product. Taking a single intermediate state gives the bilinear operator-norm bound, which
combines with Forster's theorem to give `2 ^ (Q + Qᵀ).cutRank X ≤ signRank(Q_{X, Xᶜ})²`.

## Main results

* `Cslib.Communication.abs_sum_mul_signMatrix_quadForm_le`: spectral bilinear bound for quadratic
  form sign matrices across `(X, Xᶜ)`.
* `Cslib.Communication.two_pow_cutRank_le_signRank_quadForm_sq`: Forster sign-rank lower bound from
  polar cut rank.
* `Cslib.Communication.sq_sum_mul_signMatrix_quadForm_le_card_of_mul`: low-rank Frobenius inner
  product bound against quadratic form sign matrices.

## References

* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002]
* [S. Jukna, *Extremal Combinatorics*, Ch. 14][Jukna2011]
* [A. A. Sherstov, P. Wu, *Near-Optimal Lower Bounds on the Threshold Degree and Sign-Rank of
  AC⁰*, Theorem A.2][SherstovWu2019]
-/

public section

namespace Cslib.Communication

open Set Matrix
open scoped Finset

open Classical in
/-- **Low-rank Frobenius bilinear bound against quadratic forms.** If `P_mat = U_mat * V_mat`
factors through a finite index type `κ`, then across any coordinate cut `X : Set ι`, the inner
product of `P_mat` with the `±1` sign matrix `M` of `BitString.quadForm Q` satisfies
`(∑_{a, b} M_{a, b} P_{a, b})² · 2 ^ (Q + Qᵀ).cutRank X ≤ |κ| · 2 ^ |ι| · ∑_{a, b} P_{a, b}²`. -/
theorem sq_sum_mul_signMatrix_quadForm_le_card_of_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (U_mat : Matrix (X → Bool) κ ℝ) (V_mat : Matrix κ (↥Xᶜ → Bool) ℝ) :
    (∑ a, ∑ b,
        signMatrix ℝ (fun a' b' =>
          BitString.quadForm Q ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (a', b')))
          a b * (U_mat * V_mat) a b) ^ 2 *
      (2 : ℝ) ^ (Q + Qᵀ).cutRank X ≤
      (Fintype.card κ : ℝ) * (2 : ℝ) ^ Fintype.card ι *
        ∑ a, ∑ b, (U_mat * V_mat) a b ^ 2 := by
  cases Subsingleton.elim ‹DecidableEq ι› (fun a b => Classical.propDecidable (a = b))
  simp only [signMatrix_apply_eq_signVal]
  refine (BitString.sq_sum_signVal_quadForm_mul_le_rank Q X (U_mat * V_mat)).trans ?_
  have hr := (rank_mul_le_left U_mat V_mat).trans U_mat.rank_le_card_width
  gcongr

open Classical in
/-- **Bilinear operator-norm bound for quadratic-form sign matrices.** Across any coordinate cut
`X : Set ι`, the `±1` sign matrix `M` of `BitString.quadForm Q` satisfies
`|∑ a, ∑ b, p_vec a * M a b * q_vec b| ≤
  √(2 ^ |ι| / 2 ^ (Q + Qᵀ).cutRank X) * ‖p_vec‖₂ * ‖q_vec‖₂`. -/
theorem abs_sum_mul_signMatrix_quadForm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι)
    (p_vec : (X → Bool) → ℝ) (q_vec : (↥Xᶜ → Bool) → ℝ) :
    |∑ a, ∑ b, p_vec a *
        signMatrix ℝ (fun a' b' =>
          BitString.quadForm Q ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (a', b')))
          a b * q_vec b| ≤
      √((2 : ℝ) ^ Fintype.card ι / (2 : ℝ) ^ (Q + Qᵀ).cutRank X) *
        √(∑ a, p_vec a ^ 2) * √(∑ b, q_vec b ^ 2) := by
  have h := sq_sum_mul_signMatrix_quadForm_le_card_of_mul Q X
    (Matrix.of fun a (_ : Unit) => p_vec a) (Matrix.of fun _ b => q_vec b)
  have hnorm : (∑ a, ∑ b, (p_vec a * q_vec b) ^ 2) =
      (∑ a, p_vec a ^ 2) * ∑ b, q_vec b ^ 2 := by
    rw [Finset.sum_mul_sum]
    simp_rw [mul_pow]
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_unique, Fintype.card_unit,
    Nat.cast_one, one_mul, hnorm] at h
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

open Classical in
/-- **Sign-rank lower bound for quadratic forms via Forster and Lindsey.** For any quadratic form
`BitString.quadForm Q` over `𝔽₂` and any coordinate cut `X : Set ι`, the sign-rank across `(X, Xᶜ)`
satisfies `2 ^ (Q + Qᵀ).cutRank X ≤ signRank ^ 2`. -/
theorem two_pow_cutRank_le_signRank_quadForm_sq {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι) :
    2 ^ (Q + Qᵀ).cutRank X ≤
      signRank (fun (a : X → Bool) (b : ↥Xᶜ → Bool) =>
        BitString.quadForm Q
          ((Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm (a, b))) ^ 2 := by
  let glue := (Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool).symm
  let f : (X → Bool) → (↥Xᶜ → Bool) → Bool := fun a b => BitString.quadForm Q (glue (a, b))
  set M := signMatrix ℝ f
  have hforster := mul_sqrt_card_mul_card_le_mul_signRank f M
    (μ := 1) (lam := √((2 : ℝ) ^ Fintype.card ι / (2 : ℝ) ^ (Q + Qᵀ).cutRank X))
    (fun a b => by
      simp only [M, signMatrix_apply]
      by_cases hfab : f a b = true <;> simp only [hfab, ↓reduceIte] <;> norm_num)
    (abs_sum_mul_signMatrix_quadForm_le Q X)
  have hsq := pow_le_pow_left₀ (by positivity) hforster 2
  have hcard_prod : (Fintype.card (X → Bool) : ℝ) * Fintype.card (↥Xᶜ → Bool) =
      (2 : ℝ) ^ Fintype.card ι := by
    have h := Fintype.card_congr glue
    rw [Fintype.card_prod, Fintype.card_fun (α := ι), Fintype.card_bool] at h
    exact_mod_cast h
  rw [one_mul, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity), hcard_prod,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hsq
  exact_mod_cast le_of_mul_le_mul_left hsq (by positivity : (0 : ℝ) < 2 ^ Fintype.card ι)

end Cslib.Communication
