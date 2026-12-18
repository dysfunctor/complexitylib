/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Lattice.QaryKernel
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Inverting LWE with a short basis of the `q`-ary kernel lattice

Let `b = A s + e` be `N` LWE samples over `ZMod q`, with `A : Matrix (Fin N) (Fin k) (ZMod q)`
and an integer error vector `e`. Every `z` in the `q`-ary kernel lattice
`Λ^⊥(Aᵀ) = { z ∈ ℤ ^ N : Aᵀ z ≡ 0 (mod q) }` (`Cslib.Crypto.InKernelLattice`) annihilates the
secret part: `⟨z, b⟩ ≡ ⟨z, e⟩ (mod q)` (`dotProduct_sample_eq`). If `2 |⟨z, e⟩| < q`, the centered
representative of `⟨z, b⟩` is exactly `⟨z, e⟩` (`kernelResidue_sample_eq`). For `N` kernel vectors
forming the rows of a nonsingular integer matrix `Z`, the residues are `Z e`; inverting `Z` over
`ℚ` and rounding recovers `e` (`kernelErrorEstimate_sample_eq`), and then `s` is the unique
preimage of `b - e` when `s ↦ A s` is injective (`kernelInversion_sample_eq`). This is the
integer-error form of the algebraic core of the proof of Theorem C of [AnthropicLattices2026P03],
Section 19.1, which uses a short kernel family as the trapdoor of the inversion algorithm that the
paper attributes to Peikert (2009), Section 4.2.3.

The failure event is contained in the union of the wrap-around events `q ≤ 2 |⟨z_j, e⟩|`, so for
any error law the failure probability is at most the sum of the per-row wrap-around probabilities
(`kernelInversion_failure_le_sum` for integer errors, `kernelInversion_failure_le_sum_zmod` for
errors drawn over `ZMod q`).

## Scope

* **Deterministic algebra and union bounds**: the statements hold for every error vector and every
  error law. They do not compute the tail of `⟨z_j, e⟩` for discrete Gaussian errors. That
  instantiation, the `2 ^ (-N / 8)` bound on random matrices of Lemma 19.1 of
  [AnthropicLattices2026P03], and the efficiency of the inversion map are later layers of the
  integration tracked in #16720.
* **Model**: errors are integers (or `ZMod q` centered representatives) and samples live in
  `ZMod q`, as in `Cslib.Crypto.LWE`. This is a deviation from [AnthropicLattices2026P03], which
  works on the real torus `ℝ / ℤ` with real-valued errors `e' = e - u` from truncated samples;
  transferring between the torus model (where scaling by `q` introduces a rounding term) and this
  integer-error model is not proved in this module and is tracked in #16720.
* `kernelInversion` is noncomputable: it reads off the secret with `Function.invFun`. Solving the
  linear system modulo `q` efficiently is not part of this module.

## Main definitions

* `Cslib.Crypto.LWE.kernelResidue`: the centered representative of `⟨z, b⟩` modulo `q`.
* `Cslib.Crypto.LWE.kernelErrorEstimate`: the rounded solution `Z⁻¹ r` of the residue system.
* `Cslib.Crypto.LWE.kernelInversion`: the secret read off from `b` minus the error estimate.

## Main results

* `Cslib.Crypto.LWE.dotProduct_sample_eq`: kernel vectors annihilate the secret part of a sample.
* `Cslib.Crypto.LWE.kernelResidue_sample_eq`, `Cslib.Crypto.LWE.kernelErrorEstimate_sample_eq`:
  exact recovery of each `⟨z_j, e⟩` and of `e` when no inner product wraps around.
* `Cslib.Crypto.LWE.kernelInversion_sample_eq`: exact recovery of the secret under the
  inner-product condition.
* `Cslib.Crypto.LWE.kernelInversion_failure_le_sum`: union bound on the failure probability for an
  arbitrary integer error law.
* `Cslib.Crypto.LWE.kernelInversion_sample_eq_zmod`,
  `Cslib.Crypto.LWE.kernelInversion_failure_le_sum_zmod`: the same for errors over `ZMod q`, as
  drawn by the error law of `Cslib.Crypto.LWE.realGame`.

## References

* [Anthropic, *A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small
  noise rates*][AnthropicLattices2026P03], Theorem C (p. 54) and its proof in Section 19.1
  (pp. 77–78)
-/

public section

namespace Cslib.Crypto.LWE

open Matrix

variable {N k q : ℕ}

/-- The kernel residue of `b` along `z`: the centered representative in `(-q / 2, q / 2]` of
`⟨z, b⟩ ∈ ZMod q`. -/
@[expose] def kernelResidue (z : Fin N → ℤ) (b : Fin N → ZMod q) : ℤ :=
  ((fun i => (z i : ZMod q)) ⬝ᵥ b).valMinAbs

/-- The error estimate of the inversion algorithm: the residues `r_j = kernelResidue (Z j) b`
solve `Z e = r` over `ℚ`, and the estimate is the coordinatewise rounding of `Z⁻¹ r`. -/
@[expose] noncomputable def kernelErrorEstimate (Z : Matrix (Fin N) (Fin N) ℤ)
    (b : Fin N → ZMod q) : Fin N → ℤ := fun i =>
  round (((Z.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun j => (kernelResidue (Z j) b : ℚ)) i)

/-- The inversion algorithm: a secret `s` with `A s = b - e`, where `e` is the error estimate. -/
@[expose] noncomputable def kernelInversion (A : Matrix (Fin N) (Fin k) (ZMod q))
    (Z : Matrix (Fin N) (Fin N) ℤ) (b : Fin N → ZMod q) : Fin k → ZMod q :=
  Function.invFun A.mulVec (b - fun i => (kernelErrorEstimate Z b i : ZMod q))

/-- A vector of `Λ^⊥(Aᵀ)` annihilates the secret part of an LWE sample:
`⟨z, A s + e⟩ ≡ ⟨z, e⟩ (mod q)`. -/
theorem dotProduct_sample_eq {A : Matrix (Fin N) (Fin k) (ZMod q)} {z : Fin N → ℤ}
    (hz : InKernelLattice Aᵀ z) (s : Fin k → ZMod q) (e : Fin N → ℤ) :
    (fun i => (z i : ZMod q)) ⬝ᵥ (A *ᵥ s + fun i => (e i : ZMod q)) = ((z ⬝ᵥ e : ℤ) : ZMod q) := by
  have hzero : (fun i => (z i : ZMod q)) ⬝ᵥ (A *ᵥ s) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
    exact (congrArg (· ⬝ᵥ s) hz).trans (zero_dotProduct s)
  rw [dotProduct_add, hzero, zero_add]
  simp only [dotProduct, Int.cast_sum, Int.cast_mul]

/-- If `⟨z, e⟩` does not wrap around modulo `q`, the kernel residue of a sample is exactly
`⟨z, e⟩`. -/
theorem kernelResidue_sample_eq [NeZero q] {A : Matrix (Fin N) (Fin k) (ZMod q)} {z : Fin N → ℤ}
    (hz : InKernelLattice Aᵀ z) (s : Fin k → ZMod q) (e : Fin N → ℤ)
    (hsmall : 2 * |z ⬝ᵥ e| < q) :
    kernelResidue z (A *ᵥ s + fun i => (e i : ZMod q)) = z ⬝ᵥ e := by
  rw [kernelResidue, dotProduct_sample_eq hz s e, ZMod.valMinAbs_spec]
  have hlo := neg_abs_le (z ⬝ᵥ e)
  have hhi := le_abs_self (z ⬝ᵥ e)
  exact ⟨rfl, by linarith, by linarith⟩

/-- If no row of a nonsingular kernel matrix `Z` wraps around, the error estimate of a sample is
exactly its error. -/
theorem kernelErrorEstimate_sample_eq [NeZero q] {A : Matrix (Fin N) (Fin k) (ZMod q)}
    {Z : Matrix (Fin N) (Fin N) ℤ} (hZ : ∀ j, InKernelLattice Aᵀ (Z j)) (hdet : Z.det ≠ 0)
    (s : Fin k → ZMod q) (e : Fin N → ℤ) (hsmall : ∀ j, 2 * |Z j ⬝ᵥ e| < q) :
    kernelErrorEstimate Z (A *ᵥ s + fun i => (e i : ZMod q)) = e := by
  let Zq : Matrix (Fin N) (Fin N) ℚ := Z.map (Int.cast : ℤ → ℚ)
  have hres : (fun j => (kernelResidue (Z j) (A *ᵥ s + fun i => (e i : ZMod q)) : ℚ)) =
      Zq *ᵥ fun i => (e i : ℚ) := funext fun j => by
    rw [kernelResidue_sample_eq (hZ j) s e (hsmall j)]
    simp [Zq, mulVec, dotProduct]
  have hunit : IsUnit Zq.det := by
    rw [isUnit_iff_ne_zero, show Zq.det = ((Z.det : ℤ) : ℚ) from
      ((Int.castRingHom ℚ).map_det Z).symm]
    exact_mod_cast hdet
  funext i
  rw [kernelErrorEstimate, hres, mulVec_mulVec, nonsing_inv_mul _ hunit, one_mulVec, round_intCast]

/-- Secret recovery: if `s ↦ A s` is injective, the rows of a nonsingular `Z` lie in
`Λ^⊥(Aᵀ)`, and no `⟨Z j, e⟩` wraps around modulo `q`, the inversion algorithm returns the secret
of the sample `A s + e`. -/
theorem kernelInversion_sample_eq [NeZero q] {A : Matrix (Fin N) (Fin k) (ZMod q)}
    (hA : Function.Injective A.mulVec) {Z : Matrix (Fin N) (Fin N) ℤ}
    (hZ : ∀ j, InKernelLattice Aᵀ (Z j)) (hdet : Z.det ≠ 0) (s : Fin k → ZMod q)
    (e : Fin N → ℤ) (hsmall : ∀ j, 2 * |Z j ⬝ᵥ e| < q) :
    kernelInversion A Z (A *ᵥ s + fun i => (e i : ZMod q)) = s := by
  rw [kernelInversion, kernelErrorEstimate_sample_eq hZ hdet s e hsmall, add_sub_cancel_right]
  exact Function.leftInverse_invFun hA s

/-- Union bound: for any law `μ` of the error vector, the inversion algorithm fails on
`A s + e` with probability at most the sum over the rows `j` of the probabilities that
`⟨Z j, e⟩` wraps around modulo `q`. -/
theorem kernelInversion_failure_le_sum [NeZero q] {A : Matrix (Fin N) (Fin k) (ZMod q)}
    (hA : Function.Injective A.mulVec) {Z : Matrix (Fin N) (Fin N) ℤ}
    (hZ : ∀ j, InKernelLattice Aᵀ (Z j)) (hdet : Z.det ≠ 0) (s : Fin k → ZMod q)
    (μ : PMF (Fin N → ℤ)) :
    μ.toOuterMeasure {e | kernelInversion A Z (A *ᵥ s + fun i => (e i : ZMod q)) ≠ s} ≤
      ∑ j, μ.toOuterMeasure {e | (q : ℤ) ≤ 2 * |Z j ⬝ᵥ e|} := by
  refine (MeasureTheory.measure_mono fun e he => ?_).trans
    (MeasureTheory.measure_iUnion_fintype_le μ.toOuterMeasure _)
  by_contra hnot
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
  exact he (kernelInversion_sample_eq hA hZ hdet s e hnot)

/-- Secret recovery for an error vector over `ZMod q`, as drawn by an error law of
`Cslib.Crypto.LWE.realGame`: the condition is on the centered representatives of the errors. -/
theorem kernelInversion_sample_eq_zmod [NeZero q] {A : Matrix (Fin N) (Fin k) (ZMod q)}
    (hA : Function.Injective A.mulVec) {Z : Matrix (Fin N) (Fin N) ℤ}
    (hZ : ∀ j, InKernelLattice Aᵀ (Z j)) (hdet : Z.det ≠ 0) (s : Fin k → ZMod q)
    (e : Fin N → ZMod q) (hsmall : ∀ j, 2 * |Z j ⬝ᵥ fun i => (e i).valMinAbs| < q) :
    kernelInversion A Z (A *ᵥ s + e) = s := by
  have he : e = fun i => (((e i).valMinAbs : ℤ) : ZMod q) :=
    funext fun i => (e i).coe_valMinAbs.symm
  rw [he]
  exact kernelInversion_sample_eq hA hZ hdet s _ hsmall

/-- Union bound for an error law over `ZMod q`: the failure probability is at most the sum over
the rows `j` of the probabilities that `⟨Z j, e⟩` of the centered errors wraps around. -/
theorem kernelInversion_failure_le_sum_zmod [NeZero q] {A : Matrix (Fin N) (Fin k) (ZMod q)}
    (hA : Function.Injective A.mulVec) {Z : Matrix (Fin N) (Fin N) ℤ}
    (hZ : ∀ j, InKernelLattice Aᵀ (Z j)) (hdet : Z.det ≠ 0) (s : Fin k → ZMod q)
    (errorLaw : PMF (Fin N → ZMod q)) :
    errorLaw.toOuterMeasure {e | kernelInversion A Z (A *ᵥ s + e) ≠ s} ≤
      ∑ j, errorLaw.toOuterMeasure {e | (q : ℤ) ≤ 2 * |Z j ⬝ᵥ fun i => (e i).valMinAbs|} := by
  refine (MeasureTheory.measure_mono fun e he => ?_).trans
    (MeasureTheory.measure_iUnion_fintype_le errorLaw.toOuterMeasure _)
  by_contra hnot
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
  exact he (kernelInversion_sample_eq_zmod hA hZ hdet s e hnot)

/-- Concrete witness (`N = 2`, `k = 1`, `q = 17`): the kernel rows `(3, -1)` and `(2, 5)` of
`Λ^⊥(Aᵀ)` for `A = (1, 3)ᵀ` form a nonsingular matrix (`det = 17`), and the signed error
`(1, -1)` gives residues `4` and `-3`, from which the secret `5` is recovered. -/
private example :
    let A : Matrix (Fin 2) (Fin 1) (ZMod 17) := !![1; 3]
    let Z : Matrix (Fin 2) (Fin 2) ℤ := !![3, -1; 2, 5]
    let e : Fin 2 → ℤ := ![1, -1]
    kernelResidue (Z 0) (A *ᵥ ![5] + fun i => (e i : ZMod 17)) = 4 ∧
      kernelResidue (Z 1) (A *ᵥ ![5] + fun i => (e i : ZMod 17)) = -3 ∧
      kernelInversion A Z (A *ᵥ ![5] + fun i => (e i : ZMod 17)) = ![5] := by
  intro A Z e
  have hA : Function.Injective A.mulVec := fun s t h => funext fun i => by
    fin_cases i
    simpa [A, Matrix.mulVec, dotProduct] using congrFun h 0
  have hZ : ∀ j, InKernelLattice Aᵀ (Z j) := by decide
  have hdet : Z.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    decide
  refine ⟨by decide, by decide, kernelInversion_sample_eq hA hZ hdet ![5] e (by decide)⟩

end Cslib.Crypto.LWE
