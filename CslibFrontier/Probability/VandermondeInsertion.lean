/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.InsertionCount
public import CslibFrontier.Probability.FlagInsertion

/-!
# Insertion along the Vandermonde curve

For the Vandermonde curve `v(t) = (1, t, …, t^{b-1})` the retained basis is the standard basis, so
[OpenAI2026HamiltonianPermanent, Lemma 9.4] reads: for finitely many tests and `ε > 0`, some
pairwise distinct parameters `t_k` avoiding a finite set satisfy
`dim_*(Σ_k v(t_k) H_k) ≥ Σ_{j < b} dim_* D_{j+1} - ε`, the expected count `𝔼 min(b, S)` of the
insertion sum (`Cslib.SubspaceExpr.DimCalculus.vandermonde_insertion`).

The column rank `dim_*(Σ_i v(t_i) H_i)` does not depend on the order in which the columns are
listed (`Cslib.SubspaceExpr.dim_addImg_comp_perm`) and is monotone in the events
(`Cslib.SubspaceExpr.dim_addImg_mono`).

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 9.4][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.SubspaceExpr

variable {K J : Type} [Field K]

/-- The Vandermonde column `(1, t, …, t^{b-1})`. -/
@[expose] def vand (b : ℕ) (t : K) : Fin b → K := fun r => t ^ (r : ℕ)

/-- The standard basis vectors as curve coefficients, zero beyond `b`. -/
@[expose] def vandCoef (b : ℕ) (h : ℕ) : Fin b → K :=
  if hh : h < b then Pi.single ⟨h, hh⟩ 1 else 0

theorem vandCoef_of_lt {b : ℕ} (j : Fin b) : vandCoef (K := K) b j = Pi.single j 1 := by
  simp [vandCoef, j.isLt]

theorem vPoly_vandCoef {b : ℕ} (t : K) : vPoly (vandCoef b) (b - 1) t = vand b t := by
  funext r
  simp only [vPoly, Finset.sum_apply, Pi.smul_apply, vandCoef, vand, smul_eq_mul]
  rw [Finset.sum_eq_single (r : ℕ)]
  · simp [r.isLt]
  · intro h _ hhr
    by_cases hh : h < b
    · simp [hh, Fin.ext_iff, Ne.symm hhr]
    · simp [hh]
  · intro hr
    exfalso
    exact hr (mem_range.mpr (by have := r.isLt; omega))

theorem retained_vandCoef (b : ℕ) :
    Retained (vandCoef (K := K) b) fun j : Fin b => (j : ℕ) := by
  intro j h hh
  have hb : h < b := hh.trans j.isLt
  refine ⟨Pi.single ⟨h, hb⟩ 1, fun i hi => ?_, ?_⟩
  · have : (⟨h, hb⟩ : Fin b) ≠ i := fun he => by
      rw [← he] at hi
      exact absurd (Fin.le_def.mp hi) (by simp; omega)
    simp [Ne.symm this]
  · rw [Finset.sum_eq_single ⟨h, hb⟩ (fun i _ hi => by simp [hi]) (by simp)]
    simp [vandCoef, hb]

/-- **Insertion along the Vandermonde curve** [OpenAI2026HamiltonianPermanent, Lemma 9.4]. -/
theorem DimCalculus.vandermonde_insertion [Infinite K] (D : DimCalculus K J) (b : ℕ) {ι : Type}
    [Finite ι] (N : ℕ) (H : ι → Fin N → PPExpr K J Unit) {ε : ℝ} (hε : 0 < ε) (A : Finset K) :
    ∃ t : Fin N → K, Function.Injective t ∧ (∀ k, t k ∉ A) ∧ ∀ i,
      ∑ j : Fin b, D.dim (thresholds (m := b) (H i) j) - ε ≤
        D.dim (PPExpr.addImg (PPExpr.zero (Fin b)) (H i) fun k => vand b (t k)) := by
  obtain ⟨t, ht, hA, hdim⟩ := D.insertion (c := vandCoef b) (d := b - 1)
    (hidx := fun j : Fin b => (j : ℕ))
    (fun j => by have := j.isLt; omega) (retained_vandCoef b) N
    (fun _ : ι => PPExpr.zero (Fin b)) H ε hε A
  refine ⟨t, ht, hA, fun i => ?_⟩
  have h1 := hdim i
  simp only [vPoly_vandCoef] at h1
  have hc : (fun j : Fin b => vandCoef (K := K) b (j : ℕ)) = fun j => Pi.single j 1 :=
    funext vandCoef_of_lt
  rw [hc, dim_addImg_single] at h1
  exact h1

end Cslib.SubspaceExpr
