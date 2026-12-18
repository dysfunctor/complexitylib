/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.Linarith

/-!
# Courant–Fischer–Weyl min-max theorem, Cauchy interlacing, and Weyl's inequalities

This module formalizes the variational spectral theory of finite-dimensional Hermitian matrices
over any `[RCLike 𝕜]` (covering both `ℝ` and `ℂ` simultaneously) directly on Mathlib's descending
eigenvalue enumeration `Matrix.IsHermitian.eigenvalues₀`:

1. **Courant–Fischer–Weyl variational principle** ([Fischer1905], [Courant1920], [Weyl1912]):
   upper and lower Rayleigh-quotient bounds and attaining subspaces for every eigenvalue
   `hA.eigenvalues₀ k` (`exists_ne_zero_re_inner_le_eigenvalues₀`, `exists_finrank_eq_le_re_inner`,
   `exists_ne_zero_eigenvalues₀_le_re_inner`, `exists_finrank_eq_re_inner_le`).
2. **Cauchy interlacing theorem** ([Cauchy1829], [Fischer1905]): for any isometric compression
   `Vᴴ * A * V` with `Vᴴ * V = 1` (`cauchyInterlacing_isometry`) and, as an immediate corollary,
   any principal submatrix `A.submatrix f f` for an embedding `f : m ↪ n`
   (`cauchyInterlacing_submatrix`),
   `λ_{k + (|n| - |m|)}(A) ≤ λ_k(B) ≤ λ_k(A)`.
3. **Weyl's additive, monotonicity, and operator-norm perturbation inequalities** ([Weyl1912]):
   `λ_{i + j}(A + B) ≤ λ_i(A) + λ_j(B)` (`weyl_add_le`),
   `λ_i(A) + λ_j(B) ≤ λ_{i + j - (|n| - 1)}(A + B)` (`weyl_le_add`),
   Loewner monotonicity `λ_k(A) ≤ λ_k(B)` when `(B - A).PosSemidef` (`weyl_mono_of_posSemidef`),
   and spectral stability `|λ_k(A + B) - λ_k(A)| ≤ M` (`weyl_abs_sub_le`,
   `weyl_abs_sub_le_of_eigenvalues₀`).

This fills the spectral-interlacing gap noted in
`CslibFrontier.Foundations.BooleanAnalysis.Hypercube` (where Huang's sensitivity theorem had to
replace Cauchy interlacing by a manual dimension count).

## Scope

This module proves finite-dimensional variational eigenvalue characterizations, Cauchy interlacing
for isometric compressions and principal submatrices, and Weyl's additive/monotonicity/perturbation
inequalities for Hermitian matrices over `[RCLike 𝕜]`. It does not formalize Hoffman–Wielandt
Frobenius-norm matching or Lidskii–Wielandt majorization inequalities.

## Main results

* `Matrix.card_le_of_conjTranspose_mul_eq_one`: an isometry `V : Matrix n m 𝕜` (`Vᴴ * V = 1`)
  forces `Fintype.card m ≤ Fintype.card n`.
* `Matrix.IsHermitian.exists_ne_zero_re_inner_le_eigenvalues₀`,
  `Matrix.IsHermitian.exists_finrank_eq_le_re_inner`,
  `Matrix.IsHermitian.exists_ne_zero_eigenvalues₀_le_re_inner`,
  `Matrix.IsHermitian.exists_finrank_eq_re_inner_le`: Courant–Fischer–Weyl min-max principle.
* `Matrix.IsHermitian.cauchyInterlacing_isometry`,
  `Matrix.IsHermitian.cauchyInterlacing_submatrix`: Cauchy interlacing theorems.
* `Matrix.IsHermitian.weyl_add_le`, `Matrix.IsHermitian.weyl_le_add`,
  `Matrix.IsHermitian.weyl_mono_of_posSemidef`, `Matrix.IsHermitian.weyl_abs_sub_le`,
  `Matrix.IsHermitian.weyl_abs_sub_le_of_eigenvalues₀`: Weyl's eigenvalue inequalities.

## References

* [A.-L. Cauchy, *Sur l'équation à l'aide de laquelle on détermine les inégalités séculaires des
  mouvements des planètes*][Cauchy1829]
* [E. Fischer, *Über quadratische Formen mit reellen Koeffizienten*][Fischer1905]
* [H. Weyl, *Das asymptotische Verteilungsgesetz der Eigenwerte linearer partieller
  Differentialgleichungen*][Weyl1912]
* [R. Courant, *Über die Eigenwerte bei den Differentialgleichungen der mathematischen
  Physik*][Courant1920]
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace
open Finset

namespace Matrix

section IsometryCard

variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- An isometric matrix `V : Matrix n m 𝕜` (`Vᴴ * V = 1`) induces an injective map on column
spaces, forcing `Fintype.card m ≤ Fintype.card n`. -/
theorem card_le_of_conjTranspose_mul_eq_one {V : Matrix n m 𝕜} (hV : Vᴴ * V = 1) :
    Fintype.card m ≤ Fintype.card n := by
  classical
  have hinj : Function.Injective (toEuclideanLin V) := by
    intro u₁ u₂ h
    apply WithLp.ofLp_injective 2
    have h1 : (Vᴴ * V) *ᵥ u₁.ofLp = (Vᴴ * V) *ᵥ u₂.ofLp := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congrArg (Vᴴ *ᵥ ·) (congrArg WithLp.ofLp h)
    simpa [hV] using h1
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [finrank_euclideanSpace] using hle

end IsometryCard

namespace IsHermitian

section Variational

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
variable {A B : Matrix n n 𝕜}

/-- The `Fin (Fintype.card n)`-indexed orthonormal eigenvector basis matching `hA.eigenvalues₀`. -/
private noncomputable def eigenBasis₀ (hA : A.IsHermitian) :
    OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n) :=
  (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace

private theorem norm_sq_eq_sum_repr (hA : A.IsHermitian) (v : EuclideanSpace 𝕜 n) :
    ‖v‖ ^ 2 = ∑ j : Fin (Fintype.card n), ‖(eigenBasis₀ hA).repr v j‖ ^ 2 := by
  rw [← (eigenBasis₀ hA).repr.norm_map v, EuclideanSpace.norm_sq_eq]

private theorem re_inner_toEuclideanLin_eq_sum (hA : A.IsHermitian) (v : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 =
      ∑ j : Fin (Fintype.card n),
        hA.eigenvalues₀ j * ‖(eigenBasis₀ hA).repr v j‖ ^ 2 :=
  (isSymmetric_toEuclideanLin_iff.mpr hA).re_inner_apply_self_eq_sum_eigenvalues
    finrank_euclideanSpace v

/-- Eigenvector span selected by a predicate `P` on `Fin (Fintype.card n)`. -/
private noncomputable def eigSpan (hA : A.IsHermitian) (P : Fin (Fintype.card n) → Prop) :
    Submodule 𝕜 (EuclideanSpace 𝕜 n) :=
  Submodule.span 𝕜 (Set.range fun j : {j : Fin (Fintype.card n) // P j} => eigenBasis₀ hA j.val)

private theorem finrank_eigSpan (hA : A.IsHermitian) (P : Fin (Fintype.card n) → Prop)
    [DecidablePred P] :
    Module.finrank 𝕜 (eigSpan hA P) = Fintype.card {j : Fin (Fintype.card n) // P j} := by
  have hli : LinearIndependent 𝕜
      (fun j : {j : Fin (Fintype.card n) // P j} => eigenBasis₀ hA j.val) :=
    (eigenBasis₀ hA).toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  exact finrank_span_eq_card hli

private theorem repr_eigSpan_eq_zero (hA : A.IsHermitian) (P : Fin (Fintype.card n) → Prop)
    {v : EuclideanSpace 𝕜 n} (hv : v ∈ eigSpan hA P) {j : Fin (Fintype.card n)} (hj : ¬ P j) :
    (eigenBasis₀ hA).repr v j = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨⟨i, hi⟩, rfl⟩
    have hji : j ≠ i := fun heq => hj (heq ▸ hi)
    simp [hji]
  · simp
  · intro x y _ _ hx hy
    simp [hx, hy]
  · intro c x _ hx
    simp [hx]

private theorem re_inner_le_of_mem_eigSpan_ge (hA : A.IsHermitian) (k : Fin (Fintype.card n))
    {v : EuclideanSpace 𝕜 n} (hv : v ∈ eigSpan hA (fun j => k ≤ j)) :
    RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 ≤ hA.eigenvalues₀ k * ‖v‖ ^ 2 := by
  rw [re_inner_toEuclideanLin_eq_sum hA v, norm_sq_eq_sum_repr hA v, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : k ≤ j
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hj) (sq_nonneg _)
  · rw [repr_eigSpan_eq_zero hA (fun j => k ≤ j) hv hj]
    simp

private theorem le_re_inner_of_mem_eigSpan_le (hA : A.IsHermitian) (k : Fin (Fintype.card n))
    {v : EuclideanSpace 𝕜 n} (hv : v ∈ eigSpan hA (fun j => j ≤ k)) :
    hA.eigenvalues₀ k * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 := by
  rw [re_inner_toEuclideanLin_eq_sum hA v, norm_sq_eq_sum_repr hA v, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j ≤ k
  · exact mul_le_mul_of_nonneg_right (hA.eigenvalues₀_antitone hj) (sq_nonneg _)
  · rw [repr_eigSpan_eq_zero hA (fun j => j ≤ k) hv hj]
    simp

private theorem card_fin_ge (N : ℕ) (k : Fin N) :
    Fintype.card {j : Fin N // k ≤ j} = N - k.val := by
  rw [Fintype.card_subtype]
  have heq : (Finset.univ.filter fun j : Fin N => k ≤ j) = Finset.Ici k := by
    ext j; simp
  rw [heq, Fin.card_Ici]

private theorem card_fin_le (N : ℕ) (k : Fin N) :
    Fintype.card {j : Fin N // j ≤ k} = k.val + 1 := by
  rw [Fintype.card_subtype]
  have heq : (Finset.univ.filter fun j : Fin N => j ≤ k) = Finset.Iic k := by
    ext j; simp
  rw [heq, Fin.card_Iic]

omit [DecidableEq n] in
private theorem finrank_submodule_le_card (W : Submodule 𝕜 (EuclideanSpace 𝕜 n)) :
    Module.finrank 𝕜 W ≤ Fintype.card n :=
  (Submodule.finrank_le W).trans finrank_euclideanSpace.le

omit [DecidableEq n] in
/-- Grassmann intersection lemma: two subspaces whose dimensions sum to more than `Fintype.card n`
intersect nontrivially. -/
private theorem exists_ne_zero_mem_inf {W₁ W₂ : Submodule 𝕜 (EuclideanSpace 𝕜 n)}
    (hdim : Fintype.card n < Module.finrank 𝕜 W₁ + Module.finrank 𝕜 W₂) :
    ∃ v : EuclideanSpace 𝕜 n, v ∈ W₁ ∧ v ∈ W₂ ∧ v ≠ 0 := by
  have hsup := finrank_submodule_le_card (W₁ ⊔ W₂ : Submodule 𝕜 (EuclideanSpace 𝕜 n))
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have hpos : 0 < Module.finrank 𝕜 (W₁ ⊓ W₂ : Submodule 𝕜 (EuclideanSpace 𝕜 n)) := by omega
  have hne_bot : (W₁ ⊓ W₂ : Submodule 𝕜 (EuclideanSpace 𝕜 n)) ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨v, hv.1, hv.2, hne⟩

omit [DecidableEq n] in
/-- Three-subspace Grassmann intersection lemma used in Weyl's inequalities. -/
private theorem exists_ne_zero_mem_inf_three {W₁ W₂ W₃ : Submodule 𝕜 (EuclideanSpace 𝕜 n)}
    (hdim : 2 * Fintype.card n <
      Module.finrank 𝕜 W₁ + Module.finrank 𝕜 W₂ + Module.finrank 𝕜 W₃) :
    ∃ v : EuclideanSpace 𝕜 n, v ∈ W₁ ∧ v ∈ W₂ ∧ v ∈ W₃ ∧ v ≠ 0 := by
  have hsup12 := finrank_submodule_le_card (W₁ ⊔ W₂ : Submodule 𝕜 (EuclideanSpace 𝕜 n))
  have hgr12 := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  obtain ⟨v, hv12, hv3, hne⟩ :=
    exists_ne_zero_mem_inf (W₁ := W₁ ⊓ W₂) (W₂ := W₃) (by omega)
  exact ⟨v, hv12.1, hv12.2, hv3, hne⟩

/-- **Courant–Fischer–Weyl upper variational bound** ([Fischer1905], [Courant1920], [Weyl1912]):
every subspace `W` of dimension at least `k + 1` contains a nonzero vector `v` with Rayleigh
quotient at most `hA.eigenvalues₀ k`. -/
theorem exists_ne_zero_re_inner_le_eigenvalues₀ (hA : A.IsHermitian) (k : Fin (Fintype.card n))
    {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} (hW : k.val + 1 ≤ Module.finrank 𝕜 W) :
    ∃ v ∈ W, v ≠ 0 ∧ RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 ≤ hA.eigenvalues₀ k * ‖v‖ ^ 2 := by
  have hU : Module.finrank 𝕜 (eigSpan hA (fun j => k ≤ j)) = Fintype.card n - k.val := by
    rw [finrank_eigSpan, card_fin_ge]
  obtain ⟨v, hvW, hvU, hne⟩ := exists_ne_zero_mem_inf (W₁ := W)
    (W₂ := eigSpan hA (fun j => k ≤ j)) (by omega)
  exact ⟨v, hvW, hne, re_inner_le_of_mem_eigSpan_ge hA k hvU⟩

/-- **Courant–Fischer–Weyl upper attainment** ([Fischer1905], [Courant1920], [Weyl1912]): there
exists a subspace `W` of dimension `k + 1` on which every vector has Rayleigh quotient at least
`hA.eigenvalues₀ k`. -/
theorem exists_finrank_eq_le_re_inner (hA : A.IsHermitian) (k : Fin (Fintype.card n)) :
    ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 n),
      Module.finrank 𝕜 W = k.val + 1 ∧
        ∀ v ∈ W, hA.eigenvalues₀ k * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 :=
  ⟨eigSpan hA (fun j => j ≤ k), by rw [finrank_eigSpan, card_fin_le],
    fun _ hv => le_re_inner_of_mem_eigSpan_le hA k hv⟩

/-- **Courant–Fischer–Weyl lower variational bound** ([Fischer1905], [Courant1920], [Weyl1912]):
every subspace `W` of dimension at least `Fintype.card n - k` contains a nonzero vector `v` with
Rayleigh quotient at least `hA.eigenvalues₀ k`. -/
theorem exists_ne_zero_eigenvalues₀_le_re_inner (hA : A.IsHermitian) (k : Fin (Fintype.card n))
    {W : Submodule 𝕜 (EuclideanSpace 𝕜 n)} (hW : Fintype.card n - k.val ≤ Module.finrank 𝕜 W) :
    ∃ v ∈ W, v ≠ 0 ∧ hA.eigenvalues₀ k * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 := by
  have hU : Module.finrank 𝕜 (eigSpan hA (fun j => j ≤ k)) = k.val + 1 := by
    rw [finrank_eigSpan, card_fin_le]
  obtain ⟨v, hvW, hvU, hne⟩ := exists_ne_zero_mem_inf (W₁ := W)
    (W₂ := eigSpan hA (fun j => j ≤ k)) (by omega)
  exact ⟨v, hvW, hne, le_re_inner_of_mem_eigSpan_le hA k hvU⟩

/-- **Courant–Fischer–Weyl lower attainment** ([Fischer1905], [Courant1920], [Weyl1912]): there
exists a subspace `W` of dimension `Fintype.card n - k` on which every vector has Rayleigh
quotient at most `hA.eigenvalues₀ k`. -/
theorem exists_finrank_eq_re_inner_le (hA : A.IsHermitian) (k : Fin (Fintype.card n)) :
    ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 n),
      Module.finrank 𝕜 W = Fintype.card n - k.val ∧
        ∀ v ∈ W, RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 ≤ hA.eigenvalues₀ k * ‖v‖ ^ 2 :=
  ⟨eigSpan hA (fun j => k ≤ j), by rw [finrank_eigSpan, card_fin_ge],
    fun _ hv => re_inner_le_of_mem_eigSpan_ge hA k hv⟩

/-- **Weyl's upper additive eigenvalue inequality** ([Weyl1912]): for Hermitian matrices `A, B` and
indices `i + j < |n|`, `λ_{i + j}(A + B) ≤ λ_i(A) + λ_j(B)`. -/
theorem weyl_add_le (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j : Fin (Fintype.card n)} (hij : i.val + j.val < Fintype.card n) :
    (hA.add hB).eigenvalues₀ ⟨i.val + j.val, hij⟩ ≤ hA.eigenvalues₀ i + hB.eigenvalues₀ j := by
  let k : Fin (Fintype.card n) := ⟨i.val + j.val, hij⟩
  have hUA : Module.finrank 𝕜 (eigSpan hA (fun r => i ≤ r)) = Fintype.card n - i.val := by
    rw [finrank_eigSpan, card_fin_ge]
  have hUB : Module.finrank 𝕜 (eigSpan hB (fun r => j ≤ r)) = Fintype.card n - j.val := by
    rw [finrank_eigSpan, card_fin_ge]
  have hW : Module.finrank 𝕜 (eigSpan (hA.add hB) (fun r => r ≤ k)) = k.val + 1 := by
    rw [finrank_eigSpan, card_fin_le]
  obtain ⟨v, hvA, hvB, hvW, hne⟩ := exists_ne_zero_mem_inf_three
    (W₁ := eigSpan hA (fun r => i ≤ r)) (W₂ := eigSpan hB (fun r => j ≤ r))
    (W₃ := eigSpan (hA.add hB) (fun r => r ≤ k)) (by rw [hUA, hUB, hW]; simp [k]; omega)
  have h1 := le_re_inner_of_mem_eigSpan_le (hA.add hB) k hvW
  have h2 := re_inner_le_of_mem_eigSpan_ge hA i hvA
  have h3 := re_inner_le_of_mem_eigSpan_ge hB j hvB
  have hadd : RCLike.re ⟪v, toEuclideanLin (A + B) v⟫_𝕜 =
      RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 + RCLike.re ⟪v, toEuclideanLin B v⟫_𝕜 := by
    rw [map_add, LinearMap.add_apply, inner_add_right, map_add]
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact le_of_mul_le_mul_right (by linarith) hpos

/-- **Weyl's lower additive eigenvalue inequality** ([Weyl1912]): for Hermitian matrices `A, B` and
indices `|n| - 1 ≤ i + j`, `λ_i(A) + λ_j(B) ≤ λ_{i + j - (|n| - 1)}(A + B)`. -/
theorem weyl_le_add (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j : Fin (Fintype.card n)} (hij : Fintype.card n - 1 ≤ i.val + j.val) :
    hA.eigenvalues₀ i + hB.eigenvalues₀ j ≤
      (hA.add hB).eigenvalues₀ ⟨i.val + j.val - (Fintype.card n - 1), by omega⟩ := by
  let k : Fin (Fintype.card n) := ⟨i.val + j.val - (Fintype.card n - 1), by omega⟩
  have hUA : Module.finrank 𝕜 (eigSpan hA (fun r => r ≤ i)) = i.val + 1 := by
    rw [finrank_eigSpan, card_fin_le]
  have hUB : Module.finrank 𝕜 (eigSpan hB (fun r => r ≤ j)) = j.val + 1 := by
    rw [finrank_eigSpan, card_fin_le]
  have hW : Module.finrank 𝕜 (eigSpan (hA.add hB) (fun r => k ≤ r)) = Fintype.card n - k.val := by
    rw [finrank_eigSpan, card_fin_ge]
  obtain ⟨v, hvA, hvB, hvW, hne⟩ := exists_ne_zero_mem_inf_three
    (W₁ := eigSpan hA (fun r => r ≤ i)) (W₂ := eigSpan hB (fun r => r ≤ j))
    (W₃ := eigSpan (hA.add hB) (fun r => k ≤ r)) (by rw [hUA, hUB, hW]; simp [k]; omega)
  have h1 := re_inner_le_of_mem_eigSpan_ge (hA.add hB) k hvW
  have h2 := le_re_inner_of_mem_eigSpan_le hA i hvA
  have h3 := le_re_inner_of_mem_eigSpan_le hB j hvB
  have hadd : RCLike.re ⟪v, toEuclideanLin (A + B) v⟫_𝕜 =
      RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 + RCLike.re ⟪v, toEuclideanLin B v⟫_𝕜 := by
    rw [map_add, LinearMap.add_apply, inner_add_right, map_add]
  have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact le_of_mul_le_mul_right (by linarith) hpos

/-- **Weyl's Loewner monotonicity theorem** ([Weyl1912]): if `B - A` is positive semidefinite,
then `λ_k(A) ≤ λ_k(B)` for every `k`. -/
theorem weyl_mono_of_posSemidef (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hBA : (B - A).PosSemidef) (k : Fin (Fintype.card n)) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  let jlast : Fin (Fintype.card n) := ⟨Fintype.card n - 1, by have := k.isLt; omega⟩
  have hge := weyl_le_add hA hBA.isHermitian (i := k) (j := jlast) (by simp [jlast])
  have hnonneg : 0 ≤ hBA.isHermitian.eigenvalues₀ jlast := by
    have heq : hBA.isHermitian.eigenvalues₀ jlast =
        hBA.isHermitian.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin _) jlast) := by
      simp [eigenvalues]
    rw [heq]
    exact hBA.eigenvalues_nonneg _
  have hsum : A + (B - A) = B := add_sub_cancel A B
  have hk_eq : (⟨k.val + jlast.val - (Fintype.card n - 1),
      by omega⟩ : Fin (Fintype.card n)) = k := by
    ext; simp [jlast]
  have hB_eq : (hA.add hBA.isHermitian).eigenvalues₀
      ⟨k.val + jlast.val - (Fintype.card n - 1), by omega⟩ = hB.eigenvalues₀ k := by
    rw [hk_eq]
    congr 1
  linarith

/-- **Weyl's operator-norm perturbation inequality** ([Weyl1912]): if `|Re ⟨v, B v⟩| ≤ M ‖v‖²` for
all `v`, then `|λ_k(A + B) - λ_k(A)| ≤ M` for every `k`. -/
theorem weyl_abs_sub_le (hA : A.IsHermitian) (hB : B.IsHermitian) {M : ℝ}
    (hM : ∀ v : EuclideanSpace 𝕜 n, |RCLike.re ⟪v, toEuclideanLin B v⟫_𝕜| ≤ M * ‖v‖ ^ 2)
    (k : Fin (Fintype.card n)) :
    |(hA.add hB).eigenvalues₀ k - hA.eigenvalues₀ k| ≤ M := by
  have heig_bound (r : Fin (Fintype.card n)) : |hB.eigenvalues₀ r| ≤ M := by
    let e := eigenBasis₀ hB r
    have hnorm : ‖e‖ = 1 := (eigenBasis₀ hB).orthonormal.1 r
    have hre : RCLike.re ⟪e, toEuclideanLin B e⟫_𝕜 = hB.eigenvalues₀ r := by
      rw [re_inner_toEuclideanLin_eq_sum hB e, Finset.sum_eq_single r]
      · simp [e]
      · intro j _ hj
        simp [e, hj]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hMe := hM e
    rw [hre, hnorm, one_pow, mul_one] at hMe
    exact hMe
  let j0 : Fin (Fintype.card n) := ⟨0, by have := k.isLt; omega⟩
  let jlast : Fin (Fintype.card n) := ⟨Fintype.card n - 1, by have := k.isLt; omega⟩
  have hup := weyl_add_le hA hB (i := k) (j := j0) (by simp [j0])
  have hlo := weyl_le_add hA hB (i := k) (j := jlast) (by simp [jlast])
  have hup' : (hA.add hB).eigenvalues₀ k ≤ hA.eigenvalues₀ k + hB.eigenvalues₀ j0 := by
    simpa [j0] using hup
  have hlo' : hA.eigenvalues₀ k + hB.eigenvalues₀ jlast ≤ (hA.add hB).eigenvalues₀ k := by
    simpa [jlast] using hlo
  have h0 := abs_le.mp (heig_bound j0)
  have hl := abs_le.mp (heig_bound jlast)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Weyl's eigenvalue perturbation inequality** ([Weyl1912]) from a bound on the eigenvalues of
`B`: if `|λ_j(B)| ≤ M` for all `j`, then `|λ_k(A + B) - λ_k(A)| ≤ M` for every `k`. -/
theorem weyl_abs_sub_le_of_eigenvalues₀ (hA : A.IsHermitian) (hB : B.IsHermitian) {M : ℝ}
    (hM : ∀ j : Fin (Fintype.card n), |hB.eigenvalues₀ j| ≤ M) (k : Fin (Fintype.card n)) :
    |(hA.add hB).eigenvalues₀ k - hA.eigenvalues₀ k| ≤ M := by
  refine weyl_abs_sub_le hA hB (fun v => ?_) k
  rw [re_inner_toEuclideanLin_eq_sum hB v, norm_sq_eq_sum_repr hB v, Finset.mul_sum]
  calc |∑ j : Fin (Fintype.card n), hB.eigenvalues₀ j * ‖(eigenBasis₀ hB).repr v j‖ ^ 2|
      ≤ ∑ j : Fin (Fintype.card n), |hB.eigenvalues₀ j * ‖(eigenBasis₀ hB).repr v j‖ ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (Fintype.card n), |hB.eigenvalues₀ j| * ‖(eigenBasis₀ hB).repr v j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖((eigenBasis₀ hB).repr v).ofLp j‖)]
    _ ≤ ∑ j : Fin (Fintype.card n), M * ‖(eigenBasis₀ hB).repr v j‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hM j) (sq_nonneg _)

end Variational

section Interlacing

variable {𝕜 : Type*} [RCLike 𝕜] {n m : Type*} [Fintype n] [Fintype m]
variable [DecidableEq n] [DecidableEq m]
variable {A : Matrix n n 𝕜}

/-- **Cauchy interlacing theorem for arbitrary isometric compressions** ([Cauchy1829],
[Fischer1905]): if `A : Matrix n n 𝕜` is Hermitian and `V : Matrix n m 𝕜` satisfies `Vᴴ * V = 1`,
then for every `k : Fin (Fintype.card m)`,
`λ_{k + (|n| - |m|)}(A) ≤ λ_k(Vᴴ * A * V) ≤ λ_k(A)`. -/
theorem cauchyInterlacing_isometry (hA : A.IsHermitian) {V : Matrix n m 𝕜} (hV : Vᴴ * V = 1)
    (k : Fin (Fintype.card m)) :
    let hmn : Fintype.card m ≤ Fintype.card n := card_le_of_conjTranspose_mul_eq_one hV
    hA.eigenvalues₀
        ⟨k.val + (Fintype.card n - Fintype.card m), by have := k.isLt; omega⟩ ≤
      (isHermitian_conjTranspose_mul_mul V hA).eigenvalues₀ k ∧
    (isHermitian_conjTranspose_mul_mul V hA).eigenvalues₀ k ≤
      hA.eigenvalues₀ ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ := by
  intro hmn
  set B : Matrix m m 𝕜 := Vᴴ * A * V
  have hB : B.IsHermitian := isHermitian_conjTranspose_mul_mul V hA
  let L : EuclideanSpace 𝕜 m →ₗ[𝕜] EuclideanSpace 𝕜 n := toEuclideanLin V
  have hinner_eq (u : EuclideanSpace 𝕜 m) (M : Matrix n n 𝕜) :
      ⟪L u, toEuclideanLin M (L u)⟫_𝕜 = ⟪u, toEuclideanLin (Vᴴ * M * V) u⟫_𝕜 := by
    simp only [L, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec, star_mulVec]
    rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, dotProduct_comm]
  have hnorm_eq (u : EuclideanSpace 𝕜 m) : ‖L u‖ ^ 2 = ‖u‖ ^ 2 := by
    have h1 := hinner_eq u 1
    have h1_n : toEuclideanLin (1 : Matrix n n 𝕜) (L u) = L u := by
      apply WithLp.ofLp_injective 2
      simp
    have h1_m : toEuclideanLin (1 : Matrix m m 𝕜) u = u := by
      apply WithLp.ofLp_injective 2
      simp
    rw [Matrix.mul_one, hV, h1_n, h1_m] at h1
    have hre := congrArg RCLike.re h1
    simpa only [inner_self_eq_norm_sq] using hre
  have hinj : Function.Injective L := by
    intro u₁ u₂ hu
    have hsub : L (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
    have hsq : ‖u₁ - u₂‖ ^ 2 = 0 := by rw [← hnorm_eq, hsub, norm_zero, zero_pow two_ne_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hmap_finrank (W : Submodule 𝕜 (EuclideanSpace 𝕜 m)) :
      Module.finrank 𝕜 (W.map L) = Module.finrank 𝕜 W := by
    have hrange : W.map L = LinearMap.range (L.comp W.subtype) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [hrange]
    exact LinearMap.finrank_range_of_inj (hinj.comp Subtype.val_injective)
  have hpull (W : Submodule 𝕜 (EuclideanSpace 𝕜 m)) {v : EuclideanSpace 𝕜 n}
      (hvW : v ∈ W.map L) (hne : v ≠ 0) :
      ∃ u ∈ W, 0 < ‖u‖ ^ 2 ∧ ‖v‖ ^ 2 = ‖u‖ ^ 2 ∧
        RCLike.re ⟪v, toEuclideanLin A v⟫_𝕜 = RCLike.re ⟪u, toEuclideanLin B u⟫_𝕜 := by
    obtain ⟨u, huW, rfl⟩ := Submodule.mem_map.mp hvW
    have hne_u : u ≠ 0 := fun hu0 => hne (by simp [hu0])
    exact ⟨u, huW, sq_pos_of_pos (norm_pos_iff.mpr hne_u), hnorm_eq u,
      congrArg RCLike.re (hinner_eq u A)⟩
  constructor
  · obtain ⟨W, hW_dim, hW_le⟩ := exists_finrank_eq_re_inner_le hB k
    let k' : Fin (Fintype.card n) :=
      ⟨k.val + (Fintype.card n - Fintype.card m), by have := k.isLt; omega⟩
    have hdim : Fintype.card n - k'.val ≤ Module.finrank 𝕜 (W.map L) := by
      rw [hmap_finrank, hW_dim]; simp [k']; omega
    obtain ⟨v, hvW, hne, hv_ge⟩ := exists_ne_zero_eigenvalues₀_le_re_inner hA k' hdim
    obtain ⟨u, huW, hpos, hnv, hqv⟩ := hpull W hvW hne
    rw [hnv, hqv] at hv_ge
    exact le_of_mul_le_mul_right (hv_ge.trans (hW_le u huW)) hpos
  · obtain ⟨W, hW_dim, hW_ge⟩ := exists_finrank_eq_le_re_inner hB k
    let k' : Fin (Fintype.card n) := ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩
    have hdim : k'.val + 1 ≤ Module.finrank 𝕜 (W.map L) := by rw [hmap_finrank, hW_dim]
    obtain ⟨v, hvW, hne, hv_le⟩ := exists_ne_zero_re_inner_le_eigenvalues₀ hA k' hdim
    obtain ⟨u, huW, hpos, hnv, hqv⟩ := hpull W hvW hne
    rw [hnv, hqv] at hv_le
    exact le_of_mul_le_mul_right ((hW_ge u huW).trans hv_le) hpos

/-- **Cauchy interlacing theorem for principal submatrices** ([Cauchy1829], [Fischer1905]):
for any Hermitian matrix `A : Matrix n n 𝕜` and any injection `f : m ↪ n`,
`λ_{k + (|n| - |m|)}(A) ≤ λ_k(A.submatrix f f) ≤ λ_k(A)`. -/
theorem cauchyInterlacing_submatrix (hA : A.IsHermitian) (f : m ↪ n)
    (k : Fin (Fintype.card m)) :
    let hmn : Fintype.card m ≤ Fintype.card n := Fintype.card_le_of_injective f f.injective
    hA.eigenvalues₀
        ⟨k.val + (Fintype.card n - Fintype.card m), by have := k.isLt; omega⟩ ≤
      (hA.submatrix f).eigenvalues₀ k ∧
    (hA.submatrix f).eigenvalues₀ k ≤
      hA.eigenvalues₀ ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ := by
  let V : Matrix n m 𝕜 := Matrix.of fun i j => if i = f j then 1 else 0
  have hV : Vᴴ * V = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, V,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (f j₂)]
    · by_cases h : j₁ = j₂
      · subst h; simp
      · have hne : f j₂ ≠ f j₁ := fun heq => h (f.injective heq).symm
        simp [h, hne]
    · intro i _ hi
      simp [hi]
    · intro h; exact absurd (Finset.mem_univ (f j₂)) h
  have hsub : Vᴴ * A * V = A.submatrix f f := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, V,
      Matrix.submatrix_apply]
    rw [Finset.sum_eq_single (f j₂)]
    · rw [Finset.sum_eq_single (f j₁)]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ (f j₁)) h
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ (f j₂)) h
  have hres := cauchyInterlacing_isometry hA hV k
  have hsub_eig :
      (isHermitian_conjTranspose_mul_mul V hA).eigenvalues₀ k =
        (hA.submatrix f).eigenvalues₀ k := by
    congr 1
  simpa only [hsub_eig] using hres

end Interlacing

end IsHermitian

end Matrix
