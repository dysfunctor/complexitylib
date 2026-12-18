/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Definitions and characterizations for spectral quantum adversary bounds

This module defines the coordinate-disagreement matrices `Cslib.Quantum.diffMatrix`, the support
predicates `Cslib.Quantum.IsRelAdversaryMatrix` and `Cslib.Quantum.IsAdversaryMatrix`, the
coordinate-masked norm `Cslib.Quantum.maxDiffNorm`, and the nonnegative and negative-weight
spectral adversary bounds `Cslib.Quantum.spectralAdversaryRel`, `Cslib.Quantum.spectralAdversary`,
`Cslib.Quantum.generalAdversaryRel`, and `Cslib.Quantum.generalAdversary`
([BarnumSaksSzegedy2003]; [HoyerLeeSpalek2007], Section 1.1).
-/

public section

namespace Cslib.Quantum

open Finset Function Matrix
open scoped Matrix.Norms.L2Operator

/-- Coordinate-disagreement matrix `Dᵢ` on `ι → α`: entry `(x, y)` is `1` if `x i ≠ y i` and `0`
otherwise. -/
@[expose] def diffMatrix {ι α : Type*} [DecidableEq α] (i : ι) : Matrix (ι → α) (ι → α) ℝ :=
  Matrix.of fun x y => if x i ≠ y i then 1 else 0

/-- Entrywise evaluation of `diffMatrix i`. -/
@[simp] theorem diffMatrix_apply {ι α : Type*} [DecidableEq α] (i : ι) (x y : ι → α) :
    diffMatrix i x y = if x i ≠ y i then 1 else 0 :=
  rfl

/-- Symmetry of the coordinate-disagreement matrix `diffMatrix i`. -/
theorem diffMatrix_transpose {ι α : Type*} [DecidableEq α] (i : ι) :
    (diffMatrix (α := α) i)ᵀ = diffMatrix i :=
  Matrix.ext fun _ _ => by simp [ne_comm]

/-- Support condition for an adversary matrix of a relational problem `(P, R)` on `ι → α`: every
nonzero entry `(x, y)` connects distinct valid inputs sharing no valid output.

For example, let the ten inputs be the three-element subsets of a five-element set, each
accepting its own elements. Every two triples intersect, so only the zero matrix is allowed
and both relational bounds vanish. Each fixed output succeeds on six triples. Averaged over
inputs, every input-independent distribution therefore succeeds with probability `3/5`,
insufficient for worst-case success `2/3`. -/
@[expose] def IsRelAdversaryMatrix {ι α β : Type*} (P : (ι → α) → Prop)
    (R : (ι → α) → β → Prop) (Γ : Matrix (ι → α) (ι → α) ℝ) : Prop :=
  ∀ x y, Γ x y ≠ 0 → P x ∧ P y ∧ x ≠ y ∧ ∀ b, ¬(R x b ∧ R y b)

/-- Support condition for an adversary matrix of a partial function `(P, f)` on `ι → α`: every
nonzero entry `(x, y)` connects valid inputs with distinct outputs. -/
@[expose] def IsAdversaryMatrix {ι α β : Type*} (P : (ι → α) → Prop) (f : (ι → α) → β)
    (Γ : Matrix (ι → α) (ι → α) ℝ) : Prop :=
  ∀ x y, Γ x y ≠ 0 → P x ∧ P y ∧ f x ≠ f y

/-- `IsAdversaryMatrix P f Γ` agrees with `IsRelAdversaryMatrix` for the graph relation
`fun x b => f x = b`. -/
theorem isAdversaryMatrix_iff_isRelAdversaryMatrix {ι α β : Type*} {P : (ι → α) → Prop}
    {f : (ι → α) → β} {Γ : Matrix (ι → α) (ι → α) ℝ} :
    IsAdversaryMatrix P f Γ ↔ IsRelAdversaryMatrix P (fun x b => f x = b) Γ := by
  refine ⟨fun hΓ x y hne => ?_, fun hΓ x y hne => ?_⟩
  · obtain ⟨hx, hy, hf⟩ := hΓ x y hne
    exact ⟨hx, hy, fun h => hf (congrArg f h), fun b ⟨h1, h2⟩ => hf (h1.trans h2.symm)⟩
  · obtain ⟨hx, hy, _, hrel⟩ := hΓ x y hne
    exact ⟨hx, hy, fun hf => hrel (f x) ⟨rfl, hf.symm⟩⟩

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Maximum coordinate-masked operator norm `max_{i : ι} ‖Γ ∘ Dᵢ‖` (`0` when `ι` is empty). -/
noncomputable def maxDiffNorm (Γ : Matrix (ι → α) (ι → α) ℝ) : ℝ :=
  (((univ : Finset ι).sup fun i =>
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ.hadamard (diffMatrix i))‖₊ : NNReal) : ℝ)

/-- Nonnegativity of `maxDiffNorm`. -/
theorem maxDiffNorm_nonneg (Γ : Matrix (ι → α) (ι → α) ℝ) : 0 ≤ maxDiffNorm Γ :=
  NNReal.coe_nonneg _

/-- Each coordinate-masked norm `‖Γ ∘ Dᵢ‖` is bounded by `maxDiffNorm Γ`. -/
theorem norm_toEuclideanCLM_hadamard_le_maxDiffNorm
    (Γ : Matrix (ι → α) (ι → α) ℝ) (i : ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ.hadamard (diffMatrix i))‖ ≤ maxDiffNorm Γ :=
  NNReal.coe_le_coe.2 (Finset.le_sup (f := fun j =>
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ.hadamard (diffMatrix j))‖₊) (mem_univ i))

/-- Equivalence characterizing `maxDiffNorm Γ ≤ K` in terms of coordinate masks. -/
theorem maxDiffNorm_le_iff {Γ : Matrix (ι → α) (ι → α) ℝ} {K : ℝ} (hK : 0 ≤ K) :
    maxDiffNorm Γ ≤ K ↔ ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Γ.hadamard (diffMatrix i))‖ ≤ K := by
  refine ⟨fun h i => (norm_toEuclideanCLM_hadamard_le_maxDiffNorm Γ i).trans h, fun h => ?_⟩
  rw [maxDiffNorm, ← Real.coe_toNNReal K hK, NNReal.coe_le_coe, Finset.sup_le_iff]
  exact fun i _ => (Real.le_toNNReal_iff_coe_le hK).2 (h i)

private theorem abs_le_maxDiffNorm_rel {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hΓ : IsRelAdversaryMatrix P R Γ) (x y : ι → α) :
    |Γ x y| ≤ maxDiffNorm Γ := by
  by_cases hxy0 : Γ x y = 0
  · simp only [hxy0, abs_zero, maxDiffNorm_nonneg Γ]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hΓ x y hxy0).2.2.1
  simpa only [Matrix.hadamard_apply, diffMatrix_apply, hi, ne_eq, not_false_eq_true, ↓reduceIte,
    mul_one] using (Matrix.abs_entry_le_norm_toEuclideanCLM (Γ.hadamard (diffMatrix i)) x y).trans
    (norm_toEuclideanCLM_hadamard_le_maxDiffNorm Γ i)

/-- A relational adversary matrix with `maxDiffNorm Γ = 0` is identically zero. -/
theorem eq_zero_of_maxDiffNorm_eq_zero_rel {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hΓ : IsRelAdversaryMatrix P R Γ)
    (h0 : maxDiffNorm Γ = 0) : Γ = 0 :=
  Matrix.ext fun x y => abs_nonpos_iff.1 ((abs_le_maxDiffNorm_rel hΓ x y).trans_eq h0)

/-- An adversary matrix with `maxDiffNorm Γ = 0` is identically zero. -/
theorem eq_zero_of_maxDiffNorm_eq_zero {P : (ι → α) → Prop} {f : (ι → α) → β}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hΓ : IsAdversaryMatrix P f Γ)
    (h0 : maxDiffNorm Γ = 0) : Γ = 0 :=
  eq_zero_of_maxDiffNorm_eq_zero_rel (isAdversaryMatrix_iff_isRelAdversaryMatrix.1 hΓ) h0

/-- **Nonnegative spectral adversary bound `ADV(P, R)`** for relational problems on `ι → α`:
supremum of `‖Γ‖ / maxDiffNorm Γ` over real symmetric nonnegative matrices satisfying
`IsRelAdversaryMatrix P R Γ`, supported only on pairs with disjoint valid output sets. -/
noncomputable def spectralAdversaryRel (P : (ι → α) → Prop) (R : (ι → α) → β → Prop) : ℝ :=
  sSup {r : ℝ | ∃ Γ : Matrix (ι → α) (ι → α) ℝ,
    Γ.IsSymm ∧ (∀ x y, 0 ≤ Γ x y) ∧ IsRelAdversaryMatrix P R Γ ∧
      r = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ}

/-- **Negative-weight adversary bound `ADV±(P, R)`** for relational problems on `ι → α`:
supremum of `‖Γ‖ / maxDiffNorm Γ` over all real symmetric matrices satisfying
`IsRelAdversaryMatrix P R Γ`, supported only on pairs with disjoint valid output sets. -/
noncomputable def generalAdversaryRel (P : (ι → α) → Prop) (R : (ι → α) → β → Prop) : ℝ :=
  sSup {r : ℝ | ∃ Γ : Matrix (ι → α) (ι → α) ℝ,
    Γ.IsSymm ∧ IsRelAdversaryMatrix P R Γ ∧
      r = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ}

/-- **Nonnegative spectral adversary bound `ADV(f)`** ([BarnumSaksSzegedy2003], as reviewed in
[HoyerLeeSpalek2007], Section 1.1, Definition 1): the supremum of `‖Γ‖ / maxDiffNorm Γ` over real
symmetric nonnegative matrices supported on pairs `(x, y)` with `P x`, `P y`, and `f x ≠ f y`. -/
noncomputable def spectralAdversary (P : (ι → α) → Prop) (f : (ι → α) → β) : ℝ :=
  spectralAdversaryRel P (fun x b => f x = b)

/-- **Negative-weight adversary bound `ADV±(f)`** ([HoyerLeeSpalek2007], Definition 2):
the supremum of `‖Γ‖ / maxDiffNorm Γ` over all real symmetric matrices supported on pairs
`(x, y)` with `P x`, `P y`, and `f x ≠ f y`. -/
noncomputable def generalAdversary (P : (ι → α) → Prop) (f : (ι → α) → β) : ℝ :=
  generalAdversaryRel P (fun x b => f x = b)

private theorem norm_div_maxDiffNorm_le_card_rel {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hΓ : IsRelAdversaryMatrix P R Γ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ ≤ (Fintype.card (ι → α) : ℝ) := by
  rcases (maxDiffNorm_nonneg Γ).eq_or_lt with h0 | hpos
  · simp only [← h0, div_zero, Nat.cast_nonneg]
  have hsum (g : (ι → α) → ℝ) (hg : ∀ z, g z ≤ maxDiffNorm Γ) :
      ∑ z, g z ≤ (Fintype.card (ι → α) : ℝ) * maxDiffNorm Γ :=
    (sum_le_sum fun z _ => hg z).trans_eq (by simp only [sum_const, card_univ, nsmul_eq_mul])
  refine (div_le_iff₀ hpos).2 ((Matrix.opNorm_toEuclideanCLM_le_sqrt Γ (by positivity)
    (by positivity) (fun x => hsum _ (abs_le_maxDiffNorm_rel hΓ x))
    fun y => hsum _ (abs_le_maxDiffNorm_rel hΓ · y)).trans_eq (Real.sqrt_mul_self (by positivity)))

private theorem bddAbove_generalAdversaryRel (P : (ι → α) → Prop) (R : (ι → α) → β → Prop) :
    BddAbove {r : ℝ | ∃ Γ : Matrix (ι → α) (ι → α) ℝ,
      Γ.IsSymm ∧ IsRelAdversaryMatrix P R Γ ∧
        r = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ} :=
  ⟨Fintype.card (ι → α), fun _ ⟨_, _, hΓ, h⟩ => h ▸ norm_div_maxDiffNorm_le_card_rel hΓ⟩

private theorem bddAbove_spectralAdversaryRel (P : (ι → α) → Prop) (R : (ι → α) → β → Prop) :
    BddAbove {r : ℝ | ∃ Γ : Matrix (ι → α) (ι → α) ℝ,
      Γ.IsSymm ∧ (∀ x y, 0 ≤ Γ x y) ∧ IsRelAdversaryMatrix P R Γ ∧
        r = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ} :=
  ⟨Fintype.card (ι → α), fun _ ⟨_, _, _, hΓ, h⟩ => h ▸ norm_div_maxDiffNorm_le_card_rel hΓ⟩

/-- Nonnegativity of `spectralAdversaryRel`. -/
theorem spectralAdversaryRel_nonneg (P : (ι → α) → Prop) (R : (ι → α) → β → Prop) :
    0 ≤ spectralAdversaryRel P R :=
  Real.sSup_nonneg fun _ ⟨Γ, _, _, _, h⟩ => h ▸ div_nonneg (norm_nonneg _) (maxDiffNorm_nonneg Γ)

/-- Nonnegativity of `generalAdversaryRel`. -/
theorem generalAdversaryRel_nonneg (P : (ι → α) → Prop) (R : (ι → α) → β → Prop) :
    0 ≤ generalAdversaryRel P R :=
  Real.sSup_nonneg fun _ ⟨Γ, _, _, h⟩ => h ▸ div_nonneg (norm_nonneg _) (maxDiffNorm_nonneg Γ)

/-- Nonnegativity of `spectralAdversary`. -/
theorem spectralAdversary_nonneg (P : (ι → α) → Prop) (f : (ι → α) → β) :
    0 ≤ spectralAdversary P f :=
  spectralAdversaryRel_nonneg P _

/-- Nonnegativity of `generalAdversary`. -/
theorem generalAdversary_nonneg (P : (ι → α) → Prop) (f : (ι → α) → β) :
    0 ≤ generalAdversary P f :=
  generalAdversaryRel_nonneg P _

/-- Lower bound on `spectralAdversaryRel` from any nonnegative symmetric adversary matrix. -/
theorem le_spectralAdversaryRel {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hsym : Γ.IsSymm) (hnonneg : ∀ x y, 0 ≤ Γ x y)
    (hΓ : IsRelAdversaryMatrix P R Γ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ ≤ spectralAdversaryRel P R :=
  le_csSup (bddAbove_spectralAdversaryRel P R) ⟨Γ, hsym, hnonneg, hΓ, rfl⟩

/-- Lower bound on `generalAdversaryRel` from any symmetric adversary matrix. -/
theorem le_generalAdversaryRel {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hsym : Γ.IsSymm) (hΓ : IsRelAdversaryMatrix P R Γ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ ≤ generalAdversaryRel P R :=
  le_csSup (bddAbove_generalAdversaryRel P R) ⟨Γ, hsym, hΓ, rfl⟩

/-- Lower bound on `spectralAdversary` from any nonnegative symmetric adversary matrix. -/
theorem le_spectralAdversary {P : (ι → α) → Prop} {f : (ι → α) → β}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hsym : Γ.IsSymm) (hnonneg : ∀ x y, 0 ≤ Γ x y)
    (hΓ : IsAdversaryMatrix P f Γ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ ≤ spectralAdversary P f :=
  le_spectralAdversaryRel hsym hnonneg (isAdversaryMatrix_iff_isRelAdversaryMatrix.1 hΓ)

/-- Lower bound on `generalAdversary` from any symmetric adversary matrix. -/
theorem le_generalAdversary {P : (ι → α) → Prop} {f : (ι → α) → β}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hsym : Γ.IsSymm) (hΓ : IsAdversaryMatrix P f Γ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ ≤ generalAdversary P f :=
  le_generalAdversaryRel hsym (isAdversaryMatrix_iff_isRelAdversaryMatrix.1 hΓ)

private theorem div_maxDiffNorm_le_of_mul {Γ : Matrix (ι → α) (ι → α) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ K * maxDiffNorm Γ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ ≤ K := by
  rcases (maxDiffNorm_nonneg Γ).eq_or_lt with h0 | hm
  · simp only [← h0, div_zero, hK]
  · exact (div_le_iff₀ hm).2 h

private theorem mul_maxDiffNorm_of_div_le_rel {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {Γ : Matrix (ι → α) (ι → α) ℝ} (hΓ : IsRelAdversaryMatrix P R Γ) {K : ℝ}
    (h : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / maxDiffNorm Γ ≤ K) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ K * maxDiffNorm Γ := by
  rcases (maxDiffNorm_nonneg Γ).eq_or_lt with h0 | hm
  · rw [← h0, mul_zero, eq_zero_of_maxDiffNorm_eq_zero_rel hΓ h0.symm, map_zero, norm_zero]
  · exact (div_le_iff₀ hm).1 h

/-- Upper-bound characterization of `spectralAdversaryRel` (`ADV(P, R) ≤ K` for `K ≥ 0`). -/
theorem spectralAdversaryRel_le_iff {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {K : ℝ} (hK : 0 ≤ K) :
    spectralAdversaryRel P R ≤ K ↔
      ∀ Γ : Matrix (ι → α) (ι → α) ℝ, Γ.IsSymm → (∀ x y, 0 ≤ Γ x y) →
        IsRelAdversaryMatrix P R Γ → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ K * maxDiffNorm Γ :=
  ⟨fun hle _ hsym hnonneg hΓ =>
    mul_maxDiffNorm_of_div_le_rel hΓ ((le_spectralAdversaryRel hsym hnonneg hΓ).trans hle),
    fun h => Real.sSup_le (fun _ ⟨Γ, hsym, hnonneg, hΓ, hr⟩ =>
      hr ▸ div_maxDiffNorm_le_of_mul hK (h Γ hsym hnonneg hΓ)) hK⟩

/-- Upper-bound characterization of `generalAdversaryRel` (`ADV±(P, R) ≤ K` for `K ≥ 0`). -/
theorem generalAdversaryRel_le_iff {P : (ι → α) → Prop} {R : (ι → α) → β → Prop}
    {K : ℝ} (hK : 0 ≤ K) :
    generalAdversaryRel P R ≤ K ↔
      ∀ Γ : Matrix (ι → α) (ι → α) ℝ, Γ.IsSymm →
        IsRelAdversaryMatrix P R Γ → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ K * maxDiffNorm Γ :=
  ⟨fun hle _ hsym hΓ =>
      mul_maxDiffNorm_of_div_le_rel hΓ ((le_generalAdversaryRel hsym hΓ).trans hle),
    fun h => Real.sSup_le (fun _ ⟨Γ, hsym, hΓ, hr⟩ =>
      hr ▸ div_maxDiffNorm_le_of_mul hK (h Γ hsym hΓ)) hK⟩

/-- Upper-bound characterization of `spectralAdversary` (`ADV(f) ≤ K` for `K ≥ 0`). -/
theorem spectralAdversary_le_iff {P : (ι → α) → Prop} {f : (ι → α) → β} {K : ℝ} (hK : 0 ≤ K) :
    spectralAdversary P f ≤ K ↔
      ∀ Γ : Matrix (ι → α) (ι → α) ℝ, Γ.IsSymm → (∀ x y, 0 ≤ Γ x y) →
        IsAdversaryMatrix P f Γ → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ K * maxDiffNorm Γ := by
  simpa only [spectralAdversary, isAdversaryMatrix_iff_isRelAdversaryMatrix] using
    spectralAdversaryRel_le_iff (P := P) (R := fun x b => f x = b) hK

/-- Upper-bound characterization of `generalAdversary` (`ADV±(f) ≤ K` for `K ≥ 0`). -/
theorem generalAdversary_le_iff {P : (ι → α) → Prop} {f : (ι → α) → β} {K : ℝ} (hK : 0 ≤ K) :
    generalAdversary P f ≤ K ↔
      ∀ Γ : Matrix (ι → α) (ι → α) ℝ, Γ.IsSymm →
        IsAdversaryMatrix P f Γ → ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ ≤ K * maxDiffNorm Γ := by
  simpa only [generalAdversary, isAdversaryMatrix_iff_isRelAdversaryMatrix] using
    generalAdversaryRel_le_iff (P := P) (R := fun x b => f x = b) hK

/-- `ADV(P, R) ≤ ADV±(P, R)`: the negative-weight adversary bound is at least the nonnegative
spectral adversary bound. -/
theorem spectralAdversaryRel_le_generalAdversaryRel (P : (ι → α) → Prop) (R : (ι → α) → β → Prop) :
    spectralAdversaryRel P R ≤ generalAdversaryRel P R :=
  Real.sSup_le (fun _ ⟨_, hsym, _, hΓ, h⟩ => h ▸ le_generalAdversaryRel hsym hΓ)
    (generalAdversaryRel_nonneg P R)

/-- Unfolding equation for `spectralAdversary` in terms of `spectralAdversaryRel`. -/
theorem spectralAdversary_eq_rel (P : (ι → α) → Prop) (f : (ι → α) → β) :
    spectralAdversary P f = spectralAdversaryRel P (fun x b => f x = b) := by
  rfl

/-- Unfolding equation for `generalAdversary` in terms of `generalAdversaryRel`. -/
theorem generalAdversary_eq_rel (P : (ι → α) → Prop) (f : (ι → α) → β) :
    generalAdversary P f = generalAdversaryRel P (fun x b => f x = b) := by
  rfl

/-- `ADV(f) ≤ ADV±(f)`: the negative-weight adversary bound is at least the nonnegative spectral
adversary bound. -/
theorem spectralAdversary_le_generalAdversary (P : (ι → α) → Prop) (f : (ι → α) → β) :
    spectralAdversary P f ≤ generalAdversary P f :=
  spectralAdversaryRel_le_generalAdversaryRel P _

end Cslib.Quantum
