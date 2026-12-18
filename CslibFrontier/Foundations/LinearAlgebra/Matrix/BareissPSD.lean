/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.PosDef

import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Bareiss
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Exact-Integer Bareiss PSD Decision Procedure and Entry Bounds

Implements a computable fraction-free Bareiss symmetric Gaussian elimination procedure
`bareissIsPSD : Matrix (Fin d) (Fin d) ℤ → Bool`, together with:

1. **Exact soundness and completeness** (`bareissIsPSD_iff_posSemidef`):
   `bareissIsPSD A = true ↔ (A.map (Int.cast : ℤ → ℝ)).PosSemidef`.
2. **Hadamard intermediate entry and bit-length bounds** (`bareissMaxEntry_le`,
   `bareissEntryBound_size_le`): every intermediate table entry and pivot determinant stays
   bounded by `d! * (K + 1) ^ d` with bit-length `Nat.size ≤ d * (d.size + (K + 1).size) + 2`.

## Main definitions

* `Cslib.Matrix.bareissStep`, `Cslib.Matrix.bareissUnpivotedZero`, `Cslib.Matrix.bareissLoop`,
  `Cslib.Matrix.bareissIsPSD`, `Cslib.Matrix.BareissPrefixInv`: computable fraction-free
  symmetric Bareiss PSD verifier over `ℤ` and its incremental loop invariant.
* `Cslib.Matrix.bareissEntryBound`, `Cslib.Matrix.bareissMaxEntry`: Hadamard entry bound
  `d! * (K + 1) ^ d` and maximum intermediate integer magnitude visited by `bareissLoop`.

## Main results

* `Cslib.Matrix.bareissIsPSD_iff_posSemidef`: `bareissIsPSD A = true` iff `A` is PSD over `ℝ`.
* `Cslib.Matrix.BareissPrefixInv.init`, `Cslib.Matrix.BareissPrefixInv.step`,
  `Cslib.Matrix.BareissPrefixInv.neg_diag`, `Cslib.Matrix.BareissPrefixInv.terminal_iff`,
  `Cslib.Matrix.BareissPrefixInv.pDet_pos`, `Cslib.Matrix.BareissPrefixInv.entry_le`:
  incremental Bareiss soundness and Hadamard bounds.
* `Cslib.Matrix.bareissMaxEntry_le`, `Cslib.Matrix.bareissEntryBound_size_le`: polynomial
  bit-length bounds on all intermediate Bareiss table entries and pivots.
-/

public section

namespace Cslib.Matrix

open _root_.Matrix Finset
open scoped BigOperators Matrix

section ComputableVerifier

/-- One fraction-free Bareiss elimination update on unpivoted `(i, j) ∉ {used} ∪ {p}` using
positive diagonal pivot `T p p` and previous pivot determinant `pDet`. -/
@[expose] def bareissStep {d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ) (used : Fin d → Bool)
    (p : Fin d) (pDet : ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j =>
    if used i || used j || i == p || j == p then 0
    else (T p p * T i j - T i p * T p j) / pDet

/-- All remaining unpivoted `(i, j)` entries of `T` vanish. -/
@[expose] def bareissUnpivotedZero {d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ)
    (used : Fin d → Bool) : Bool :=
  (List.finRange d).all fun i => used i ||
    (List.finRange d).all fun j => used j || decide (T i j = 0)

/-- Recursive Bareiss PSD checker tracking remaining unpivoted count `rem`. -/
@[expose] def bareissLoop {d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ) (used : Fin d → Bool)
    (pDet : ℤ) : ℕ → Bool
  | 0 => !((List.finRange d).any fun i => !used i && decide (T i i < 0)) &&
      bareissUnpivotedZero T used
  | rem + 1 =>
    if (List.finRange d).any fun i => !used i && decide (T i i < 0) then false
    else match (List.finRange d).find? fun p => !used p && decide (0 < T p p) with
      | none => bareissUnpivotedZero T used
      | some p => bareissLoop (bareissStep T used p pDet) (Function.update used p true) (T p p) rem

/-- Computable exact-integer decision procedure checking whether `A ∈ ℤ^{d × d}` is symmetric
positive semidefinite. -/
@[expose] def bareissIsPSD {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) : Bool :=
  decide (Aᵀ = A) && bareissLoop A (fun _ => false) 1 d

/-- Worst-case Hadamard intermediate magnitude bound `d! * (K + 1) ^ d`. -/
@[expose] def bareissEntryBound (d K : ℕ) : ℕ :=
  d.factorial * (K + 1) ^ d

/-- Maximum integer magnitude among `|pDet|`, active unpivoted entries of `T`, and all future
intermediate tables visited by `bareissLoop`. -/
@[expose] def bareissMaxEntry {d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ) (used : Fin d → Bool)
    (pDet : ℤ) : ℕ → ℕ
  | 0 => max pDet.natAbs (Finset.univ.sup fun ij : Fin d × Fin d =>
      if !used ij.1 && !used ij.2 then (T ij.1 ij.2).natAbs else 0)
  | rem + 1 =>
    let cur := max pDet.natAbs (Finset.univ.sup fun ij : Fin d × Fin d =>
      if !used ij.1 && !used ij.2 then (T ij.1 ij.2).natAbs else 0)
    if (List.finRange d).any fun i => !used i && decide (T i i < 0) then cur
    else match (List.finRange d).find? fun p => !used p && decide (0 < T p p) with
      | none => cur
      | some p => max cur (bareissMaxEntry (bareissStep T used p pDet)
          (Function.update used p true) (T p p) rem)

end ComputableVerifier

section SchurComplementEquiv

private noncomputable def splitUnpivotedEquiv {d k : ℕ} (S : Fin k → Fin d)
    (hS : Function.Injective S) :
    Fin k ⊕ { i : Fin d // ∀ a : Fin k, S a ≠ i } ≃ Fin d :=
  Equiv.ofBijective (Sum.elim S Subtype.val)
    ⟨by
      rintro (a₁ | i₁) (a₂ | i₂) h
      · exact congrArg Sum.inl (hS h)
      · exact False.elim (i₂.property a₁ h)
      · exact False.elim (i₁.property a₂ h.symm)
      · exact congrArg Sum.inr (Subtype.ext h),
    fun j => by
      classical
      by_cases h : ∃ a : Fin k, S a = j
      · exact ⟨Sum.inl h.choose, h.choose_spec⟩
      · exact ⟨Sum.inr ⟨j, not_exists.mp h⟩, rfl⟩⟩

private noncomputable def schurComp {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (S : Fin k → Fin d) :
    Matrix { i : Fin d // ∀ a, S a ≠ i } { i : Fin d // ∀ a, S a ≠ i } ℝ :=
  Matrix.of fun i j =>
    A i.val j.val - (fun a => A i.val (S a)) ⬝ᵥ ((A.submatrix S S)⁻¹ *ᵥ fun a => A (S a) j.val)

private theorem dotProduct_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix β β ℝ) (e : α ≃ β) (x : β → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = (x ∘ e) ⬝ᵥ (A.submatrix e e *ᵥ (x ∘ e)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
  rw [← Fintype.sum_equiv e (fun z => x (e z) * ∑ w, A (e z) (e w) * x (e w))
    (fun i => x i * ∑ j, A i j * x j) fun z => by
      congr 1
      exact Fintype.sum_equiv e (fun w => A (e z) (e w) * x (e w))
        (fun j => A (e z) j * x j) fun _ => rfl]

private theorem fromBlocks_quad_identity {k m : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (hB_sym : Bᵀ = B) (hB_det : B.det ≠ 0) (C : Matrix (Fin k) (Fin m) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (y₁ : Fin k → ℝ) (y₂ : Fin m → ℝ) :
    let w := y₁ + B⁻¹ *ᵥ (C *ᵥ y₂)
    Sum.elim y₁ y₂ ⬝ᵥ (Matrix.fromBlocks B C Cᵀ D *ᵥ Sum.elim y₁ y₂) =
      w ⬝ᵥ (B *ᵥ w) + y₂ ⬝ᵥ ((D - Cᵀ * B⁻¹ * C) *ᵥ y₂) := by
  intro w
  have hBBinv : B *ᵥ (B⁻¹ *ᵥ (C *ᵥ y₂)) = C *ᵥ y₂ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB_det), one_mulVec]
  have hcross1 : (B⁻¹ *ᵥ (C *ᵥ y₂)) ⬝ᵥ (B *ᵥ y₁) = y₁ ⬝ᵥ (C *ᵥ y₂) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hB_sym, hBBinv, dotProduct_comm]
  have hct_vec (z : Fin k → ℝ) : y₂ ⬝ᵥ (Cᵀ *ᵥ z) = z ⬝ᵥ (C *ᵥ y₂) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm]
  have hquad : (B⁻¹ *ᵥ (C *ᵥ y₂)) ⬝ᵥ (B *ᵥ (B⁻¹ *ᵥ (C *ᵥ y₂))) =
      y₂ ⬝ᵥ ((Cᵀ * B⁻¹ * C) *ᵥ y₂) := by
    rw [hBBinv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hct_vec]
  have hlhs : Sum.elim y₁ y₂ ⬝ᵥ (Matrix.fromBlocks B C Cᵀ D *ᵥ Sum.elim y₁ y₂) =
      y₁ ⬝ᵥ (B *ᵥ y₁) + y₁ ⬝ᵥ (C *ᵥ y₂) + y₂ ⬝ᵥ (Cᵀ *ᵥ y₁) + y₂ ⬝ᵥ (D *ᵥ y₂) := by
    rw [Matrix.fromBlocks_mulVec]
    change Sum.elim y₁ y₂ ⬝ᵥ Sum.elim (B *ᵥ y₁ + C *ᵥ y₂) (Cᵀ *ᵥ y₁ + D *ᵥ y₂) = _
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      mul_add, Finset.sum_add_distrib]; ring
  rw [hlhs, hct_vec y₁]; dsimp only [w]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross1, hquad, hBBinv,
    Matrix.sub_mulVec, dotProduct_sub]; ring

private theorem sym_entry {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hAsym : Aᵀ = A) (u v : Fin d) :
    A v u = A u v := by simpa using congrFun (congrFun hAsym u) v

private theorem schurComp_isHermitian {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsym : Aᵀ = A) {S : Fin k → Fin d} : (schurComp A S).IsHermitian := by
  let B := A.submatrix S S
  have hBinv : B⁻¹ᵀ = B⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, show Bᵀ = B from ext fun a b => sym_entry hAsym (S a) (S b)]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j; simp only [Matrix.transpose_apply, schurComp, Matrix.of_apply]
  have hdot : (fun a => A j.val (S a)) ⬝ᵥ (B⁻¹ *ᵥ fun a => A (S a) i.val) =
      (fun a => A i.val (S a)) ⬝ᵥ (B⁻¹ *ᵥ fun a => A (S a) j.val) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hBinv, dotProduct_comm]
    congr 1; · funext a; exact sym_entry hAsym _ _
    · congr 1; funext a; exact sym_entry hAsym _ _
  rw [sym_entry hAsym i.val j.val, hdot]

private theorem submatrix_schur_quad_eq {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsym : Aᵀ = A) {S : Fin k → Fin d} (hS : Function.Injective S)
    (hB_pd : (A.submatrix S S).PosDef) :
    let U := { i : Fin d // ∀ a : Fin k, S a ≠ i }
    let eU := Fintype.equivFin U
    let e := (Equiv.sumCongr (Equiv.refl (Fin k)) eU.symm).trans (splitUnpivotedEquiv S hS)
    let B := A.submatrix S S
    let C : Matrix (Fin k) (Fin (Fintype.card U)) ℝ := Matrix.of fun a j => A (S a) (eU.symm j).val
    ∀ (y₁ : Fin k → ℝ) (y₂ : Fin (Fintype.card U) → ℝ),
      (Sum.elim y₁ y₂) ⬝ᵥ (A.submatrix e e *ᵥ Sum.elim y₁ y₂) =
        (y₁ + B⁻¹ *ᵥ (C *ᵥ y₂)) ⬝ᵥ (B *ᵥ (y₁ + B⁻¹ *ᵥ (C *ᵥ y₂))) +
          y₂ ⬝ᵥ ((schurComp A S).submatrix eU.symm eU.symm *ᵥ y₂) := by
  intro U eU e B C y₁ y₂
  let D : Matrix (Fin (Fintype.card U)) (Fin (Fintype.card U)) ℝ :=
    Matrix.of fun i j => A (eU.symm i).val (eU.symm j).val
  have hB_sym : Bᵀ = B := by ext a b; exact sym_entry hAsym (S a) (S b)
  have hsub : A.submatrix e e = Matrix.fromBlocks B C Cᵀ D := by
    ext (a | i) (b | j) <;> first | rfl | exact sym_entry hAsym (S b) (eU.symm i).val
  have hSchur_eq : (schurComp A S).submatrix eU.symm eU.symm = D - Cᵀ * B⁻¹ * C := by
    ext i j
    sum_ring [schurComp, Matrix.submatrix_apply, Matrix.of_apply, Matrix.sub_apply, D,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, C, B,
      fun b => sym_entry hAsym (eU.symm i).val (S b)]
  rw [hsub, hSchur_eq]
  exact fromBlocks_quad_identity B hB_sym hB_pd.det_pos.ne' C D y₁ y₂

private theorem posSemidef_iff_schurComp {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsym : Aᵀ = A) {S : Fin k → Fin d} (hS : Function.Injective S)
    (hB_pd : (A.submatrix S S).PosDef) :
    A.PosSemidef ↔ (schurComp A S).PosSemidef := by
  let U := { i : Fin d // ∀ a : Fin k, S a ≠ i }
  let eU := Fintype.equivFin U
  let e := (Equiv.sumCongr (Equiv.refl (Fin k)) eU.symm).trans (splitUnpivotedEquiv S hS)
  let B := A.submatrix S S
  let C : Matrix (Fin k) (Fin (Fintype.card U)) ℝ := Matrix.of fun a j => A (S a) (eU.symm j).val
  have hHermA : A.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hq := submatrix_schur_quad_eq hAsym hS hB_pd
  constructor
  · intro hA
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (schurComp_isHermitian hAsym) fun u => ?_
    let y₂ : Fin (Fintype.card U) → ℝ := u ∘ eU.symm
    let y₁ : Fin k → ℝ := -(B⁻¹ *ᵥ (C *ᵥ y₂))
    have h1 := hq y₁ y₂
    have hdot_eq : y₂ ⬝ᵥ ((schurComp A S).submatrix eU.symm eU.symm *ᵥ y₂) =
        u ⬝ᵥ (schurComp A S *ᵥ u) := (dotProduct_submatrix_equiv (schurComp A S) eU.symm u).symm
    have h0 : y₁ + B⁻¹ *ᵥ (C *ᵥ y₂) = 0 := neg_add_cancel _
    rw [h0, Matrix.mulVec_zero, dotProduct_zero, zero_add, hdot_eq] at h1
    have h2 := (hA.submatrix e).dotProduct_mulVec_nonneg (Sum.elim y₁ y₂)
    simp only [star_trivial] at h2 ⊢; linarith
  · intro hS_psd
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHermA fun x => ?_
    let y : Fin k ⊕ Fin (Fintype.card U) → ℝ := x ∘ e
    have hy : y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) :=
      funext fun z => by rcases z with _ | _ <;> rfl
    have h1 :=
      hB_pd.posSemidef.dotProduct_mulVec_nonneg ((y ∘ Sum.inl) + B⁻¹ *ᵥ (C *ᵥ (y ∘ Sum.inr)))
    have h2 := (hS_psd.submatrix eU.symm).dotProduct_mulVec_nonneg (y ∘ Sum.inr)
    simp only [star_trivial] at h1 h2 ⊢
    rw [dotProduct_submatrix_equiv A e x]
    change 0 ≤ y ⬝ᵥ (A.submatrix e e *ᵥ y)
    rw [hy, hq]; linarith

private theorem posDef_snoc_of_schur_pos {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsym : Aᵀ = A) {S : Fin k → Fin d}
    (hB_pd : (A.submatrix S S).PosDef) {p : Fin d} (hp : ∀ a : Fin k, S a ≠ p)
    (hsp : 0 < schurComp A S ⟨p, hp⟩ ⟨p, hp⟩) :
    (A.submatrix (Fin.snoc S p) (Fin.snoc S p)).PosDef := by
  let B := A.submatrix S S
  let C : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun a _ => A (S a) p
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => A p p
  have hB_sym : Bᵀ = B := by ext a b; exact sym_entry hAsym (S a) (S b)
  let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
  have hsub : (A.submatrix (Fin.snoc S p) (Fin.snoc S p)).submatrix e e =
      Matrix.fromBlocks B C Cᵀ D := by
    have hca (a : Fin k) : (Fin.snoc S p : Fin (k + 1) → Fin d) (Fin.castAdd 1 a) = S a :=
      Fin.snoc_castSucc (α := fun _ => Fin d) p S a
    have hna (i : Fin 1) : (Fin.snoc S p : Fin (k + 1) → Fin d) (Fin.natAdd k i) = p := by
      rw [show Fin.natAdd k i = Fin.last k from Fin.ext (by simp)]
      exact Fin.snoc_last (α := fun _ => Fin d) p S
    ext x w
    rcases x with a | i <;> rcases w with b | j
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, e, finSumFinEquiv_apply_left,
        hca, B]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, e, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, hca, hna, C, Matrix.of_apply]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, e,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hca, hna, C, Matrix.of_apply]
      exact sym_entry hAsym (S b) p
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, e, finSumFinEquiv_apply_right,
        hna, D, Matrix.of_apply]
  have hSchur1 : (D - Cᵀ * B⁻¹ * C) 0 0 = schurComp A S ⟨p, hp⟩ ⟨p, hp⟩ := by
    sum_ring [D, C, B, schurComp, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.mulVec, dotProduct, fun a => sym_entry hAsym p (S a)]
  have hHermSnoc : (A.submatrix (Fin.snoc S p) (Fin.snoc S p)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; exact sym_entry hAsym _ _
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHermSnoc fun x hx => ?_
  let y := x ∘ e
  have hy : y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) :=
    funext fun z => by rcases z with _ | _ <;> rfl
  simp only [star_trivial]
  rw [dotProduct_submatrix_equiv (A.submatrix (Fin.snoc S p) (Fin.snoc S p)) e x]
  change 0 < y ⬝ᵥ ((A.submatrix (Fin.snoc S p) (Fin.snoc S p)).submatrix e e *ᵥ y)
  rw [hy, hsub, fromBlocks_quad_identity B hB_sym hB_pd.det_pos.ne' C D (y ∘ Sum.inl) (y ∘ Sum.inr)]
  rw [show (y ∘ Sum.inr) ⬝ᵥ ((D - Cᵀ * B⁻¹ * C) *ᵥ (y ∘ Sum.inr)) =
      y (Sum.inr 0) ^ 2 * schurComp A S ⟨p, hp⟩ ⟨p, hp⟩ by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Function.comp_apply]
      rw [← hSchur1]; simp only [Matrix.sub_apply]; ring]
  by_cases hy2 : y (Sum.inr 0) = 0
  · have hy1 : (y ∘ Sum.inl) + B⁻¹ *ᵥ (C *ᵥ (y ∘ Sum.inr)) ≠ 0 := fun h0 => hx (funext fun i => by
      have hi := e.apply_symm_apply i
      rcases hsi : e.symm i with a | j
      · have hcy : C *ᵥ (y ∘ Sum.inr) = 0 := by
          ext t; simp [Matrix.mulVec, dotProduct, Function.comp_apply, hy2]
        rw [hcy, Matrix.mulVec_zero, add_zero] at h0
        have ha := congrFun h0 a; change x (e (Sum.inl a)) = 0 at ha; rwa [← hsi, hi] at ha
      · fin_cases j; change x i = 0; rw [← hi, hsi]; exact hy2)
    have hpos := hB_pd.dotProduct_mulVec_pos hy1
    simp only [star_trivial] at hpos; rw [hy2, zero_pow two_ne_zero, zero_mul, add_zero]; exact hpos
  · have h1 := hB_pd.posSemidef.dotProduct_mulVec_nonneg
        ((y ∘ Sum.inl) + B⁻¹ *ᵥ (C *ᵥ (y ∘ Sum.inr)))
    simp only [star_trivial] at h1; linarith [mul_pos (sq_pos_of_ne_zero hy2) hsp]

end SchurComplementEquiv

section BareissSoundnessAndCompleteness

/-- Invariant characterizing valid intermediate tables `(T, used, pDet)` during unpivoted
symmetric fraction-free Bareiss elimination on `A`. -/
def BareissPrefixInv {d : ℕ} (A T : Matrix (Fin d) (Fin d) ℤ) (used : Fin d → Bool)
    (pDet : ℤ) : Prop :=
  Aᵀ = A ∧
  ∃ (k : ℕ) (S : Fin k → Fin d),
    Function.Injective S ∧
    (∀ i : Fin d, used i = true ↔ ∃ a : Fin k, S a = i) ∧
    pDet = Matrix.pivotDet A S S ∧
    0 < pDet ∧
    ((A.submatrix S S).map (Int.cast : ℤ → ℝ)).PosDef ∧
    (∀ i j : Fin d, used i = false → used j = false → T i j = Matrix.bareissMatrix A S S i j) ∧
    (∀ i j : Fin d, used i = true ∨ used j = true → T i j = 0)

private def bareissInv {d : ℕ} (A T : Matrix (Fin d) (Fin d) ℤ) (used : Fin d → Bool)
    (pDet : ℤ) (rem : ℕ) : Prop :=
  BareissPrefixInv A T used pDet ∧ rem = (Finset.univ.filter fun i : Fin d => used i = false).card

private theorem schurComp_eq_bareiss_div {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {S : Fin k → Fin d} (hB_pd : ((A.submatrix S S).map (Int.cast : ℤ → ℝ)).PosDef)
    {i j : Fin d} (hi : ∀ a, S a ≠ i) (hj : ∀ a, S a ≠ j) :
    ((Matrix.pivotDet A S S : ℤ) : ℝ) *
        schurComp (A.map (Int.cast : ℤ → ℝ)) S ⟨i, hi⟩ ⟨j, hj⟩ =
      ((Matrix.bareissMatrix A S S i j : ℤ) : ℝ) := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  let A_R := A.map f
  have hdet : (A_R.submatrix S S).det ≠ 0 := hB_pd.det_pos.ne'
  have hbord := Matrix.det_border hdet (fun a => A_R (S a) j) (fun a => A_R i (S a)) (A_R i j)
  have hpd_eq : (A_R.submatrix S S).det = ((Matrix.pivotDet A S S : ℤ) : ℝ) := by
    change (A_R.submatrix S S).det = f (Matrix.pivotDet A S S)
    rw [← Matrix.pivotDet, ← Matrix.map_pivotDet f A S S]
  let eqU : Fin k ⊕ Unit ≃ Fin (k + 1) :=
    (Equiv.sumCongr (Equiv.refl (Fin k)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  have hsnoc : (Matrix.border (A_R.submatrix S S) (fun a => A_R (S a) j)
      (fun a => A_R i (S a)) (A_R i j)).det =
      (A_R.submatrix (Fin.snoc S i) (Fin.snoc S j)).det := by
    have heq_l (a : Fin k) : eqU (Sum.inl a) = a.castSucc := rfl
    have heq_r (u : Unit) : eqU (Sum.inr u) = Fin.last k := rfl
    rw [← Matrix.det_submatrix_equiv_self eqU]
    congr 1; ext a b
    rcases a with u | ⟨⟩ <;> rcases b with v | ⟨⟩ <;>
      simp [Matrix.border, Matrix.submatrix_apply, heq_l, heq_r]
  have hbar : (A_R.submatrix (Fin.snoc S i) (Fin.snoc S j)).det =
      ((Matrix.bareissMatrix A S S i j : ℤ) : ℝ) := by
    have hmb : (Matrix.bareissMatrix A S S).map f i j = Matrix.bareissMatrix A_R S S i j :=
      congrFun (congrFun (Matrix.map_bareissMatrix f A S S) i) j
    change (A_R.submatrix (Fin.snoc S i) (Fin.snoc S j)).det = f (Matrix.bareissMatrix A S S i j)
    rw [← Matrix.bareissMatrix_nonPivot A_R S hi j, ← hmb]
    rfl
  rw [← hpd_eq, ← hbar, ← hsnoc]
  exact hbord.symm

private theorem int_map_sym {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} (hAsym : Aᵀ = A) :
    (A.map (Int.cast : ℤ → ℝ))ᵀ = A.map Int.cast := by
  ext a b; simpa using congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hAsym a) b)

private theorem submatrix_int_pd {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} {S : Fin k → Fin d}
    (hB : ((A.submatrix S S).map (Int.cast : ℤ → ℝ)).PosDef) :
    ((A.map (Int.cast : ℤ → ℝ)).submatrix S S).PosDef := by
  simpa [Matrix.submatrix_map] using hB

private theorem neg_diag_not_posSemidef {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hAsym : Aᵀ = A) {S : Fin k → Fin d} (hS : Function.Injective S)
    (hB_pd : ((A.submatrix S S).map (Int.cast : ℤ → ℝ)).PosDef) (hp : 0 < Matrix.pivotDet A S S)
    {i : Fin d} (hi : ∀ a, S a ≠ i) (hneg : Matrix.bareissMatrix A S S i i < 0) :
    ¬ (A.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  rw [posSemidef_iff_schurComp (int_map_sym hAsym) hS (submatrix_int_pd hB_pd)]
  intro hSc
  have hd : 0 ≤ schurComp (A.map (Int.cast : ℤ → ℝ)) S ⟨i, hi⟩ ⟨i, hi⟩ := hSc.diag_nonneg
  have heq := schurComp_eq_bareiss_div hB_pd hi hi
  have hpd_pos : (0 : ℝ) < ((Matrix.pivotDet A S S : ℤ) : ℝ) := by exact_mod_cast hp
  have hlt : ((Matrix.bareissMatrix A S S i i : ℤ) : ℝ) < 0 := by exact_mod_cast hneg
  nlinarith

private theorem zero_diag_nonzero_off_not_posSemidef {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hAsym : Aᵀ = A) {S : Fin k → Fin d} (hS : Function.Injective S)
    (hB_pd : ((A.submatrix S S).map (Int.cast : ℤ → ℝ)).PosDef) (hp : 0 < Matrix.pivotDet A S S)
    (hdiag0 : ∀ i, (∀ a, S a ≠ i) → Matrix.bareissMatrix A S S i i = 0)
    {i j : Fin d} (hi : ∀ a, S a ≠ i) (hj : ∀ a, S a ≠ j)
    (hne : Matrix.bareissMatrix A S S i j ≠ 0) :
    ¬ (A.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  rw [posSemidef_iff_schurComp (int_map_sym hAsym) hS (submatrix_int_pd hB_pd)]
  intro hSc
  have hpd_pos : (0 : ℝ) < Matrix.pivotDet A S S := by exact_mod_cast hp
  have hii : schurComp (A.map Int.cast) S ⟨i, hi⟩ ⟨i, hi⟩ = 0 := by
    have heq := schurComp_eq_bareiss_div hB_pd hi hi
    rw [hdiag0 i hi, Int.cast_zero] at heq; exact (mul_eq_zero.mp heq).resolve_left hpd_pos.ne'
  have hij_ne : schurComp (A.map Int.cast) S ⟨i, hi⟩ ⟨j, hj⟩ ≠ 0 := fun h0 => hne (by
    have heq := schurComp_eq_bareiss_div hB_pd hi hj
    rw [h0, mul_zero] at heq; exact Int.cast_eq_zero.mp heq.symm)
  have h0i : (schurComp (A.map Int.cast) S *ᵥ Pi.single ⟨i, hi⟩ 1) ⟨j, hj⟩ = 0 := by
    have hz : schurComp (A.map Int.cast) S *ᵥ Pi.single ⟨i, hi⟩ 1 = 0 :=
      (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hSc (x := Pi.single ⟨i, hi⟩ 1)).mp (by
        rw [star_trivial, single_dotProduct, one_mul, Matrix.mulVec_single_one]; exact hii)
    exact congrFun hz ⟨j, hj⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at h0i
  have hsym := congrFun (congrFun hSc.isHermitian.eq ⟨j, hj⟩) ⟨i, hi⟩
  simp only [Matrix.conjTranspose_apply, star_trivial] at hsym
  exact hij_ne (hsym.trans h0i)

private theorem bareissUnpivotedZero_iff {d k : ℕ} {A T : Matrix (Fin d) (Fin d) ℤ}
    {used : Fin d → Bool} {S : Fin k → Fin d}
    (hused : ∀ i, used i = true ↔ ∃ a, S a = i)
    (hT : ∀ i j, used i = false → used j = false → T i j = Matrix.bareissMatrix A S S i j) :
    bareissUnpivotedZero T used = true ↔
      ∀ i j : Fin d, (∀ a, S a ≠ i) → (∀ a, S a ≠ j) → Matrix.bareissMatrix A S S i j = 0 := by
  simp only [bareissUnpivotedZero, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    decide_eq_true_eq, true_implies]
  constructor
  · intro h i j hi hj
    have hui : used i = false := Bool.eq_false_iff.mpr fun ht => by
      obtain ⟨a, ha⟩ := (hused i).mp ht; exact hi a ha
    have huj : used j = false := Bool.eq_false_iff.mpr fun ht => by
      obtain ⟨a, ha⟩ := (hused j).mp ht; exact hj a ha
    rcases h i with hti | hjall
    · exact absurd hti (by simp [hui])
    · rcases hjall j with htj | h0
      · exact absurd htj (by simp [huj])
      · rw [← hT i j hui huj, h0]
  · intro h i
    rcases hi_b : used i with _ | _
    · right; intro j
      rcases hj_b : used j with _ | _
      · right; rw [hT i j hi_b hj_b]
        exact h i j (fun a ha => by have := (hused i).mpr ⟨a, ha⟩; simp [hi_b] at this)
          (fun a ha => by have := (hused j).mpr ⟨a, ha⟩; simp [hj_b] at this)
      · left; rfl
    · left; rfl

/-- Initial Bareiss invariant for a symmetric integer matrix `A`. -/
theorem BareissPrefixInv.init {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} (hAsym : Aᵀ = A) :
    BareissPrefixInv A A (fun _ => false) 1 := by
  refine ⟨hAsym, 0, Fin.elim0, fun a => a.elim0, fun i => by simp,
    (Matrix.pivotDet_zero A _ _).symm, one_pos, ?_,
    fun i j _ _ => by rw [Matrix.bareissMatrix_zero],
    fun i j hij => by rcases hij with h | h <;> simp at h⟩
  exact Matrix.PosDef.of_dotProduct_mulVec_pos (by rw [Matrix.IsHermitian]; ext a; exact a.elim0)
    fun x hx => absurd (funext fun a => a.elim0) hx

/-- Advancing one positive unpivoted diagonal pivot `p` preserves `BareissPrefixInv`. -/
theorem BareissPrefixInv.step {d : ℕ} {A T : Matrix (Fin d) (Fin d) ℤ} {used : Fin d → Bool}
    {pDet : ℤ} (hInv : BareissPrefixInv A T used pDet) {p : Fin d}
    (hp_used : used p = false) (hp_pos : 0 < T p p) :
    BareissPrefixInv A (bareissStep T used p pDet) (Function.update used p true) (T p p) := by
  rcases hInv with ⟨hAsym, k, S, hSinj, hused, hpDet, hpDet_pos, hB_pd, hT, _⟩
  have hp_unp : ∀ a : Fin k, S a ≠ p := fun a ha => by
    have := (hused p).mpr ⟨a, ha⟩; simp [hp_used] at this
  have hS'_inj : Function.Injective (Fin.snoc S p) :=
    Fin.snoc_injective_of_injective hSinj fun ⟨a, ha⟩ => hp_unp a ha
  have hused' : ∀ i : Fin d, Function.update used p true i = true ↔ ∃ a : Fin (k + 1),
      (Fin.snoc S p : Fin (k + 1) → Fin d) a = i := fun i => by
    by_cases hip : i = p
    · rw [hip, Function.update_self]; exact ⟨fun _ => ⟨Fin.last k, by simp⟩, fun _ => rfl⟩
    · rw [Function.update_of_ne hip, hused]
      refine ⟨fun ⟨a, ha⟩ => ⟨a.castSucc, by simpa using ha⟩, fun ⟨a, ha⟩ => ?_⟩
      cases a using Fin.lastCases with
      | last => simp at ha; exact absurd ha.symm hip
      | cast a' => exact ⟨a', by simpa using ha⟩
  have hTp_bar := hT p p hp_used hp_used
  have hpDet' : T p p = Matrix.pivotDet A (Fin.snoc S p) (Fin.snoc S p) := by
    rw [hTp_bar, Matrix.bareissMatrix_nonPivot A S hp_unp p]; rfl
  have hschur_pos : 0 < schurComp (A.map (Int.cast : ℤ → ℝ)) S ⟨p, hp_unp⟩ ⟨p, hp_unp⟩ := by
    have heq := schurComp_eq_bareiss_div hB_pd hp_unp hp_unp
    rw [← hTp_bar] at heq
    have hpd_r : (0 : ℝ) < ((Matrix.pivotDet A S S : ℤ) : ℝ) := hpDet ▸ by exact_mod_cast hpDet_pos
    have hp_r : (0 : ℝ) < ((T p p : ℤ) : ℝ) := by exact_mod_cast hp_pos
    nlinarith
  refine ⟨hAsym, k + 1, Fin.snoc S p, hS'_inj, hused', hpDet', hp_pos, by
    simpa [Matrix.submatrix_map] using
      posDef_snoc_of_schur_pos (int_map_sym hAsym) (submatrix_int_pd hB_pd) hp_unp hschur_pos,
    fun i j hi hj => ?_, fun i j hij => ?_⟩
  · have hip : i ≠ p := fun h => by subst h; simp at hi
    have hjp : j ≠ p := fun h => by subst h; simp at hj
    rw [Function.update_of_ne hip] at hi; rw [Function.update_of_ne hjp] at hj
    simp only [bareissStep, Matrix.of_apply, hi, hj, beq_false_of_ne hip, beq_false_of_ne hjp,
      Bool.false_or]
    rw [hTp_bar, hT i j hi hj, hT i p hi hp_used, hT p j hp_used hj, hpDet]
    exact Matrix.bareissStep_ediv_eq_int A (hpDet ▸ hpDet_pos).ne' hp_unp p
      (hTp_bar ▸ hp_pos).ne' hip j
  · simp only [bareissStep, Matrix.of_apply]
    rcases hij with hi | hj
    · by_cases hip : i = p
      · subst hip; simp
      · rw [Function.update_of_ne hip] at hi; simp [hi]
    · by_cases hjp : j = p
      · subst hjp; simp
      · rw [Function.update_of_ne hjp] at hj; simp [hj]

/-- The previous pivot determinant in `BareissPrefixInv` is strictly positive. -/
theorem BareissPrefixInv.pDet_pos {d : ℕ} {A T : Matrix (Fin d) (Fin d) ℤ} {used : Fin d → Bool}
    {pDet : ℤ} (hInv : BareissPrefixInv A T used pDet) : 0 < pDet := by
  rcases hInv with ⟨_, _, _, _, _, _, h, _⟩; exact h

/-- A negative unpivoted diagonal entry during Bareiss elimination refutes `PosSemidef`. -/
theorem BareissPrefixInv.neg_diag {d : ℕ} {A T : Matrix (Fin d) (Fin d) ℤ} {used : Fin d → Bool}
    {pDet : ℤ} (hInv : BareissPrefixInv A T used pDet) {i : Fin d}
    (hi : used i = false) (hneg : T i i < 0) :
    ¬ (A.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  rcases hInv with ⟨hAsym, k, S, hSinj, hused, hpDet, hpDet_pos, hB_pd, hT, _⟩
  have hi_unp : ∀ a, S a ≠ i := fun a ha => by
    have := (hused i).mpr ⟨a, ha⟩; simp [hi] at this
  exact neg_diag_not_posSemidef hAsym hSinj hB_pd (hpDet ▸ hpDet_pos) hi_unp
    (hT i i hi hi ▸ hneg)

/-- When all unpivoted diagonal entries vanish, `bareissUnpivotedZero T used = true` iff `A` is
real positive semidefinite. -/
theorem BareissPrefixInv.terminal_iff {d : ℕ} {A T : Matrix (Fin d) (Fin d) ℤ} {used : Fin d → Bool}
    {pDet : ℤ} (hInv : BareissPrefixInv A T used pDet)
    (hdiag0 : ∀ i : Fin d, used i = false → T i i = 0) :
    bareissUnpivotedZero T used = true ↔ (A.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  rcases hInv with ⟨hAsym, k, S, hSinj, hused, hpDet, hpDet_pos, hB_pd, hT, _⟩
  have hb0 (i : Fin d) (hi : ∀ a, S a ≠ i) : Matrix.bareissMatrix A S S i i = 0 := by
    have hui : used i = false := Bool.eq_false_iff.mpr fun ht => by
      obtain ⟨a, ha⟩ := (hused i).mp ht; exact hi a ha
    rw [← hT i i hui hui]; exact hdiag0 i hui
  rw [bareissUnpivotedZero_iff hused hT]
  refine ⟨fun h0 => ?_, fun hPSD i j hi hj => ?_⟩
  · rw [posSemidef_iff_schurComp (int_map_sym hAsym) hSinj (submatrix_int_pd hB_pd)]
    have hS0 : schurComp (A.map (Int.cast : ℤ → ℝ)) S = 0 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      have heq := schurComp_eq_bareiss_div hB_pd hi hj
      rw [h0 i j hi hj, Int.cast_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_left (by exact_mod_cast (hpDet ▸ hpDet_pos).ne')
    simpa [hS0] using Matrix.PosSemidef.zero
  · by_contra hne
    exact zero_diag_nonzero_off_not_posSemidef hAsym hSinj hB_pd (hpDet ▸ hpDet_pos)
      hb0 hi hj hne hPSD

private theorem bareissInv_step {d rem : ℕ} {A T : Matrix (Fin d) (Fin d) ℤ} {used : Fin d → Bool}
    {pDet : ℤ} (hInv : bareissInv A T used pDet (rem + 1)) {p : Fin d}
    (hp_used : used p = false) (hp_pos : 0 < T p p) :
    bareissInv A (bareissStep T used p pDet) (Function.update used p true) (T p p) rem := by
  refine ⟨hInv.1.step hp_used hp_pos, ?_⟩
  have hfil : (Finset.univ.filter fun i => Function.update used p true i = false) =
      (Finset.univ.filter fun i => used i = false).erase p := by
    ext i; simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases hip : i = p <;> simp [hip, Function.update_of_ne]
  have hrem := hInv.2
  have hcard := Finset.card_erase_of_mem (s := Finset.univ.filter fun i : Fin d => used i = false)
    (mem_filter.mpr ⟨mem_univ _, hp_used⟩)
  rw [hfil]; omega

private theorem bareissLoop_iff_posSemidef {d : ℕ} :
    ∀ (rem : ℕ) (A T : Matrix (Fin d) (Fin d) ℤ) (used : Fin d → Bool) (pDet : ℤ),
      bareissInv A T used pDet rem →
      (bareissLoop T used pDet rem = true ↔ (A.map (Int.cast : ℤ → ℝ)).PosSemidef)
  | 0, A, T, used, pDet, hInv => by
    have hall : ∀ i : Fin d, used i = true := fun i => Bool.eq_true_of_not_eq_false fun hf => by
      have hc : 0 < (Finset.univ.filter fun j : Fin d => used j = false).card :=
        Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hf⟩⟩
      have := hInv.2; omega
    have hloop : bareissLoop T used pDet 0 = true := by
      simp [bareissLoop, bareissUnpivotedZero, hall]
    simp only [hloop, true_iff]
    exact (hInv.1.terminal_iff (fun i hi => by simp [hall i] at hi)).mp (by
      simp [bareissUnpivotedZero, hall])
  | rem + 1, A, T, used, pDet, hInv => by
    dsimp only [bareissLoop]
    by_cases hneg : (List.finRange d).any (fun i => !used i && decide (T i i < 0)) = true
    · rw [ite_eq_left hneg, Bool.false_eq_true, false_iff]
      obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hneg
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hi
      exact hInv.1.neg_diag hi.1 hi.2
    · rw [ite_eq_right hneg]
      cases hfind : (List.finRange d).find? (fun p => !used p && decide (0 < T p p)) with
      | none =>
        refine hInv.1.terminal_iff fun i hui => le_antisymm ?_ ?_
        · exact not_lt.mp fun hpos => by
            simpa [hui, hpos] using List.find?_eq_none.mp hfind i (List.mem_finRange i)
        · exact not_lt.mp fun hlt => absurd
            (List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [hui, hlt]⟩) hneg
      | some p =>
        have hp_spec := List.find?_some hfind
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp_spec
        exact bareissLoop_iff_posSemidef rem A (bareissStep T used p pDet)
          (Function.update used p true) (T p p) (bareissInv_step hInv hp_spec.1 hp_spec.2)

/-- **Bareiss PSD exact soundness and completeness**: `bareissIsPSD A = true` iff
`A.map Int.cast` is real positive semidefinite. -/
theorem bareissIsPSD_iff_posSemidef {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    bareissIsPSD A = true ↔ (A.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  by_cases hAsym : Aᵀ = A
  · rw [bareissIsPSD, Bool.and_eq_true, decide_eq_true_eq, and_iff_right hAsym]
    exact bareissLoop_iff_posSemidef d A A (fun _ => false) 1 ⟨.init hAsym, by simp⟩
  · have hno : ¬ (A.map (Int.cast : ℤ → ℝ)).PosSemidef := fun hPSD => hAsym (by
      ext i j; have h := congrFun (congrFun hPSD.isHermitian.eq i) j
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.map_apply] at h
      exact Int.cast_injective h)
    simp [bareissIsPSD, hAsym, hno]

end BareissSoundnessAndCompleteness

section BareissEntryBounds

/-- Every entry of `T` and pivot determinant `pDet` satisfying `BareissPrefixInv` obeys the
Hadamard magnitude bound `bareissEntryBound d K`. -/
theorem BareissPrefixInv.entry_le {d K : ℕ} {A T : Matrix (Fin d) (Fin d) ℤ} {used : Fin d → Bool}
    {pDet : ℤ} (hInv : BareissPrefixInv A T used pDet) (hK : ∀ i j : Fin d, |A i j| ≤ K) :
    (∀ i j : Fin d, (T i j).natAbs ≤ bareissEntryBound d K) ∧
      pDet.natAbs ≤ bareissEntryBound d K := by
  rcases hInv with ⟨_, k, S, hSinj, hused, hpDet, _, _, hT, hZ⟩
  have hkd : k ≤ d := by simpa using Fintype.card_le_of_injective S hSinj
  have hp : pDet.natAbs ≤ bareissEntryBound d K := by
    rw [hpDet]
    have hle2 : (k.factorial * K ^ k : ℕ) ≤ d.factorial * (K + 1) ^ d := Nat.mul_le_mul
      (Nat.factorial_le hkd) ((Nat.pow_le_pow_left (Nat.le_succ K) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos K) hkd))
    exact Int.ofNat_le.mp ((Int.natCast_natAbs _).symm ▸
      (Matrix.abs_pivotDet_le A hK S S).trans (by exact_mod_cast hle2))
  refine ⟨fun i j => ?_, hp⟩
  by_cases hij : used i = false ∧ used j = false
  · have hk_lt : k < d := by
      simpa using Fintype.card_lt_of_injective_of_notMem S hSinj (b := i) fun ⟨a, ha⟩ =>
        by have := (hused i).mpr ⟨a, ha⟩; simp [hij.1] at this
    rw [hT i j hij.1 hij.2]
    have hle2 : ((k + 1).factorial * (K + 1) ^ (k + 1) : ℕ) ≤ d.factorial * (K + 1) ^ d :=
      Nat.mul_le_mul (Nat.factorial_le hk_lt) (Nat.pow_le_pow_right (Nat.succ_pos K) hk_lt)
    exact Int.ofNat_le.mp ((Int.natCast_natAbs _).symm ▸
      (Matrix.abs_bareissMatrix_le A hK hSinj S i j).trans (by exact_mod_cast hle2))
  · have hz : used i = true ∨ used j = true := by
      cases hi : used i <;> cases hj : used j <;> simp_all
    rw [hZ i j hz, Int.natAbs_zero]; exact Nat.zero_le _

private theorem bareissMaxEntry_le_of_inv {d K : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hK : ∀ i j : Fin d, |A i j| ≤ K) :
    ∀ (rem : ℕ) (T : Matrix (Fin d) (Fin d) ℤ) (used : Fin d → Bool) (pDet : ℤ),
      bareissInv A T used pDet rem → bareissMaxEntry T used pDet rem ≤ bareissEntryBound d K
  | 0, T, used, pDet, hInv => by
    have hb := hInv.1.entry_le hK
    exact max_le hb.2 <| Finset.sup_le fun ij _ => by
      split_ifs <;> [exact hb.1 ij.1 ij.2; exact Nat.zero_le _]
  | rem + 1, T, used, pDet, hInv => by
    have hb := hInv.1.entry_le hK
    have hcur : max pDet.natAbs (Finset.univ.sup fun ij : Fin d × Fin d =>
        if !used ij.1 && !used ij.2 then (T ij.1 ij.2).natAbs else 0) ≤
        bareissEntryBound d K := max_le hb.2 <| Finset.sup_le fun ij _ => by
      split_ifs <;> [exact hb.1 ij.1 ij.2; exact Nat.zero_le _]
    dsimp only [bareissMaxEntry]; split_ifs
    · exact hcur
    · cases hfind : (List.finRange d).find? fun p => !used p && decide (0 < T p p) with
      | none => exact hcur
      | some p =>
        have hp_spec := List.find?_some hfind
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp_spec
        exact max_le hcur (bareissMaxEntry_le_of_inv hK rem _ _ _
          (bareissInv_step hInv hp_spec.1 hp_spec.2))

/-- All intermediate table entries and pivot determinants visited by `bareissIsPSD A` are bounded
by `bareissEntryBound d K = d! * (K + 1) ^ d`. -/
theorem bareissMaxEntry_le {d K : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} (hAsym : Aᵀ = A)
    (hK : ∀ i j : Fin d, |A i j| ≤ K) :
    bareissMaxEntry A (fun _ => false) 1 d ≤ bareissEntryBound d K :=
  bareissMaxEntry_le_of_inv hK d A (fun _ => false) 1 ⟨.init hAsym, by simp⟩

/-- Polynomial bit-length bound for `bareissEntryBound d K = d! * (K + 1) ^ d`. -/
theorem bareissEntryBound_size_le (d K : ℕ) :
    (bareissEntryBound d K).size ≤ d * (d.size + (K + 1).size) + 2 := by
  dsimp only [bareissEntryBound]
  have h1 := Nat.size_mul_le d.factorial ((K + 1) ^ d); have h2 := Nat.size_factorial_le d
  have h3 := Nat.size_pow_le (K + 1) d; have hmul : d * d.size + d * (K + 1).size =
    d * (d.size + (K + 1).size) := by ring
  omega

end BareissEntryBounds
end Cslib.Matrix
