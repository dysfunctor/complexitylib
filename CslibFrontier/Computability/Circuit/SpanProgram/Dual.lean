/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Dual Monotone Span Programs

Given a monotone span program `P : MonotoneSpanProgram F Party` over a field `F` and finite party
type `Party` satisfying `P.Accepts Finset.univ`, this module constructs the dual monotone span
program `P.dual hU` by pairing a full-party target-recombination vector `w₀` with a basis of the
row-combination kernel `ker (rowCombMap P)`.

## Main definitions

* `Cslib.Circuits.MonotoneSpanProgram.rowCombMap`: linear map combining per-party row weights.
* `Cslib.Circuits.MonotoneSpanProgram.dual`: dual monotone span program for `P` when `Finset.univ`
  is accepted.

## Main results

* `Cslib.Circuits.MonotoneSpanProgram.dual_rowDim`: `P.dual hU` has the same per-party row
  dimensions as `P`.
* `Cslib.Circuits.MonotoneSpanProgram.dual_size`: `(P.dual hU).size = P.size`.
* `Cslib.Circuits.MonotoneSpanProgram.sum_dotProduct_mulVec_dual`: exact bilinear pairing
  `∑ i, (P.matrix i *ᵥ x) ⬝ᵥ ((P.dual hU).matrix i *ᵥ y) = x 0 * y 0`.
* `Cslib.Circuits.MonotoneSpanProgram.dual_accepts_iff`: coalition acceptance equivalence
  `(P.dual hU).Accepts s ↔ ¬ P.Accepts sᶜ`.

## Scope

* Pure `MonotoneSpanProgram` duality over any field `[Field F]` and finite party type
  `[Fintype Party]`; the cryptographic `AccessStructure.dual` bridge `dual_accessStructure`
  lives in `CslibFrontier.Crypto.Protocols.MPC.CDM.Multiplicative`.
* `MonotoneSpanProgram.dual` is `noncomputable` (selecting a full-party target combination
  and kernel basis via `Classical.choose` / `Module.finBasis`).
-/

public section

open scoped Matrix

namespace Cslib.Circuits.MonotoneSpanProgram

section Dual

variable {F Party : Type*} [Field F] [Fintype Party]

/-- Linear map taking a full-party row-weight family to the combined row vector
`∑ i, w i ᵥ* P.matrix i`. -/
@[expose] def rowCombMap (P : MonotoneSpanProgram F Party) :
    ((i : Party) → Fin (P.rowDim i) → F) →ₗ[F] (Fin (P.tailDim + 1) → F) where
  toFun w := ∑ i : Party, Matrix.vecMul (w i) (P.matrix i)
  map_add' w₁ w₂ := by
    simp only [Pi.add_apply, Matrix.add_vecMul, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [Pi.smul_apply, Matrix.smul_vecMul, Finset.smul_sum, RingHom.id_apply]

private theorem rowCombMap_apply (P : MonotoneSpanProgram F Party)
    (w : (i : Party) → Fin (P.rowDim i) → F) :
    rowCombMap P w = ∑ i : Party, Matrix.vecMul (w i) (P.matrix i) :=
  rfl

private theorem rowCombMap_dotProduct (P : MonotoneSpanProgram F Party)
    (w : (i : Party) → Fin (P.rowDim i) → F) (x : Fin (P.tailDim + 1) → F) :
    (∑ i : Party, (w i) ⬝ᵥ (P.matrix i *ᵥ x)) = rowCombMap P w ⬝ᵥ x := by
  rw [rowCombMap_apply, sum_dotProduct]
  exact Finset.sum_congr rfl fun i _ => Matrix.dotProduct_mulVec (w i) (P.matrix i) x

-- Kept definitionally identical to the `Classical.choose` witness in `dual.matrix` below so
-- downstream `rfl` steps hold without exposing `univWeights`.
private noncomputable def univWeights (P : MonotoneSpanProgram F Party)
    (hU : P.Accepts Finset.univ) : (i : Party) → Fin (P.rowDim i) → F :=
  fun i => Classical.choose ((P.accepts_iff_exists_vecMul Finset.univ).mp hU) ⟨i, Finset.mem_univ i⟩

private theorem rowCombMap_univWeights (P : MonotoneSpanProgram F Party)
    (hU : P.Accepts Finset.univ) : rowCombMap P (univWeights P hU) = P.target := by
  have hw := Classical.choose_spec ((P.accepts_iff_exists_vecMul Finset.univ).mp hU)
  rw [rowCombMap_apply, ← hw]
  symm
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ => rfl

/-- Dual monotone span program for `P` given `P.Accepts Finset.univ`: its columns consist of a
full-party target-combination vector `w₀` followed by a basis of `ker (rowCombMap P)`, with the
same per-party row dimensions `P.rowDim`. -/
@[expose] noncomputable def dual (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ) :
    MonotoneSpanProgram F Party where
  tailDim := Module.finrank F (LinearMap.ker (rowCombMap P))
  rowDim := P.rowDim
  matrix i r :=
    Fin.cons
      -- Intentionally identical to `univWeights P hU i r` so `dual_mulVec_eq` holds by `rfl`.
      (Classical.choose ((P.accepts_iff_exists_vecMul Finset.univ).mp hU)
        ⟨i, Finset.mem_univ i⟩ r)
      fun j => ((Module.finBasis F (LinearMap.ker (rowCombMap P)) j :
        (i : Party) → Fin (P.rowDim i) → F) i r)

/-- `P.dual hU` has the same per-party row dimensions as `P`. -/
@[simp]
theorem dual_rowDim (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ)
    (i : Party) : (P.dual hU).rowDim i = P.rowDim i :=
  rfl

/-- `P.dual hU` has the same total size as `P`. -/
@[simp]
theorem dual_size (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ) :
    (P.dual hU).size = P.size :=
  rfl

private theorem dual_mulVec_eq (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ)
    (y : Fin ((P.dual hU).tailDim + 1) → F) :
    (fun i : Party => ((P.dual hU).matrix i *ᵥ y : Fin (P.rowDim i) → F)) =
      y 0 • univWeights P hU +
        ∑ j, y j.succ • (Module.finBasis F (LinearMap.ker (rowCombMap P)) j :
          (i : Party) → Fin (P.rowDim i) → F) := by
  funext i r
  have hsum :
      ((P.dual hU).matrix i *ᵥ y : Fin (P.rowDim i) → F) r =
        ∑ c : Fin (Module.finrank F (LinearMap.ker (rowCombMap P)) + 1),
          (P.dual hU).matrix i r c * y c := by
    simp only [Matrix.mulVec, dotProduct]
    rfl
  rw [hsum, Fin.sum_univ_succ]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  · rw [mul_comm]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    rfl

private theorem rowCombMap_dual_mulVec (P : MonotoneSpanProgram F Party)
    (hU : P.Accepts Finset.univ) (y : Fin ((P.dual hU).tailDim + 1) → F) :
    rowCombMap P (fun i => ((P.dual hU).matrix i *ᵥ y : Fin (P.rowDim i) → F)) =
      y 0 • P.target := by
  rw [dual_mulVec_eq P hU y, map_add, map_smul, rowCombMap_univWeights P hU, map_sum,
    Finset.sum_eq_zero (fun j _ => by
      rw [map_smul,
        LinearMap.mem_ker.mp (Module.finBasis F (LinearMap.ker (rowCombMap P)) j).property,
        smul_zero]),
    add_zero]

/-- **Bilinear duality pairing:** the sum of per-party dot products of a `P`-sharing of `x 0` and
a `(P.dual hU)`-sharing of `y 0` equals `x 0 * y 0`. -/
theorem sum_dotProduct_mulVec_dual (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ)
    (x : Fin (P.tailDim + 1) → F) (y : Fin ((P.dual hU).tailDim + 1) → F) :
    ∑ i : Party, (P.matrix i *ᵥ x) ⬝ᵥ ((P.dual hU).matrix i *ᵥ y) = x 0 * y 0 := by
  have hcomm :
      ∑ i : Party, (P.matrix i *ᵥ x) ⬝ᵥ ((P.dual hU).matrix i *ᵥ y) =
        ∑ i : Party, (((P.dual hU).matrix i *ᵥ y : Fin (P.rowDim i) → F)) ⬝ᵥ
          (P.matrix i *ᵥ x) :=
    Finset.sum_congr rfl fun i _ => dotProduct_comm _ _
  rw [hcomm, rowCombMap_dotProduct, rowCombMap_dual_mulVec, smul_dotProduct, target,
    single_one_dotProduct, smul_eq_mul, mul_comm]

private def rowFunctional (P : MonotoneSpanProgram F Party)
    (wExt : (i : Party) → Fin (P.rowDim i) → F) :
    ((i : Party) → Fin (P.rowDim i) → F) →ₗ[F] F where
  toFun u := ∑ i : Party, wExt i ⬝ᵥ u i
  map_add' u v := by
    simp only [Pi.add_apply, dotProduct_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, dotProduct_smul, Finset.smul_sum, RingHom.id_apply]

private theorem mem_ker_rowFunctional (P : MonotoneSpanProgram F Party)
    {wExt : (i : Party) → Fin (P.rowDim i) → F}
    (hker : ∀ j : Fin (Module.finrank F (LinearMap.ker (rowCombMap P))),
      ∑ i : Party, wExt i ⬝ᵥ
        ((Module.finBasis F (LinearMap.ker (rowCombMap P)) j :
          (i : Party) → Fin (P.rowDim i) → F) i) = 0) :
    LinearMap.ker (rowCombMap P) ≤ LinearMap.ker (rowFunctional P wExt) := by
  intro u hu
  set B := Module.finBasis F (LinearMap.ker (rowCombMap P))
  have hsub : u = ∑ j, B.repr ⟨u, hu⟩ j • (B j : (i : Party) → Fin (P.rowDim i) → F) := by
    simpa only [Submodule.coe_sum, SetLike.val_smul] using
      congrArg Subtype.val (B.sum_repr ⟨u, hu⟩).symm
  rw [LinearMap.mem_ker, hsub, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul]
  change B.repr ⟨u, hu⟩ j •
      (∑ i : Party, wExt i ⬝ᵥ (B j : (i : Party) → Fin (P.rowDim i) → F) i) = 0
  rw [hker j, smul_zero]

private theorem exists_extend_functional_rowCombMap (P : MonotoneSpanProgram F Party)
    (φ : ((i : Party) → Fin (P.rowDim i) → F) →ₗ[F] F)
    (hker : LinearMap.ker (rowCombMap P) ≤ LinearMap.ker φ) :
    ∃ ψ : (Fin (P.tailDim + 1) → F) →ₗ[F] F, ∀ u, ψ (rowCombMap P u) = φ u := by
  let L : LinearMap.range (rowCombMap P) →ₗ[F] F :=
    ((LinearMap.ker (rowCombMap P)).liftQ φ hker).comp
      (rowCombMap P).quotKerEquivRange.symm.toLinearMap
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range (rowCombMap P))
  let ψ : (Fin (P.tailDim + 1) → F) →ₗ[F] F :=
    L.comp ((LinearMap.range (rowCombMap P)).projectionOnto Q hQ)
  refine ⟨ψ, fun u => ?_⟩
  have hu : (LinearMap.range (rowCombMap P)).projectionOnto Q hQ (rowCombMap P u) =
      ⟨rowCombMap P u, LinearMap.mem_range_self _ u⟩ :=
    Submodule.projectionOnto_apply_left hQ ⟨rowCombMap P u, LinearMap.mem_range_self _ u⟩
  dsimp only [ψ]
  rw [LinearMap.comp_apply, hu]
  dsimp only [L]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivRange_symm_apply_image]
  exact Submodule.liftQ_apply _ _ u

private theorem sum_vecMul_dual_zero (P : MonotoneSpanProgram F Party)
    (hU : P.Accepts Finset.univ) (u : (i : Party) → Fin ((P.dual hU).rowDim i) → F) :
    (∑ i : Party, u i ᵥ* (P.dual hU).matrix i) 0 =
      ∑ i : Party, (fun r : Fin (P.rowDim i) => u i ⟨r.val, r.isLt⟩) ⬝ᵥ univWeights P hU i := by
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
  rfl

private theorem sum_vecMul_dual_succ (P : MonotoneSpanProgram F Party)
    (hU : P.Accepts Finset.univ) (u : (i : Party) → Fin ((P.dual hU).rowDim i) → F)
    (j : Fin (P.dual hU).tailDim) :
    (∑ i : Party, u i ᵥ* (P.dual hU).matrix i) j.succ =
      ∑ i : Party, (fun r : Fin (P.rowDim i) => u i ⟨r.val, r.isLt⟩) ⬝ᵥ
        ((Module.finBasis F (LinearMap.ker (rowCombMap P)) j :
          (i : Party) → Fin (P.rowDim i) → F) i) := by
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
  rfl

private theorem dual_target_succ (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ)
    (j : Fin (P.dual hU).tailDim) :
    (P.dual hU).target j.succ = 0 := by
  simp [target]

private theorem not_accepts_compl_of_dual_accepts [DecidableEq Party]
    (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ) {s : Finset Party}
    (hs : (P.dual hU).Accepts s) : ¬ P.Accepts sᶜ := by
  obtain ⟨w, hw⟩ := ((P.dual hU).accepts_iff_exists_vecMul s).mp hs
  let wDual : (i : Party) → Fin ((P.dual hU).rowDim i) → F :=
    fun i => if hi : i ∈ s then w ⟨i, hi⟩ else 0
  let wExt : (i : Party) → Fin (P.rowDim i) → F := fun i r => wDual i ⟨r.val, r.isLt⟩
  have hvec : (∑ i : Party, wDual i ᵥ* (P.dual hU).matrix i) = (P.dual hU).target := by
    rw [← hw, ← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by
      simp only [wDual, hi, ↓reduceDIte]
      rw [Matrix.zero_vecMul]), ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [wDual, i.property, ↓reduceDIte]
  have hker : LinearMap.ker (rowCombMap P) ≤ LinearMap.ker (rowFunctional P wExt) :=
    mem_ker_rowFunctional P fun j => by
      let j' : Fin (P.dual hU).tailDim := ⟨j.val, j.isLt⟩
      have hj := congrFun hvec j'.succ
      rwa [sum_vecMul_dual_succ, dual_target_succ] at hj
  obtain ⟨ψ, hψ⟩ := exists_extend_functional_rowCombMap P (rowFunctional P wExt) hker
  let x : Fin (P.tailDim + 1) → F := fun c => ψ (Pi.single c 1)
  have hψ_dot : ∀ v : Fin (P.tailDim + 1) → F, ψ v = v ⬝ᵥ x := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [map_sum, map_smul, dotProduct, x]
  have hx0 : x 0 = 1 := by
    have h0 := congrFun hvec 0
    rw [sum_vecMul_dual_zero, target_zero] at h0
    change rowFunctional P wExt (univWeights P hU) = 1 at h0
    rwa [← hψ, rowCombMap_univWeights P hU, hψ_dot, target, single_one_dotProduct] at h0
  refine P.not_accepts_of_exists_nullVector x hx0 fun i hi => ?_
  ext r
  let e : (k : Party) → Fin (P.rowDim k) → F := Pi.single i (Pi.single r 1)
  have hmul : (P.matrix i *ᵥ x) r = rowFunctional P wExt e := by
    have hlhs : (P.matrix i *ᵥ x) r = ∑ k : Party, (e k) ⬝ᵥ (P.matrix k *ᵥ x) := by
      rw [Finset.sum_eq_single i]
      · simp only [e, Pi.single_eq_same, single_one_dotProduct]
      · intro k _ hk
        simp [e, Pi.single_eq_of_ne hk]
      · exact fun h => absurd (Finset.mem_univ i) h
    rw [hlhs, rowCombMap_dotProduct P e x, ← hψ_dot, hψ]
  rw [hmul]
  change (∑ k : Party, wExt k ⬝ᵥ e k) = 0
  rw [Finset.sum_eq_single i]
  · have hw0 : wExt i = 0 := by
      ext r'
      simp only [wExt, wDual, Finset.mem_compl.mp hi, ↓reduceDIte, Pi.zero_apply]
    rw [hw0, zero_dotProduct]
  · intro k _ hk
    simp [e, Pi.single_eq_of_ne hk]
  · exact fun h => absurd (Finset.mem_univ i) h

private theorem dual_accepts_of_not_accepts_compl [DecidableEq Party]
    (P : MonotoneSpanProgram F Party) (hU : P.Accepts Finset.univ) {s : Finset Party}
    (hs : ¬ P.Accepts sᶜ) : (P.dual hU).Accepts s := by
  obtain ⟨x, hx0, hx_null⟩ := P.exists_nullVector_of_not_accepts hs
  let uDual : (i : Party) → Fin ((P.dual hU).rowDim i) → F :=
    fun i r => (P.matrix i *ᵥ x) ⟨r.val, r.isLt⟩
  refine ((P.dual hU).accepts_iff_exists_vecMul s).mpr ⟨fun i => uDual i.val, ?_⟩
  rw [Finset.sum_coe_sort s (fun i => uDual i ᵥ* (P.dual hU).matrix i),
    Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by
      have hu0 : uDual i = 0 := by
        ext r
        simp [uDual, hx_null i (Finset.mem_compl.mpr hi)]
      rw [hu0, Matrix.zero_vecMul])]
  have hrow : ∀ w : (i : Party) → Fin (P.rowDim i) → F,
      (∑ i : Party, (P.matrix i *ᵥ x) ⬝ᵥ w i) = rowCombMap P w ⬝ᵥ x := fun w => by
    rw [Finset.sum_congr rfl fun i _ => dotProduct_comm _ _, rowCombMap_dotProduct]
  ext c
  induction c using Fin.cases with
  | zero =>
    rw [sum_vecMul_dual_zero, target_zero, hrow, rowCombMap_univWeights, target,
      single_one_dotProduct, hx0]
  | succ j =>
    rw [sum_vecMul_dual_succ, dual_target_succ, hrow,
      LinearMap.mem_ker.mp (Module.finBasis F (LinearMap.ker (rowCombMap P)) j).property,
      zero_dotProduct]

/-- **Dual coalition characterization:** `P.dual hU` accepts coalition `s` iff `P` rejects `sᶜ`. -/
theorem dual_accepts_iff [DecidableEq Party] (P : MonotoneSpanProgram F Party)
    (hU : P.Accepts Finset.univ) (s : Finset Party) :
    (P.dual hU).Accepts s ↔ ¬ P.Accepts sᶜ :=
  ⟨not_accepts_compl_of_dual_accepts P hU, dual_accepts_of_not_accepts_compl P hU⟩

end Dual

end Cslib.Circuits.MonotoneSpanProgram
