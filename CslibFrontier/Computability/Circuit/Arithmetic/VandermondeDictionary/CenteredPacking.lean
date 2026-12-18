/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.ColumnSector
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.Packing
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.SpectralDiagonal
import CslibFrontier.Foundations.Geometry.CAT0.ProdLp
public import CslibFrontier.Probability.SupplierNearStar

/-!
# Packing at centered unit stars

Theorem 8.1 bounds the exterior deficit of a Vandermonde matrix with distinct nodes. In the
coordinates of Theorem 11.2 this gives the near-star hypothesis for the explicit Boolean
packing witness [OpenAI2026HamiltonianPermanent].
-/

public section

namespace Cslib.Circuits

open Finset Matrix Cslib.PartyTensor Cslib.SubspaceExpr Cslib.SubspaceExpr.AdditiveSupplierValue
open Cslib.CAT0 RowLetters

variable {K X : Type} [Field K] [Infinite K] [MetricSpace X] [CompleteCAT0Space X] [DecidableEq X]

/-- The Vandermonde exterior estimate at centered unit sites, in the matrix coordinates
and midpoint bias order used by the packing theorem. -/
theorem exists_vandermonde_matrix_near_star (S : SpectralSpace K X) (C : SiteCone X)
    (hhom : S.HasHomogeneousPrice C) (hconv : S.HasConvexPrice C) {d q : ℕ}
    (hd : 0 < d) (hq : 0 < q) (hev : Even (d * q))
    (u : Fin d → X) (hbar : IsBarycenter (fun _ => 1) u C.tip)
    (hunit : ∀ i, dist (u i) C.tip = 1) {M : ℝ} (hM : 100 * Real.log (d * (q : ℝ)) ≤ M) :
    ∃ ξ : Fin (d * q) → K, Function.Injective ξ ∧
      ((∑ l : Fin (d * q), Real.softplus (midpointGrid q M (finProdFinEquiv.symm l).2) -
        200 * M * (1 + (d : ℝ) / q) * Real.log (d * (q : ℝ)) : ℝ) : EReal) ≤
          exteriorValue S.toPricedSpace (rectVandermonde ξ 1 (d * q / 2)).transpose
            (u ∘ siteOf) (fun l => midpointGrid q M (finProdFinEquiv.symm l).2) := by
  have hdq := Nat.mul_pos hd hq
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero (d * q) := ⟨hdq.ne'⟩
  obtain ⟨m, hm⟩ := hev
  have hdim : d * q = 2 * (d * q / 2) := by omega
  let θ := fun l : Fin (d * q) => midpointGrid q M (finProdFinEquiv.symm l).2
  obtain ⟨ξ, hξ, _, hbound⟩ := S.exists_vandermonde_near_star C hhom hconv
    finProdFinEquiv.symm hdim (by omega) hq u hbar hunit θ (by simpa using hM) (fun _ => rfl)
  refine ⟨ξ, hξ, ?_⟩
  have hmat : (rectVandermonde ξ 1 (d * q / 2)).transpose = vandMat (d * q / 2) ξ := by
    ext r i
    simp [Matrix.transpose_apply, rectVandermonde_apply, vandMat, powVec]
  rw [hmat, exteriorValue_eq_supplierValue S _ (iSup_colSub_vandMat ξ hξ (by omega))]
  apply EReal.coe_le_coe
  change ∑ l, Real.softplus (θ l) - _ ≤ S.supplierValue _ _
  have heq : (↑(d * q) : ℝ) / (q : ℝ) ^ 2 = (d : ℝ) / q := by
    push_cast
    field_simp
  rw [heq, Nat.cast_mul] at hbound
  exact sub_le_comm.mp hbound

open Filter Cslib.DiagonalRate SpectralSpace

end Cslib.Circuits
