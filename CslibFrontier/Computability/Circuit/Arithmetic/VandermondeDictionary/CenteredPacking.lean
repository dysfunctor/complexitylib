/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.ColumnValue
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.PackingStar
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
    simp [Matrix.transpose_apply, rectVandermonde_apply, vandMat, vand]
  rw [hmat, matrixExteriorValue_eq_supplierValue S _ (iSup_colSub_vandMat ξ hξ (by omega))]
  apply EReal.coe_le_coe
  change ∑ l, Real.softplus (θ l) - _ ≤ S.supplierValue _ _
  have heq : (↑(d * q) : ℝ) / (q : ℝ) ^ 2 = (d : ℝ) / q := by
    push_cast
    field_simp
  rw [heq, Nat.cast_mul] at hbound
  exact sub_le_comm.mp hbound

open Filter Cslib.DiagonalRate SpectralSpace

/-- At a centered unit star the cone price laws and diagonal laws give the compact packing
witness. The matrix exterior bound comes from the placed column suppliers. -/
theorem eventually_packed_centered_star_witness :
    ∀ᶠ d : ℕ in atTop, Even d → ∀ w : ℕ, d * Nat.clog 2 d ≤ w → w ≤ d ^ 2 →
      let m := Nat.clog 2 d
      let b := m ^ 3
      let q := packingSlots w m
      let M : ℝ := 500 * m
      let θ := midpointGrid q M
      let V := fun _ : Fin d => retained (b := b) θ (4 * w)
      ∀ (K Y : Type) [Field K] [Infinite K] [MetricSpace Y] [CompleteCAT0Space Y]
        [DecidableEq (WithLp 2 (Y × SpareHilbert))]
        (S : SpectralSpace K (WithLp 2 (Y × SpareHilbert)))
        (C : SiteCone (WithLp 2 (Y × SpareHilbert))),
        S.HasHomogeneousPrice C → S.HasConvexPrice C → DiagonalRate.Axioms S.delta →
        ∀ (u : Fin d → Y) (o : Y), zeroLift o = C.tip →
        IsBarycenter (fun _ => 1) u o → (∀ i, dist (u i) o = 1) →
        let z := zeroLift ∘ u
        ∃ ξ : Fin (d * q) → K,
          let U := (packedExterior (rectVandermonde ξ 1 (d * q / 2)).transpose b).restrictIndex V
          U ≤ ({Index := fun _ => Fin (2 ^ (64 * w)), entry := fun v =>
            if commonPackedEntry v then 1 else 0} : PartyTensor K (Fin d)) ∧
            ((d * budget θ b 1 - 3 * d : ℝ) : EReal) ≤
              S.toPricedSpace.weightedPrice z U (fun _ v => weight θ v.val) ∧
            S.toPricedSpace.weightedPrice z U (fun _ v => weight θ v.val) ≤
              ((d * budget θ b 1 : ℝ) : EReal) := by
  filter_upwards [eventually_packed_star_witness 200, eventually_ge_atTop 2] with d h hd
  intro he w hl hu m b q M θ V K Y _ _ _ _ _ S C hhom hconv hδ u o htip hbar hunit z
  apply h he w hl hu K Y S hδ u o hunit
  intro hev hM
  have hm : 0 < m := Nat.clog_pos (by decide) hd
  have hw : 0 < w := (Nat.mul_pos (by omega) hm).trans_le hl
  have hq : 0 < q := by
    by_contra! hz
    have hz' : packingSlots w m = 0 := Nat.eq_zero_of_le_zero hz
    simpa [hz'] using hw.trans_le (packingSlots_bounds hm).1
  obtain ⟨ξ, _, hξ⟩ := exists_vandermonde_matrix_near_star S C hhom hconv (by omega : 0 < d) hq hev
    z (htip ▸ isBarycenter_zeroLift hbar) (fun i => by simpa [z, ← htip] using hunit i) hM
  exact ⟨ξ, hξ⟩

end Cslib.Circuits
