/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.SiteNearStar
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierDiminishing
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierPairValue
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierTransport

/-!
# The near-star bound for actual exterior supplier values

For a pair of sites the diagonal rate is their distance and the spectral point is
normalized on each unit tensor. The two-line price formula for actual exterior
sectors therefore supplies the last value input to the near-star theorem.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Theorem 8.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Cslib.CAT0 Cslib.SubspaceExpr Cslib.SubspaceExpr.AdditiveSupplierValue

namespace Cslib.PartyTensor.SpectralSpace

variable {K X : Type} [Field K] [MetricSpace X] [DecidableEq X] (S : SpectralSpace K X)

private def pairParties : Fin 2 ≃ Unit ⊕ Unit where
  toFun := ![Sum.inl (), Sum.inr ()]
  invFun := Sum.elim (fun _ => 0) (fun _ => 1)
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by rcases i with ⟨⟩ | ⟨⟩ <;> rfl

/-- The exterior supplier value of two full lines at distinct sites is the softplus price
at the distance between the sites. -/
theorem supplierValue_pair (y z : X) (hyz : y ≠ z) (t : ℝ) :
    S.supplierValue (pairLines K) (pairLabels (y, t) (z, 0)) =
      dist y z * Real.softplus (t / dist y z) := by
  let A := fun _ : Fin 2 => (⊤ : Submodule K K)
  let u := (LinearEquiv.funUnique Unit K K).symm
  let lab := pairLabels (y, t) (z, 0)
  have hm (i : Fin 2) : (A i).map u.toLinearMap = pairLines K (pairParties i) := by
    fin_cases i <;> simp [A, u, pairParties, pairLines, Submodule.map_top]
  have hv := S.supplierValue_equiv pairParties u A (pairLines K) lab hm
  change S.supplierValue (pairLines K) lab = _
  rw [← hv, S.supplierValue_eq_enumeration (Equiv.refl _)]
  let l := lab ∘ pairParties
  have hx : Prod.fst ∘ l = ![y, z] := by funext i; fin_cases i <;> rfl
  have hθ : Prod.snd ∘ l = ![t, 0] := by funext i; fin_cases i <;> rfl
  change supplierExteriorValue A (S.point (Prod.fst ∘ l)) (S.delta (univ.image (Prod.fst ∘ l)))
    (Prod.snd ∘ l) = _
  simp [hx, hθ, show (univ : Finset (Fin 2)) = {0, 1} by decide, S.delta_pair, A,
    S.supplierExteriorValue_pair, hyz, Real.transportCost]

variable [Infinite K] (C : SiteCone X) (hd : S.HasHomogeneousPrice C) (hc : S.HasConvexPrice C)

/-- Evaluating the Section 9 structure computes the placed exterior supplier value. -/
theorem exteriorSupplierValue_val {E I : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [Fintype I] [DecidableEq I] (A : I → Submodule K E) (l : I → X × ℝ) :
    (S.exteriorSupplierValue C hd hc).val A l = S.supplierValue A l :=
  S.toAdditiveSupplierValue_val C hd hc _ A l

/-- The actual supplier value satisfies the pair-price law used in Section 10. -/
theorem exteriorSupplierValue_hasPairPrices : (S.exteriorSupplierValue C hd hc).HasPairPrices := by
  intro y z hyz t
  rw [S.exteriorSupplierValue_val]
  exact S.supplierValue_pair y z hyz t

include hd hc in
/-- **Theorem 8.1**, for actual exterior sector prices on a cone with homogeneous,
geodesically convex tensor prices. Some Vandermonde choice achieves the unit-star budget
up to the stated loss with absolute constant 200. -/
theorem exists_vandermonde_near_star [CompleteCAT0Space X] {ι : Type} [Fintype ι] [Nonempty ι]
    {N b q : ℕ} (slots : Fin N ≃ ι × Fin q) (hNb : N = 2 * b) (hb : 0 < b) (hq : 0 < q)
    (y : ι → X) (hbar : IsBarycenter (fun _ => 1) y C.tip)
    (hy : ∀ i, dist (y i) C.tip = 1) (θ : Fin N → ℝ) {M : ℝ} (hM : 100 * Real.log N ≤ M)
    (hθ : ∀ i, θ i = -M + (2 * ((slots i).2 : ℝ) + 1) * M / q) :
    ∃ t : Fin N → K, Function.Injective t ∧
      let loss := ∑ i, Real.softplus (θ i) -
        S.supplierValue (colSub (vandMat b t)) (fun i => (y (slots i).1, θ i))
      0 ≤ loss ∧ loss ≤ 200 * M * (1 + N / (q : ℝ) ^ 2) * Real.log N := by
  have h := (S.exteriorSupplierValue C hd hc).exists_vandermonde_near_star slots hNb hb hq y hbar
    hy θ hM hθ (S.exteriorSupplierValue_hasPairPrices C hd hc)
  obtain ⟨t, ht, hlo, hhi⟩ := h
  refine ⟨t, ht, ?_⟩
  change 0 ≤ _ ∧ _ ≤ _
  simpa only [exteriorSupplierValue_val] using And.intro hlo hhi

end Cslib.PartyTensor.SpectralSpace
