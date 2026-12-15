/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphCutCurve
public import CslibFrontier.Foundations.RingTheory.MvPolynomial.MarkedFiberSlice
import CslibFrontier.Foundations.RingTheory.AffinePointHeight
import CslibFrontier.Foundations.RingTheory.FiniteGeometricPoints

/-!
# Coefficients of the deformed graph cuts over a finite advice field

Section 17 of [OpenAI2026HamiltonianPermanent] allows the geometric center to lie
outside the field describing the equations. The coefficients of both the initial
hyperplanes and the compressed equations are chosen over the smaller field.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open MvPolynomial Ideal

variable {E k R : Type*} [Field E] [Field k] [CommRing R] [Algebra k R] {m n h b : ℕ}

/-- A linear slice with coefficients from the advice field. -/
@[expose] noncomputable def sliceForm (φ : E →+* k) (w : Fin h → E) (z : Fin h → R) : R :=
  ∑ j, algebraMap k R (φ (w j)) * z j

/-- Output differences and linear hyperplanes on the parameter chart, with all
scalar data taken from the specified coefficient field. -/
@[expose] noncomputable def adviceForms (φ : E →+* k) (z : Fin h → R)
    (o : DegreeIndex m n → R) (c : DegreeIndex m n → E) (w : Fin b → Fin h → E) :
    DegreeIndex m n ⊕ Fin b → R :=
  Sum.elim (fun i => o i - algebraMap k R (φ (c i))) (fun i => sliceForm φ (w i) z)

/-- On a marked graph chart the initial hyperplanes and all compression parameters
can be chosen over the advice field. The geometric center is chosen on the resulting
finite intersection. Every displacement gives a dominant curve through that center. -/
theorem exists_advice_cut_curve_of_fiber_ideal [IsDomain R] [Algebra.FiniteType k R] [IsAlgClosed k]
    [Fintype (DegreeIndex m n)] (hn : 1 ≤ n) (φ : E →+* k) (z : Fin h → R)
    (hz : AlgebraicIndependent k z) (hdim : Algebra.trdeg k R ≤ h)
    (o : DegreeIndex m n → R) (c : DegreeIndex m n → E)
    (hgen : Algebra.adjoin k (Set.range (Sum.elim o z)) = ⊤)
    (J : Ideal R) (hIJ : outputFiberIdeal o (φ ∘ c) ≤ J)
    (hJI : J ≤ (outputFiberIdeal o (φ ∘ c)).radical) (hp : J ≠ ⊤)
    (hrel : ∀ r ≤ h, ∀ w : Fin r → Fin h → E,
      let π := Ideal.Quotient.mk J
      let y := fun i => π (sliceForm φ (w i) z)
      ¬AlgebraicIndependent k y → ∃ (P : MvPolynomial (Fin r) k) (G : Finset E),
        P ≠ 0 ∧ aeval y P = 0 ∧ P.totalDegree + 1 < G.card)
    (hsize : ∀ b ≤ h, ∀ w : Fin b → Fin h → E, ∀ l < h, ∀ a : Fin l → E,
      let D := fun i => weightedCut (adviceForms φ z o c w) cutExponent (φ (a i))
      (((span (Set.range D)).minimalPrimes.ncard * ((n + 1) ^ m + b) : ℕ) : ℕ∞) <
        ENat.card E) :
    ∃ b ≤ h, ∃ (w : Fin b → Fin h → E) (a : Fin h → E) (ξ : R →ₐ[k] k),
      (∀ i, ξ (o i) = φ (c i)) ∧ (∀ j, ξ (sliceForm φ (w j) z) = 0) ∧
      let D := fun i => weightedCut (adviceForms φ z o c w) cutExponent (φ (a i))
      Module.Finite k (R ⧸ span (Set.range D)) ∧ ∀ v : Fin h → E,
        let g (i : Fin h) := Polynomial.C (D i) + Polynomial.X *
          Polynomial.C (z i - algebraMap k R (φ (v i)))
        HasDominantCurve k R _ g (RingHom.ker ξ.toRingHom) := by
  let := φ.toAlgebra
  let := ((algebraMap k R).comp φ).toAlgebra
  have : IsScalarTower E k R := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨b, hb, w, hpts⟩ := exists_marked_fiber_slice_of_ideal (E := E) z o (φ ∘ c)
    hgen J hIJ hJI hp (by
      intro r hr w y hy
      obtain ⟨P, G, hP, he, hlt⟩ := hrel r hr w hy
      exact ⟨P, G, hP, he, Nat.lt_of_succ_lt hlt⟩)
  obtain ⟨hfin, ξ, ho, hw⟩ := hpts k
  let f := adviceForms φ z o c w
  have hh : {g : R →ₐ[k] k | (∀ i, g (o i) = algebraMap k k ((φ ∘ c) i)) ∧
      ∀ i, g (sliceForm φ (w i) z) = 0} = {g : R →ₐ[k] k | ∀ i, g (f i) = 0} := by
    ext g
    simp only [Set.mem_ofPred_eq, Sum.forall, f, adviceForms, Sum.elim_inl, Sum.elim_inr,
      map_sub, AlgHom.commutes, sub_eq_zero, Algebra.algebraMap_self_apply, Function.comp_apply]
  have hzero : {g : R →ₐ[k] k | ∀ i, g (f i) = 0}.Finite := by
    rw [← hh]
    exact hfin
  have := Algebra.FiniteType.isNoetherianRing k R
  have := (Module.finite_iff_krullDimLE_zero k _).mp
    (Ideal.finite_quotient_of_finite_geometric_fiber f hzero)
  have := Algebra.krullDimLE_of_trdeg_le hdim
  obtain ⟨a, ha₀⟩ := exists_zero_dimensional_weightedCuts (k := E) f
    (cutExponent_injective hn) (cutExponent_le hn) (hsize b hb w)
  have ha := (Module.finite_iff_krullDimLE_zero k _).mpr ha₀
  refine ⟨b, hb, w, a, ξ, ho, hw, ha, fun v => ?_⟩
  let D (i : Fin h) := weightedCut f cutExponent (φ (a i))
  have hD : ∀ i, D i ∈ RingHom.ker ξ.toRingHom := by
    intro i
    apply (Ideal.span_le.mpr (Set.range_subset_iff.mpr ?_)) (weightedCut_mem_span f cutExponent _)
    intro j
    cases j with
    | inl j =>
      change ξ (o j - algebraMap k R (φ (c j))) = 0
      simp [ho]
    | inr j => exact hw j
  have : (RingHom.ker ξ.toRingHom).IsMaximal := RingHom.ker_isMaximal_of_surjective _
    (fun a => ⟨algebraMap k R a, ξ.commutes a⟩)
  let g (i : Fin h) := Polynomial.C (D i) + Polynomial.X *
    Polynomial.C (z i - algebraMap k R (φ (v i)))
  have h0 (i : Fin h) : Polynomial.constantCoeff (g i) = D i := by simp [g]
  have : Module.Finite k (R ⧸ span (Set.range (fun i => Polynomial.constantCoeff (g i)))) := by
    rw [funext h0]
    exact ha
  refine Polynomial.exists_dominant_component_of_finite_fiber k g (RingHom.ker ξ.toRingHom)
    (fun i => h0 i ▸ hD i) ?_
  simpa only [ENat.card_eq_coe_fintype_card] using
    Ideal.card_le_height_of_algebraicIndependent hz (RingHom.ker ξ.toRingHom)

/-- On a marked graph chart the initial hyperplanes and all compression parameters
can be chosen over the advice field. The geometric center is chosen on the resulting
finite intersection. Every displacement gives a dominant curve through that center. -/
theorem exists_advice_cut_curve [IsDomain R] [Algebra.FiniteType k R] [IsAlgClosed k]
    [Fintype (DegreeIndex m n)] (hn : 1 ≤ n) (φ : E →+* k) (z : Fin h → R)
    (hz : AlgebraicIndependent k z) (hdim : Algebra.trdeg k R ≤ h)
    (o : DegreeIndex m n → R) (c : DegreeIndex m n → E)
    (hgen : Algebra.adjoin k (Set.range (Sum.elim o z)) = ⊤)
    (hp : outputFiberIdeal o (φ ∘ c) ≠ ⊤)
    (hrel : ∀ r ≤ h, ∀ w : Fin r → Fin h → E,
      let π := Ideal.Quotient.mk (outputFiberIdeal o (φ ∘ c))
      let y := fun i => π (sliceForm φ (w i) z)
      ¬AlgebraicIndependent k y → ∃ (P : MvPolynomial (Fin r) k) (G : Finset E),
        P ≠ 0 ∧ aeval y P = 0 ∧ P.totalDegree + 1 < G.card)
    (hsize : ∀ b ≤ h, ∀ w : Fin b → Fin h → E, ∀ l < h, ∀ a : Fin l → E,
      let D := fun i => weightedCut (adviceForms φ z o c w) cutExponent (φ (a i))
      (((span (Set.range D)).minimalPrimes.ncard * ((n + 1) ^ m + b) : ℕ) : ℕ∞) <
        ENat.card E) :
    ∃ b ≤ h, ∃ (w : Fin b → Fin h → E) (a : Fin h → E) (ξ : R →ₐ[k] k),
      (∀ i, ξ (o i) = φ (c i)) ∧ (∀ j, ξ (sliceForm φ (w j) z) = 0) ∧
      let D := fun i => weightedCut (adviceForms φ z o c w) cutExponent (φ (a i))
      Module.Finite k (R ⧸ span (Set.range D)) ∧ ∀ v : Fin h → E,
        let g (i : Fin h) := Polynomial.C (D i) + Polynomial.X *
          Polynomial.C (z i - algebraMap k R (φ (v i)))
        HasDominantCurve k R _ g (RingHom.ker ξ.toRingHom) := by
  exact exists_advice_cut_curve_of_fiber_ideal hn φ z hz hdim o c hgen _ le_rfl
    Ideal.le_radical hp hrel hsize

end Cslib.Circuits.Arithmetic.ParseTable
