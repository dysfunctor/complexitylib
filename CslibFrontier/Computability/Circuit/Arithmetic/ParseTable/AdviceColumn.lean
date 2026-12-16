/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphColumn
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphDegree

/-!
# A signed binary column from cuts over a prescribed advice field

Sections 17–19 of [OpenAI2026HamiltonianPermanent] first choose chart hyperplanes
and compression bases over an advice field, then choose a nonsingular
displacement over that same field. The center may lie in an extension field.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open MvPolynomial Ideal Turing.MultiTapeTM.Universal.Signed

variable {Q β : Type*} [Fintype Q] {n s h b : ℕ}

/-- A marked parse-table graph chart with the slice and compression bounds admits
a signed binary column over the prescribed advice field. -/
theorem exists_binary_column_of_marked_graph_cut_budget
    {F L : Type} [Field F] [Finite F] [Field L] [IsAlgClosed L]
    [Fintype (DegreeIndex (n * 2) n)] {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    (ιF : F →+* L) (B : Module.Basis β (ZMod p) F) (eParam : Param (n * 2) s n ≃ Fin h)
    (basisIndex : β ≃ Fin b) (hn : 1 ≤ n) (j : Option (Param (n * 2) s n))
    (P₀ : (graphChartEval L (n * 2) s n j).range →ₐ[L] L)
    (hP₀ : ∀ i, P₀ (graphChartOutput L (n * 2) s n j i) =
      ((rename (wordVariable n) (polynomial n)).coeff i.val : L))
    (hcard : graphDisplacementFieldBudget (n * 2) s n < Nat.card F)
    (hgrid : ((2 * n) ^ h) ^ 2 + 1 < Nat.card F)
    (hsize : (2 * n) ^ h * ((n + 1) ^ (n * 2) + h) < Nat.card F) :
    ∃ (r : Param (n * 2) s n → GraphCutAdvice (Param (n * 2) s n) F)
      (v : Param (n * 2) s n → F),
      HasSignedBinaryColumn Q B eParam basisIndex
        (fun i => (r i).equation j i (v i)) (2 * n) := by
  classical
  let := Fintype.ofFinite F
  let R := (graphChartEval L (n * 2) s n j).range
  let c (i : DegreeIndex (n * 2) n) := ((rename (wordVariable n) (polynomial n)).coeff i.val : F)
  let z := graphChartCoord L (n * 2) s n j ∘ eParam.symm
  let o := graphChartOutput L (n * 2) s n j
  have hc (i : DegreeIndex (n * 2) n) : ιF (c i) =
      ((rename (wordVariable n) (polynomial n)).coeff i.val : L) := map_intCast ιF _
  have he : Fintype.card (Param (n * 2) s n) = h :=
    (Fintype.card_congr eParam).trans (Fintype.card_fin h)
  have hdim : Algebra.trdeg L R ≤ h := by
    exact (trdeg_graphChart_eq L (n * 2) s n j).le.trans_eq (by rw [he])
  have hz : AlgebraicIndependent L z :=
    (algebraicIndependent_graphChartCoord L (n * 2) s n j).comp _ eParam.symm.injective
  have hgen : Algebra.adjoin L (Set.range (Sum.elim o z)) = ⊤ := by
    simpa only [Set.Sum.elim_range, z, EquivLike.range_comp, o] using
      adjoin_graphChart_coordinates L (n * 2) s n j
  have hp : outputFiberIdeal o (ιF ∘ c) ≠ ⊤ :=
    outputFiberIdeal_ne_top o (ιF ∘ c) P₀ (fun i => (hP₀ i).trans (hc i).symm)
  obtain ⟨ℓ, _, w, a, P, ho, hw, hfin, _⟩ :=
    exists_advice_cut_curve_of_fiber_ideal ιF z hz hdim o c hgen _ Ideal.le_radical le_rfl
      (fun htop => hp (Ideal.radical_eq_top.mp htop)) (by
      intro r _ w π y hdep
      obtain ⟨P, hP, hv, hd⟩ := graphChart_projected_fiber_relation (n * 2) s n hn j ιF
        (ιF ∘ c) eParam.symm w hdep
      refine ⟨P, Finset.univ, hP, hv, ?_⟩
      rw [he] at hd
      simpa only [Finset.card_univ, ← Nat.card_eq_fintype_card] using
        lt_of_le_of_lt (Nat.add_le_add_right hd 1) hgrid) (by
      intro ℓ hℓ w l _ a
      have h := graphChart_weighted_components_le (n * 2) s n hn j ιF c eParam.symm w a
      rw [he] at h
      rw [ENat.card_eq_coe_natCard]
      exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul h (Nat.add_le_add_left hℓ _)) hsize)
  let r (i : Param (n * 2) s n) :=
    GraphCutAdvice.ofWeightedHyperplanes c (fun l => w l ∘ eParam) (a (eParam i))
  have hD (i : Param (n * 2) s n) : ((r i).map ιF).graphCut j =
      weightedCut (adviceForms ιF z o c w) cutExponent (ιF (a (eParam i))) := by
    dsimp only [r]
    rw [GraphCutAdvice.graphCut_ofWeightedHyperplanes]
    congr 1
    funext l
    cases l with
    | inl l => rfl
    | inr l =>
      change (∑ q, algebraMap L R (ιF (w l (eParam q))) * graphChartCoord L (n * 2) s n j q) =
        ∑ q, algebraMap L R (ιF (w l q)) * (graphChartCoord L (n * 2) s n j (eParam.symm q))
      apply Fintype.sum_equiv eParam
      intro q
      rw [Equiv.symm_apply_apply]
  have hvanish (i : Param (n * 2) s n) : P (((r i).map ιF).graphCut j) = 0 := by
    rw [hD, weightedCut, map_sum]
    apply Finset.sum_eq_zero
    rintro (l | l) _
    · simp [adviceForms, ho]
    · simp [adviceForms, hw]
  have hfin' : Module.Finite L (R ⧸ span (Set.range (fun i => ((r i).map ιF).graphCut j))) := by
    rw [funext hD]
    change Module.Finite L (R ⧸ span (Set.range ((fun i =>
      weightedCut (adviceForms ιF z o c w) cutExponent (ιF (a i))) ∘ eParam)))
    rwa [eParam.surjective.range_comp _]
  obtain ⟨v, hv⟩ := exists_binary_column_of_advice_rows (Q := Q)
    ιF B eParam basisIndex hn j P (fun i => (ho i).trans (hc i)) r hcard hvanish hfin'
  exact ⟨r, v, hv⟩

end Cslib.Circuits.Arithmetic.ParseTable
