/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierPlacement
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierIsomorphism

/-!
# Transport of exterior supplier values

Moving a supplier changes each sector price by at most the distance moved times the
logarithm of its local dimension. The binomial dimension of the exterior power and the
total exterior degree give a bound uniform in the number of copies, so the placed exterior
value is continuous in the sites and biases. The file also records how the placed value
behaves under enumerations of the parties, linear isomorphisms of the target, and changes
of the biases.

## Main results

* `Cslib.PartyTensor.SpectralSpace.supplierValue_eq_enumeration`: the placed value computed
  through any enumeration of the parties.
* `Cslib.PartyTensor.SpectralSpace.supplierValue_map`,
  `Cslib.PartyTensor.SpectralSpace.supplierValue_equiv`: invariance under a linear isomorphism
  of the target, together with a relabelling of the parties.
* `Cslib.PartyTensor.SpectralSpace.supplierValue_mono_bias`,
  `Cslib.PartyTensor.SpectralSpace.supplierValue_shift`: monotonicity in the biases, and the
  effect of a common shift of all biases.
* `Cslib.PartyTensor.SpectralSpace.continuous_supplierValue`: the placed value is continuous
  in the sites and biases.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Module

namespace Cslib.PartyTensor.SpectralSpace

variable {K E X : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace K X) {n : ℕ}

/-- Every enumeration evaluates a placed family at the actual sites of the enumerated parties. -/
theorem supplierValue_eq_enumeration {I : Type} [Fintype I] [DecidableEq I] (e : Fin n ≃ I)
    (A : I → Submodule K E) (l : I → X × ℝ) :
    S.supplierValue A l = supplierExteriorValue (A ∘ e) (S.point (Prod.fst ∘ l ∘ e))
      (S.delta (univ.image (Prod.fst ∘ l ∘ e))) (Prod.snd ∘ l ∘ e) := by
  unfold supplierValue
  rw [finiteSupplierExteriorValue_eq_enumeration e]
  apply iSup_congr
  intro w
  obtain ⟨x, hx⟩ := w.nonzero
  simp only [SupplierSectorIndex.score, SpectralPoint.pull_apply]
  congr 2
  simpa only [Function.comp_def] using S.price_push (Prod.fst ∘ l) e w.tensor x hx

/-- A linear isomorphism of the target preserves the placed exterior value. -/
theorem supplierValue_map {I : Type} {H : Type*} [Fintype I] [DecidableEq I] [AddCommGroup H]
    [Module K H] [FiniteDimensional K H] (u : E ≃ₗ[K] H) (A : I → Submodule K E) (l : I → X × ℝ) :
    S.supplierValue (fun i => (A i).map u.toLinearMap) l = S.supplierValue A l := by
  let e := (Fintype.equivFin I).symm
  rw [S.supplierValue_eq_enumeration e, S.supplierValue_eq_enumeration e]
  exact supplierExteriorValue_map u (A ∘ e) _ _ _

/-- A simultaneous equivalence of the parties and of the target preserves the exterior value. -/
theorem supplierValue_equiv {I J : Type} {H : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    (e : I ≃ J) (u : E ≃ₗ[K] H) (A : I → Submodule K E) (B : J → Submodule K H)
    (lab : J → X × ℝ) (h : ∀ i, (A i).map u.toLinearMap = B (e i)) :
    S.supplierValue A (lab ∘ e) = S.supplierValue B lab := by
  rw [← S.supplierValue_map u A, funext h]
  change S.supplierValue (B ∘ e) (lab ∘ e) = _
  rw [S.supplierValue_comp (B ∘ e) lab e]
  exact finiteSupplierExteriorValue_reindex e B (S.point (Prod.fst ∘ lab)) _ (Prod.snd ∘ lab)

/-- Increasing biases at fixed sites cannot lower the value. -/
theorem supplierValue_mono_bias {I : Type} [Fintype I] [DecidableEq I]
    (A : I → Submodule K E) (l l' : I → X × ℝ)
    (h : ∀ i, (l i).1 = (l' i).1 ∧ (l i).2 ≤ (l' i).2) :
    S.supplierValue A l ≤ S.supplierValue A l' := by
  let e := (Fintype.equivFin I).symm
  rw [S.supplierValue_eq_enumeration e, S.supplierValue_eq_enumeration e]
  have hs : Prod.fst ∘ l' ∘ e = Prod.fst ∘ l ∘ e := funext fun i => (h (e i)).1.symm
  rw [hs]
  exact supplierExteriorValue_mono_bias (A ∘ e) _ (fun i => (h (e i)).2)

/-- Shifting all biases adds the shift times the dimension of the target. -/
theorem supplierValue_shift {I : Type} [Fintype I] [DecidableEq I] (A : I → Submodule K E)
    (l : I → X × ℝ) (hA : ⨆ i, A i = ⊤) (t : ℝ) :
    S.supplierValue A (fun i => ((l i).1, (l i).2 + t)) =
      S.supplierValue A l + t * finrank K E := by
  let e := (Fintype.equivFin I).symm
  rw [S.supplierValue_eq_enumeration e, S.supplierValue_eq_enumeration e]
  exact supplierExteriorValue_shift (A ∘ e) _ ((e.surjective.iSup_comp A).trans hA)
    (Prod.snd ∘ l ∘ e) t

private theorem sector_transport {A : Fin n → Submodule K E} (w : SupplierSectorIndex A)
    (l l' : Fin n → X × ℝ) :
    w.score (S.point (Prod.fst ∘ l)) (S.delta (univ.image (Prod.fst ∘ l))) (Prod.snd ∘ l) ≤
      w.score (S.point (Prod.fst ∘ l')) (S.delta (univ.image (Prod.fst ∘ l'))) (Prod.snd ∘ l') +
        (Real.log 2 * ∑ i, (finrank K (A i) : ℝ) + finrank K E) * dist l l' := by
  have hs i : dist (l i).1 (l' i).1 ≤ dist l l' :=
    (le_max_left _ _).trans (dist_le_pi_dist l l' i)
  have hb i : (l i).2 ≤ (l' i).2 + dist l l' := by
    have h : dist (l i).2 (l' i).2 ≤ dist l l' :=
      (le_max_right _ _).trans (dist_le_pi_dist l l' i)
    rw [Real.dist_eq, abs_le] at h
    linarith [h.2]
  obtain ⟨x, hx⟩ := w.nonzero
  have hcard i : Real.log (Fintype.card (w.tensor.Index i)) ≤
      (w.copies : ℝ) * finrank K (A i) * Real.log 2 := by
    simpa only [Nat.cast_mul] using w.log_card_index_le i
  have hp := sub_le_iff_le_add'.mp (abs_le.mp
    (S.toPricedSpace.transport (Prod.fst ∘ l) (Prod.fst ∘ l') w.tensor hx)).2
  simp only [PricedSpace.price, toPricedSpace] at hp
  have herr : (∑ i, dist (l i).1 (l' i).1 * Real.log (Fintype.card (w.tensor.Index i))) ≤
      (w.copies : ℝ) * (Real.log 2 * ∑ i, (finrank K (A i) : ℝ)) * dist l l' := by
    calc _ ≤ ∑ i, dist l l' * ((w.copies : ℝ) * finrank K (A i) * Real.log 2) := by
            refine sum_le_sum fun i _ => ?_
            refine (mul_le_mul_of_nonneg_left (hcard i) dist_nonneg).trans ?_
            exact mul_le_mul_of_nonneg_right (hs i) (by positivity)
         _ = _ := by
           simp only [mul_sum, sum_mul]
           apply sum_congr rfl
           intros
           ring
  have hd : (∑ i, (w.degree i : ℝ)) = (w.copies : ℝ) * finrank K E := by exact_mod_cast w.sum_degree
  have hcredit : (∑ i, (l i).2 * (w.degree i : ℝ)) ≤
      (∑ i, (l' i).2 * (w.degree i : ℝ)) + dist l l' * ((w.copies : ℝ) * finrank K E) := by
    rw [← hd, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hb i) (Nat.cast_nonneg _)
  have hk : (0 : ℝ) < w.copies := Nat.cast_pos.mpr w.copies_pos
  unfold SupplierSectorIndex.score
  rw [div_le_iff₀ hk, add_mul, div_mul_cancel₀ _ hk.ne']
  simp only [Function.comp_apply] at hp ⊢
  linarith

private theorem value_transport (A : Fin n → Submodule K E) (l l' : Fin n → X × ℝ) :
    S.supplierValue A l ≤ S.supplierValue A l' +
      (Real.log 2 * ∑ i, (finrank K (A i) : ℝ) + finrank K E) * dist l l' := by
  rw [S.supplierValue_eq_enumeration (Equiv.refl _) A l,
    S.supplierValue_eq_enumeration (Equiv.refl _) A l']
  change supplierExteriorValue A _ _ _ ≤ supplierExteriorValue A _ _ _ + _
  rcases isEmpty_or_nonempty (SupplierSectorIndex A) with _ | _
  · simp only [supplierExteriorValue, Real.iSup_of_isEmpty, zero_add]
    have hlog := Real.log_nonneg (one_le_two (α := ℝ))
    exact mul_nonneg (add_nonneg (mul_nonneg hlog (sum_nonneg fun _ _ => Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) dist_nonneg
  apply ciSup_le
  intro w
  refine (S.sector_transport w l l').trans (add_le_add ?_ le_rfl)
  exact w.score_le_value A _ _

/-- The exterior value varies continuously as all sites and biases move together. -/
theorem continuous_supplierValue {I : Type} [Fintype I] [DecidableEq I] (A : I → Submodule K E) :
    Continuous (S.supplierValue A) := by
  let e := (Fintype.equivFin I).symm
  have hLip : LipschitzWith _ (S.supplierValue (A ∘ e)) := LipschitzWith.of_dist_le'
      (K := Real.log 2 * ∑ i, (finrank K ((A ∘ e) i) : ℝ) + finrank K E) fun l l' => by
    have h₁ := S.value_transport (A ∘ e) l l'
    have h₂ := S.value_transport (A ∘ e) l' l
    rw [dist_comm l' l] at h₂
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith
  have he (l : I → X × ℝ) : S.supplierValue A l = S.supplierValue (A ∘ e) (l ∘ e) := by
    rw [S.supplierValue_eq_enumeration e, S.supplierValue_eq_enumeration (Equiv.refl _)]
    rfl
  rw [show S.supplierValue A = S.supplierValue (A ∘ e) ∘ (fun l => l ∘ e) from funext he]
  exact hLip.continuous.comp (continuous_pi fun i => continuous_apply (e i))

end Cslib.PartyTensor.SpectralSpace
