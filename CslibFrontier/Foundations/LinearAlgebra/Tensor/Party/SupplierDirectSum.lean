/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierTransport

/-!
# Finite direct sums of placed exterior suppliers

The value of suppliers in separate factors of a finite product is the sum of their
values. Splitting off one coordinate reduces the statement to binary additivity.
The empty product has zero-dimensional target.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Module

namespace Cslib.PartyTensor.SpectralSpace

variable {K E H X : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup H] [Module K H] [FiniteDimensional K H]
  [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace K X)

/-- A simultaneous equivalence of the parties and of the target preserves the exterior value. -/
theorem supplierValue_equiv {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (u : E ≃ₗ[K] H) (A : I → Submodule K E) (B : J → Submodule K H)
    (lab : J → X × ℝ) (h : ∀ i, (A i).map u.toLinearMap = B (e i)) :
    S.supplierValue A (lab ∘ e) = S.supplierValue B lab := by
  rw [← S.supplierValue_map u A, funext h]
  change S.supplierValue (B ∘ e) (lab ∘ e) = _
  rw [S.supplierValue_comp (B ∘ e) lab e]
  exact finiteSupplierExteriorValue_reindex e B (S.point (Prod.fst ∘ lab)) _ (Prod.snd ∘ lab)

private theorem single_span {ι : Type} [Finite ι] [DecidableEq ι] {M : ι → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] {σ : ι → Type}
    (A : ∀ i, σ i → Submodule K (M i)) (h : ∀ i, ⨆ s, A i s = ⊤) :
    (⨆ x : Sigma σ, (A x.1 x.2).map (LinearMap.single K M x.1)) = ⊤ := by
  rw [iSup_sigma]
  calc _ = ⨆ i, (LinearMap.single K M i).range := by
          apply iSup_congr
          intro i
          change (⨆ j, (A i j).map (LinearMap.single K M i)) = _
          rw [← Submodule.map_iSup, h, Submodule.map_top]
       _ = ⊤ := LinearMap.iSup_range_single K M

private def splitParties {ι : Type} (σ : Option ι → Type) :
    (σ none ⊕ (Σ i, σ (some i))) ≃ Sigma σ where
  toFun := Sum.elim (fun s => ⟨none, s⟩) (fun x => ⟨some x.1, x.2⟩)
  invFun := fun ⟨i, s⟩ => match i, s with
    | none, s => Sum.inl s
    | some i, s => Sum.inr ⟨i, s⟩
  left_inv := by rintro (s | ⟨i, s⟩) <;> rfl
  right_inv := by rintro ⟨_ | i, s⟩ <;> rfl

open scoped Classical in
private def piAdditive (ι : Type) [Fintype ι] : Prop :=
  ∀ [DecidableEq ι] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)]
    (σ : ι → Type) [∀ i, Fintype (σ i)] (A : ∀ i, σ i → Submodule K (M i))
    (lab : ∀ i, σ i → X × ℝ), (∀ i, ⨆ s, A i s = ⊤) →
    S.supplierValue (fun x : Sigma σ => (A x.1 x.2).map (LinearMap.single K M x.1))
      (fun x => lab x.1 x.2) = ∑ i, S.supplierValue (A i) (lab i)

private theorem pi_additive (ι : Type) [Fintype ι] : piAdditive S ι := by
  classical
  refine Fintype.induction_empty_option (P := piAdditive S) ?_ ?_ ?_ ι
  · intro α β _ e ih _ M _ _ _ σ _ A lab h
    let : Fintype α := Fintype.ofEquiv β e.symm
    let u := LinearEquiv.piCongrLeft K M e
    let g := @Equiv.sigmaCongrLeft α β σ e
    have hm (x : Σ i, σ (e i)) :
        ((A (e x.1) x.2).map (LinearMap.single K (fun i => M (e i)) x.1)).map u.toLinearMap =
          (A (g x).1 (g x).2).map (LinearMap.single K M (g x).1) := by
      rw [← Submodule.map_comp]
      congr 1
      ext v j
      obtain ⟨j, rfl⟩ := e.surjective j
      change (Equiv.piCongrLeft M e (Pi.single x.1 v)) (e j) = Pi.single (e x.1) v (e j)
      rw [Equiv.piCongrLeft_apply_apply]
      by_cases hj : j = x.1
      · subst j
        simp
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (fun he => hj (e.injective he))]
    rw [← S.supplierValue_equiv g u
      (fun x => (A (e x.1) x.2).map (LinearMap.single K (fun i => M (e i)) x.1))
      (fun x => (A x.1 x.2).map (LinearMap.single K M x.1)) _ hm,
      ← e.sum_comp (fun i => S.supplierValue (A i) (lab i))]
    exact ih (fun i => M (e i)) (fun i => σ (e i)) (fun i => A (e i)) (fun i => lab (e i))
      (fun i => h (e i))
  · intro _ M _ _ _ σ _ A lab h
    simp only [Finset.sum_empty, Finset.univ_eq_empty]
    apply finiteSupplierExteriorValue_finrank_zero
    · intro _
      simp [S.delta_empty]
    · exact finrank_zero_of_subsingleton
  · intro α _ ih _ M _ _ _ σ _ A lab h
    let N := fun i : α => M (some i)
    let τ := fun i : α => σ (some i)
    let B (x : Sigma τ) := (A (some x.1) x.2).map (LinearMap.single K N x.1)
    let l (x : Sigma τ) := lab (some x.1) x.2
    let u := (LinearEquiv.piOptionEquivProd (M := M) K).symm
    let g := splitParties σ
    let D := Sum.elim (fun s => (A none s).map (LinearMap.inl K (M none) (∀ i, N i)))
      (fun x => (B x).map (LinearMap.inr K (M none) (∀ i, N i)))
    have hm (x) : (D x).map u.toLinearMap =
        (A (g x).1 (g x).2).map (LinearMap.single K M (g x).1) := by
      rcases x with s | ⟨i, s⟩
      · change ((A none s).map _).map _ = (A none s).map (LinearMap.single K M none)
        rw [← Submodule.map_comp]
        congr 1
        ext v j
        cases j <;> simp [u, LinearEquiv.piOptionEquivProd, Equiv.piOptionEquivProd]
      · change (((A (some i) s).map _).map _).map _ =
          (A (some i) s).map (LinearMap.single K M (some i))
        rw [← Submodule.map_comp, ← Submodule.map_comp]
        congr 1
        ext v j
        cases j with
        | none => simp [u, LinearEquiv.piOptionEquivProd, Equiv.piOptionEquivProd]
        | some j =>
          change Pi.single (M := N) i v j = Pi.single (M := M) (some i) v (some j)
          by_cases hj : j = i
          · subst j
            simp
          · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (fun he => hj (Option.some.inj he))]
    rw [← S.supplierValue_equiv g u D _ _ hm, Fintype.sum_option]
    have hl : (fun x : Sigma σ => lab x.1 x.2) ∘ g = Sum.elim (lab none) l := by
      funext x
      cases x <;> rfl
    rw [hl]
    rw [S.supplierValue_productSummands (A none) B _ _ (h none)
      (single_span _ (fun i => h (some i)))]
    exact congrArg (S.supplierValue (A none) (lab none) + ·)
      (ih N τ (fun i => A (some i)) (fun i => lab (some i)) (fun i => h (some i)))

open scoped Classical in
/-- Finite direct sums of spanning families add exterior values, including the empty sum. -/
theorem supplierValue_pi {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, FiniteDimensional K (M i)]
    {σ : ι → Type} [∀ i, Fintype (σ i)] (A : ∀ i, σ i → Submodule K (M i))
    (lab : ∀ i, σ i → X × ℝ) (h : ∀ i, ⨆ s, A i s = ⊤) :
    S.supplierValue (fun x : Sigma σ => (A x.1 x.2).map (LinearMap.single K M x.1))
      (fun x => lab x.1 x.2) = ∑ i, S.supplierValue (A i) (lab i) :=
  pi_additive S ι M σ A lab h

end Cslib.PartyTensor.SpectralSpace
