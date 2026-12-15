/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierThreshold
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierRank
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierSubmodFamily

/-!
# Recovery for spanning supplier lists

At high root bias the sum of the individual gains over the root bounds the excess of a
list. At low root bias a basis drawn from the suppliers spans the same space, and
diminishing increments bound the gain from the root by its gain on this basis.
The direct sum rule reduces the basis computation to one-dimensional prices
[OpenAI2026HamiltonianPermanent, Section 10.1].

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Set Filter Topology Module
namespace Cslib.SubspaceExpr.AdditiveSupplierValue

variable {K Z : Type} [Field K] [TopologicalSpace Z] {C : SiteCone Z}
  (V : AdditiveSupplierValue K C)
variable {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

private abbrev full (K E : Type) [Field K] [AddCommGroup E] [Module K E] :
    Unit → Submodule K E := fun _ => ⊤

private theorem rootVal_congr {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → Submodule K E) (a : ι → Z × ℝ) (B : κ → Submodule K E) (b : κ → Z × ℝ)
    (h : ∀ ℓ, labSum A a ℓ = labSum B b ℓ) :
    V.rootVal A a = V.rootVal B b := by
  funext s
  apply V.val_congr
  intro ℓ
  simp only [labSum_sumElim, h]

private theorem basis_prices {ι : Type} [Fintype ι] (B : Basis ι K E) (lab : ι → Z × ℝ) :
    V.val (fun i => K ∙ B i) lab = ∑ i, V.val (full K K) (fun _ => lab i) ∧
      ∀ s, V.rootVal (fun i => K ∙ B i) lab s =
        ∑ i, V.rootVal (full K K) (fun _ => lab i) s := by
  classical
  let A := fun p : Σ _ : ι, Unit => (⊤ : Submodule K K).map
    (LinearMap.single K (fun _ : ι => K) p.1)
  let l := fun p : Σ _ : ι, Unit => lab p.1
  let e := B.equivFun.symm
  have hmap (i : ι) :
      ((⊤ : Submodule K K).map (LinearMap.single K (fun _ : ι => K) i)).map e.toLinearMap =
        K ∙ B i := by
    have htop : K ∙ (1 : K) = ⊤ := Ideal.span_singleton_one
    rw [← htop, Submodule.map_span, image_singleton,
      Submodule.map_span, image_singleton]
    change K ∙ B.equivFun.symm (Pi.single i 1) = _
    rw [_root_.Basis.equivFun_symm_single]
  have hl (ℓ : Z × ℝ) : labSum (fun p => (A p).map e.toLinearMap) l ℓ =
      labSum (fun i => K ∙ B i) lab ℓ := by
    change labSum (fun p : Σ _ : ι, Unit => ((⊤ : Submodule K K).map
      (LinearMap.single K (fun _ : ι => K) p.1)).map e.toLinearMap) _ _ = _
    simp only [hmap, labSum, l, iSup_sigma, iSup_unique]
  have hv := V.val_pi (fun _ : ι => full K K) (fun i _ => lab i) (fun _ => iSup_const)
  have hr (s : ℝ) := V.rootVal_pi (fun _ : ι => full K K) (fun i _ => lab i) s
  constructor
  · rw [← V.val_congr _ _ _ _ hl, V.val_map]
    exact hv
  · intro s
    rw [← V.rootVal_congr _ _ _ _ hl, V.rootVal_map]
    exact hr s

private theorem root_full_high (j : Z × ℝ)
    (h : Tendsto (fun s => V.rootVal (full K K) (fun _ => j) s - s) atTop (𝓝 0)) :
    Tendsto (fun s => V.rootVal (full K E) (fun _ => j) s - s * finrank K E) atTop (𝓝 0) := by
  let B := finBasis K E
  have hspan : ⨆ i, K ∙ B i = ⊤ := Submodule.span_range_eq_iSup.symm.trans B.span_eq
  have hl (ℓ : Z × ℝ) : labSum (fun i => K ∙ B i) (fun _ => j) ℓ =
      labSum (full K E) (fun _ => j) ℓ := by
    by_cases he : j = ℓ
    · subst ℓ
      simpa only [labSum, iSup_pos rfl, iSup_const] using hspan
    · simp [labSum, he]
  have hr := (V.basis_prices B (fun _ => j)).2
  have he (s : ℝ) : V.rootVal (full K E) (fun _ => j) s =
      finrank K E * V.rootVal (full K K) (fun _ => j) s := by
    rw [← V.rootVal_congr _ _ _ _ hl, hr]
    simp
  have hlim := h.const_mul (finrank K E : ℝ)
  simpa only [he, mul_sub, mul_zero, mul_comm _ (finrank K E : ℝ)] using hlim

variable {σ : Type} [Fintype σ]

/-- The total gain of adjoining a finite family to a spanning base is bounded by the sum of
the individual gains over that base. -/
private theorem val_gain_le_sum {τ : Type} [Fintype τ]
    (A : σ → Submodule K E) (lab : σ → Z × ℝ) (hA : ⨆ i, A i = ⊤)
    (B : τ → Submodule K E) (b : τ → Z × ℝ) :
    V.val (Sum.elim A B) (Sum.elim lab b) - V.val A lab ≤
      ∑ j, (V.val (Sum.elim A (fun _ : Unit => B j)) (Sum.elim lab (fun _ => b j)) -
        V.val A lab) := by
  classical
  let sub := fun (S : Finset τ) i => if i ∈ S then B i else ⊥
  let gain := fun j =>
    V.val (Sum.elim A (fun _ : Unit => B j)) (Sum.elim lab (fun _ => b j)) - V.val A lab
  have aux (S : Finset τ) :
      V.val (Sum.elim A (sub S)) (Sum.elim lab b) - V.val A lab ≤ ∑ j ∈ S, gain j := by
    induction S using Finset.induction_on with
    | empty =>
      have he := V.val_congr (Sum.elim A (sub ∅)) (Sum.elim lab b) A lab (fun ℓ => by
        rw [labSum_sumElim]
        simp [sub, labSum])
      simp [he]
    | insert j S hj ih =>
      have he := V.val_congr (Sum.elim A (sub (insert j S))) (Sum.elim lab b)
        (Sum.elim (Sum.elim A (sub S)) (fun _ : Unit => B j))
        (Sum.elim (Sum.elim lab b) (fun _ => b j)) (fun ℓ => by
          simp only [labSum_sumElim]
          dsimp only [sub]
          rw [SupplierValue.labSum_update_insert, sup_assoc])
      have hi := V.val_submod A lab (Sum.elim A (sub S)) (Sum.elim lab b)
        (fun _ : Unit => B j) (fun _ => b j) hA
        (fun ℓ => by rw [labSum_sumElim]; exact le_sup_left)
      rw [he, Finset.sum_insert hj]
      dsimp only [gain] at *
      linarith
  simpa [sub, gain] using aux Finset.univ

/-- At high bias the gain over the tip vanishes for any finite list. The direct sum and
diminishing-increments rules reduce it to singleton full-space gains. -/
theorem tendsto_rootVal_sub_of_singletons (A : σ → Submodule K E) (lab : σ → Z × ℝ)
    (h : ∀ i, Tendsto (fun s => V.rootVal (fun _ : Unit => (⊤ : Submodule K K))
      (fun _ => lab i) s - s) atTop (𝓝 0)) :
    Tendsto (fun s => V.rootVal A lab s - s * finrank K E) atTop (𝓝 0) := by
  let excess := fun s i => V.rootVal (full K E) (fun _ => lab i) s - s * finrank K E
  have bounds (s : ℝ) :
      0 ≤ V.rootVal A lab s - s * finrank K E ∧
        V.rootVal A lab s - s * finrank K E ≤ ∑ i, excess s i := by
    let tip := fun _ : Unit => (C.tip, s)
    have hroot : V.val (full K E) tip = s * finrank K E := V.val_root s
    have hswap : V.rootVal A lab s = V.val (Sum.elim (full K E) A) (Sum.elim tip lab) :=
      V.val_congr _ _ _ _ fun ℓ => by simp only [labSum_sumElim, tip, sup_comm]
    rw [hswap, ← hroot]
    refine ⟨sub_nonneg.mpr (V.val_le_add _ _ _ _ iSup_const),
      (V.val_gain_le_sum _ _ iSup_const A lab).trans ?_⟩
    apply Finset.sum_le_sum
    intro i _
    dsimp only [excess]
    rw [← hroot]
    apply sub_le_sub_right
    apply V.val_mono _ _ _ _ (eq_top_iff.mpr (le_iSup_of_le (Sum.inl ()) le_rfl))
    intro ℓ
    rw [labSum_sumElim, labSum_sumElim, sup_comm]
    exact sup_le_sup_right (iSup₂_mono fun _ _ => le_top) _
  have hu : Tendsto (fun s => ∑ i, excess s i) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero, excess] using
      tendsto_finsetSum Finset.univ (fun i _ => V.root_full_high (E := E) (lab i) (h i))
  exact tendsto_const_nhds.squeeze hu (fun s => (bounds s).1) (fun s => (bounds s).2)

/-- At low bias a spanning family recovers its unrooted value. Choose a basis subordinate to
the family and bound the gain from the tip by its gain on those independent lines. -/
theorem tendsto_rootVal_of_singletons (A : σ → Submodule K E) (lab : σ → Z × ℝ)
    (hA : ⨆ i, A i = ⊤)
    (h : ∀ i, Tendsto (V.rootVal (fun _ : Unit => (⊤ : Submodule K K)) (fun _ => lab i))
      atBot (𝓝 (V.val (fun _ : Unit => (⊤ : Submodule K K)) (fun _ => lab i)))) :
    Tendsto (V.rootVal A lab) atBot (𝓝 (V.val A lab)) := by
  classical
  let U := ⋃ i, (A i : Set E)
  obtain ⟨S, hS, hspan, hli⟩ := exists_linearIndependent K U
  have htop : Submodule.span K S = ⊤ := by
    rw [hspan, Submodule.span_iUnion]
    simpa using hA
  let B : Basis S K E := Basis.mk hli (by simpa using htop.ge)
  let := FiniteDimensional.fintypeBasisIndex B
  have hmem (i : S) : ∃ j, B i ∈ A j := by
    simpa [B, U] using hS i.property
  choose idx hidx using hmem
  let L := fun i : S => K ∙ B i
  let b := fun i => lab (idx i)
  have hL : ⨆ i, L i = ⊤ := Submodule.span_range_eq_iSup.symm.trans B.span_eq
  have hle (ℓ : Z × ℝ) : labSum L b ℓ ≤ labSum A lab ℓ := by
    refine iSup₂_le fun i hi => le_iSup₂_of_le (idx i) hi ?_
    exact Submodule.span_le.mpr (singleton_subset_iff.mpr (hidx i))
  have hbase : Tendsto (V.rootVal L b) atBot (𝓝 (V.val L b)) := by
    obtain ⟨hval, hr⟩ := V.basis_prices B b
    change Tendsto (V.rootVal (fun i => K ∙ B i) b) atBot (𝓝 _)
    rw [show V.val L b = _ from hval, funext hr]
    apply tendsto_finsetSum
    intro i _
    exact h (idx i)
  have hu : Tendsto (fun s => V.val A lab + (V.rootVal L b s - V.val L b)) atBot
      (𝓝 (V.val A lab)) := by simpa using (hbase.sub_const (V.val L b)).const_add (V.val A lab)
  apply tendsto_const_nhds.squeeze hu
  · exact fun s => V.val_le_add _ _ _ _ hA
  · intro s
    have hs := V.val_submod L b A lab (full K E) (fun _ => (C.tip, s)) hL hle
    change V.rootVal A lab s - V.val A lab ≤ V.rootVal L b s - V.val L b at hs
    dsimp
    linarith

end Cslib.SubspaceExpr.AdditiveSupplierValue
