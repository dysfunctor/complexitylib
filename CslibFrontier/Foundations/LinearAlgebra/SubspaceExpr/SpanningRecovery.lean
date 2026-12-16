/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierThreshold
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierRank
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierSubmodFamily

/-!
# Recovery for spanning supplier lists

The rooted value `λ_L(s)` of an additive supplier value adjoins the whole space as a supplier at the
tip with bias `s`. Its limits at high and low root bias are the hypotheses of
`Cslib.SubspaceExpr.SupplierValue.tendsto_recovery_of_tendsto_rootVal`. Both reduce to the rooted
value of a single full line. At high root bias the excess `λ_L(s) - s dim E` lies between zero and a
sum over the suppliers: the excess of the whole space supplied at that supplier's label. At low root
bias a basis drawn from a spanning list spans the same space, and diminishing increments bound the
gain from the root by its gain on this basis. The direct sum rule reduces the basis computation to
one-dimensional prices [OpenAI2026HamiltonianPermanent, Section 10.1].

## Main results

* `Cslib.SubspaceExpr.AdditiveSupplierValue.tendsto_rootVal_sub_of_singletons`: if the excess of
  every full line vanishes at high root bias, so does the excess of every finite list.
* `Cslib.SubspaceExpr.AdditiveSupplierValue.tendsto_rootVal_of_singletons`: if every full line
  recovers its unrooted value at low root bias, so does every spanning list.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.1][OpenAI2026HamiltonianPermanent]
-/

public section

universe u v

open Set Filter Topology Module
namespace Cslib.SubspaceExpr.AdditiveSupplierValue

variable {K : Type u} [Field K] {Z : Type*} [TopologicalSpace Z] {C : SiteCone Z}
  (V : AdditiveSupplierValue.{u, v} K C)
variable {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- The whole space as a single supplier. -/
private abbrev full (K E : Type u) [Field K] [AddCommGroup E] [Module K E] :
    PUnit.{v+1} → Submodule K E := fun _ => ⊤

/-- The rooted value depends only on the subspace supplied at each label. -/
private theorem rootVal_congr {ι κ : Type v} [Fintype ι] [Fintype κ]
    (A : ι → Submodule K E) (a : ι → Z × ℝ) (B : κ → Submodule K E) (b : κ → Z × ℝ)
    (h : ∀ ℓ, labSum A a ℓ = labSum B b ℓ) :
    V.rootVal A a = V.rootVal B b := by
  funext s
  apply V.val_congr
  intro ℓ
  simp only [labSum_sumElim, h]

/-- The lines of a basis carry the sums of the one-dimensional values and rooted values. Each line
is indexed by a copy of `PUnit` to stay in the supplier universe. -/
private theorem basis_prices {ι : Type} [Fintype ι] (B : Basis ι K E) (lab : ι → Z × ℝ) :
    V.val (fun p : Σ _ : ι, PUnit.{v+1} => K ∙ B p.1) (fun p => lab p.1) =
        ∑ i, V.val (full.{u, v} K K) (fun _ => lab i) ∧
      ∀ s, V.rootVal (fun p : Σ _ : ι, PUnit.{v+1} => K ∙ B p.1) (fun p => lab p.1) s =
        ∑ i, V.rootVal (full.{u, v} K K) (fun _ => lab i) s := by
  classical
  let e := B.equivFun.symm
  have hmap : (fun p : Σ _ : ι, PUnit.{v+1} =>
      ((full.{u, v} K K p.2).map (LinearMap.single K (fun _ : ι => K) p.1)).map e.toLinearMap) =
        fun p => K ∙ B p.1 := by
    funext p
    have htop : K ∙ (1 : K) = ⊤ := Ideal.span_singleton_one
    dsimp only [full]
    rw [← htop, Submodule.map_span, image_singleton, Submodule.map_span, image_singleton]
    change K ∙ B.equivFun.symm (Pi.single p.1 1) = _
    rw [_root_.Basis.equivFun_symm_single]
  refine ⟨?_, fun s => ?_⟩
  · rw [← hmap, V.val_map]
    exact V.val_pi (fun _ : ι => full.{u, v} K K) (fun i _ => lab i) fun _ => iSup_const
  · rw [← hmap, V.rootVal_map]
    exact V.rootVal_pi (fun _ : ι => full.{u, v} K K) (fun i _ => lab i) s

/-- The excess of the full space is `dim E` times the excess of a full line. -/
private theorem root_full_high (j : Z × ℝ)
    (h : Tendsto (fun s => V.rootVal (full.{u, v} K K) (fun _ => j) s - s) atTop (𝓝 0)) :
    Tendsto (fun s => V.rootVal (full.{u, v} K E) (fun _ => j) s - s * finrank K E) atTop
      (𝓝 0) := by
  let B := finBasis K E
  have hl (ℓ : Z × ℝ) :
      labSum (fun p : Σ _ : Fin (finrank K E), PUnit.{v+1} => K ∙ B p.1) (fun _ => j) ℓ =
        labSum (full.{u, v} K E) (fun _ => j) ℓ := by
    by_cases he : j = ℓ
    · subst ℓ
      simpa only [labSum, iSup_pos rfl, iSup_sigma, iSup_const] using
        Submodule.span_range_eq_iSup.symm.trans B.span_eq
    · simp [labSum, he]
  have he (s : ℝ) : V.rootVal (full.{u, v} K E) (fun _ => j) s =
      finrank K E * V.rootVal (full.{u, v} K K) (fun _ => j) s := by
    simp [← V.rootVal_congr _ _ _ _ hl, (V.basis_prices B fun _ => j).2]
  simpa only [he, mul_sub, mul_zero, mul_comm _ (finrank K E : ℝ)] using
    h.const_mul (finrank K E : ℝ)

/-- A spanning family contains a basis, indexed by `Fin n`, whose vectors each lie in one
member. -/
private theorem exists_basis_subordinate {ι : Type*} (A : ι → Submodule K E) (hA : ⨆ i, A i = ⊤) :
    ∃ (n : ℕ) (B : Basis (Fin n) K E) (idx : Fin n → ι), ∀ i, B i ∈ A (idx i) := by
  obtain ⟨S, hS, hspan, hli⟩ := exists_linearIndependent K (⋃ i, (A i : Set E))
  have htop : Submodule.span K S = ⊤ := by
    rw [hspan, Submodule.span_iUnion]
    simpa using hA
  let B : Basis S K E := Basis.mk hli (by simpa using htop.ge)
  let := FiniteDimensional.fintypeBasisIndex B
  have hmem (i : Fin (Fintype.card S)) : ∃ j, B.reindex (Fintype.equivFin S) i ∈ A j := by
    simpa [B] using hS ((Fintype.equivFin S).symm i).property
  choose idx hidx using hmem
  exact ⟨_, _, idx, hidx⟩

variable {σ : Type v} [Fintype σ]

/-- The total gain of adjoining a finite family to a spanning base is bounded by the sum of
the individual gains over that base. -/
private theorem val_gain_le_sum {τ : Type v} [Fintype τ]
    (A : σ → Submodule K E) (lab : σ → Z × ℝ) (hA : ⨆ i, A i = ⊤)
    (B : τ → Submodule K E) (b : τ → Z × ℝ) :
    V.val (Sum.elim A B) (Sum.elim lab b) - V.val A lab ≤
      ∑ j, (V.val (Sum.elim A (fun _ : PUnit.{v+1} => B j)) (Sum.elim lab (fun _ => b j)) -
        V.val A lab) := by
  classical
  let sub := fun (S : Finset τ) i => if i ∈ S then B i else ⊥
  let gain := fun j =>
    V.val (Sum.elim A (fun _ : PUnit.{v+1} => B j)) (Sum.elim lab (fun _ => b j)) - V.val A lab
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
        (Sum.elim (Sum.elim A (sub S)) (fun _ : PUnit.{v+1} => B j))
        (Sum.elim (Sum.elim lab b) (fun _ => b j)) (fun ℓ => by
          simp only [labSum_sumElim]
          dsimp only [sub]
          rw [SupplierValue.labSum_update_insert, sup_assoc])
      have hi := V.val_submod A lab (Sum.elim A (sub S)) (Sum.elim lab b)
        (fun _ : PUnit.{v+1} => B j) (fun _ => b j) hA
        (fun ℓ => by rw [labSum_sumElim]; exact le_sup_left)
      rw [he, Finset.sum_insert hj]
      dsimp only [gain] at *
      linarith
  simpa [sub, gain] using aux Finset.univ

/-- **High-bias recovery.** If the excess of every full line vanishes at high root bias, so does
the excess `λ_L(s) - s dim E` of every finite list. The direct sum and diminishing-increments
rules bound it by the excesses of the full space at the individual labels. -/
theorem tendsto_rootVal_sub_of_singletons (A : σ → Submodule K E) (lab : σ → Z × ℝ)
    (h : ∀ i, Tendsto (fun s => V.rootVal (fun _ : PUnit.{v+1} => (⊤ : Submodule K K))
      (fun _ => lab i) s - s) atTop (𝓝 0)) :
    Tendsto (fun s => V.rootVal A lab s - s * finrank K E) atTop (𝓝 0) := by
  let excess := fun s i =>
    V.rootVal (full.{u, v} K E) (fun _ => lab i) s - s * finrank K E
  have bounds (s : ℝ) :
      0 ≤ V.rootVal A lab s - s * finrank K E ∧
        V.rootVal A lab s - s * finrank K E ≤ ∑ i, excess s i := by
    let tip := fun _ : PUnit.{v+1} => (C.tip, s)
    have hroot : V.val (full.{u, v} K E) tip = s * finrank K E := V.val_root s
    have hswap : V.rootVal A lab s = V.val (Sum.elim (full.{u, v} K E) A) (Sum.elim tip lab) :=
      V.val_congr _ _ _ _ fun ℓ => by simp only [labSum_sumElim, tip, sup_comm]
    rw [hswap, ← hroot]
    refine ⟨sub_nonneg.mpr (V.val_le_add _ _ _ _ iSup_const),
      (V.val_gain_le_sum _ _ iSup_const A lab).trans ?_⟩
    apply Finset.sum_le_sum
    intro i _
    dsimp only [excess]
    rw [← hroot]
    apply sub_le_sub_right
    apply V.val_mono _ _ _ _ (eq_top_iff.mpr (le_iSup_of_le (Sum.inl PUnit.unit) le_rfl))
    intro ℓ
    rw [labSum_sumElim, labSum_sumElim, sup_comm]
    exact sup_le_sup_right (iSup₂_mono fun _ _ => le_top) _
  have hu : Tendsto (fun s => ∑ i, excess s i) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero, excess] using
      tendsto_finsetSum Finset.univ (fun i _ => V.root_full_high (E := E) (lab i) (h i))
  exact tendsto_const_nhds.squeeze hu (fun s => (bounds s).1) (fun s => (bounds s).2)

/-- **Low-bias recovery.** If every full line recovers its unrooted value at low root bias, so
does every spanning family. Choose a basis subordinate to the family and bound the gain from the
root by its gain on those independent lines. -/
theorem tendsto_rootVal_of_singletons (A : σ → Submodule K E) (lab : σ → Z × ℝ)
    (hA : ⨆ i, A i = ⊤)
    (h : ∀ i, Tendsto (V.rootVal (fun _ : PUnit.{v+1} => (⊤ : Submodule K K)) (fun _ => lab i))
      atBot (𝓝 (V.val (fun _ : PUnit.{v+1} => (⊤ : Submodule K K)) (fun _ => lab i)))) :
    Tendsto (V.rootVal A lab) atBot (𝓝 (V.val A lab)) := by
  obtain ⟨n, B, idx, hidx⟩ := exists_basis_subordinate A hA
  let L := fun p : Σ _ : Fin n, PUnit.{v+1} => K ∙ B p.1
  let b := fun p : Σ _ : Fin n, PUnit.{v+1} => lab (idx p.1)
  have hL : ⨆ p, L p = ⊤ := by
    simpa only [L, iSup_sigma, iSup_const] using
      Submodule.span_range_eq_iSup.symm.trans B.span_eq
  have hle (ℓ : Z × ℝ) : labSum L b ℓ ≤ labSum A lab ℓ := by
    refine iSup₂_le fun p hp => le_iSup₂_of_le (idx p.1) hp ?_
    exact Submodule.span_le.mpr (singleton_subset_iff.mpr (hidx p.1))
  have hbase : Tendsto (V.rootVal L b) atBot (𝓝 (V.val L b)) := by
    obtain ⟨hval, hr⟩ := V.basis_prices B fun i => lab (idx i)
    rw [show V.val L b = _ from hval, show V.rootVal L b = _ from funext hr]
    exact tendsto_finsetSum _ fun i _ => h (idx i)
  have hu : Tendsto (fun s => V.val A lab + (V.rootVal L b s - V.val L b)) atBot
      (𝓝 (V.val A lab)) := by simpa using (hbase.sub_const (V.val L b)).const_add (V.val A lab)
  apply tendsto_const_nhds.squeeze hu
  · exact fun s => V.val_le_add _ _ _ _ hA
  · intro s
    have hs := V.val_submod L b A lab (full.{u, v} K E) (fun _ => (C.tip, s)) hL hle
    change V.rootVal A lab s - V.val A lab ≤ V.rootVal L b s - V.val L b at hs
    dsimp
    linarith

end Cslib.SubspaceExpr.AdditiveSupplierValue
