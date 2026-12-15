/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.VandermondeInsertion
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Column ranks of events

For events `F_k` and columns `c_k`, the *column rank* is `dim_*(Σ_k c_k F_k)` and the *rank loss*
`Σ_k dim_* F_k - dim_*(Σ_k c_k F_k)` is the dimension of the kernel of the column map on
`⊕_k F_k` (`Cslib.SubspaceExpr.sum_dim_sub_dim_addImg`). So the rank loss decreases as the events
shrink (`Cslib.SubspaceExpr.rankLoss_anti`) while the column rank grows with them
(`Cslib.SubspaceExpr.dim_addImg_mono`), and neither depends on the order of the columns
(`Cslib.SubspaceExpr.dim_addImg_perm`) [OpenAI2026HamiltonianPermanent, Section 10.3].

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset

namespace Cslib.SubspaceExpr

variable {K J : Type} [Field K] (D : DimCalculus K J)
variable {e ι : Type} [Fintype e] [DecidableEq e] [Fintype ι] [DecidableEq ι]

omit [DecidableEq e] in
/-- The events in direct sum: `dim_* (0 ⊕ ⊕_k F_k) = Σ_k dim_* F_k`. -/
theorem dim_base_zero (F : ι → PPExpr K J Unit) :
    D.dim (PPExpr.base (PPExpr.zero e) F) = ∑ k, D.dim (F k) := by
  classical
  let Emb : Matrix (e ⊕ ι) (Σ _ : ι, Unit) K := fun y x => if y = Sum.inr x.1 then 1 else 0
  let P : Matrix (Σ _ : ι, Unit) (e ⊕ ι) K := fun x y => if y = Sum.inr x.1 then 1 else 0
  have hP : P * Emb = 1 := by
    ext ⟨i, ⟨⟩⟩ ⟨i', ⟨⟩⟩
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type]
    simp only [P, Emb, reduceCtorEq, ↓reduceIte, mul_zero, sum_const_zero, Sum.inr.injEq,
      mul_ite, mul_one, zero_add, Sigma.mk.injEq, heq_eq_eq, and_true]
    by_cases h : i = i'
    · subst h; simp
    · simp [h, eq_comm]
  rw [← D.dim_dsum F, ← D.dim_image_of_leftInverse hP]
  refine D.dim_eq_of_eval_eq fun N _ _ S => ?_
  ext w
  rw [PPExpr.mem_eval_base, PPExpr.eval_image, Submodule.mem_map, PPExpr.eval_zero]
  constructor
  · rintro ⟨h0, hF⟩
    refine ⟨fun x => w (Sum.inr x.1), (PPExpr.mem_eval_dsum _ S _).mpr fun k => ?_, ?_⟩
    · have := hF k
      rw [PPExpr.MemOne] at this
      convert this using 1
    · funext y
      rcases y with r | k
      · have := congrFun ((Submodule.mem_bot K).mp h0) r
        simp only [Pi.zero_apply] at this
        rw [Matrix.matMap_apply, this]
        simp [Emb]
      · rw [Matrix.matMap_apply, Fintype.sum_sigma]
        simp [Emb]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(Submodule.mem_bot K).mpr ?_, fun k => ?_⟩
    · funext r
      rw [Matrix.matMap_apply]
      simp [Emb]
    · have := (PPExpr.mem_eval_dsum _ S _).mp hv k
      rw [PPExpr.MemOne]
      convert this using 1
      funext u
      rw [Matrix.matMap_apply, Fintype.sum_sigma]
      simp [Emb]

omit [Fintype e] [DecidableEq e] in
theorem base_zero_mono {F F' : ι → PPExpr K J Unit} (h : ∀ k, (F k).Le (F' k)) :
    (PPExpr.base (PPExpr.zero e) F).Le (PPExpr.base (PPExpr.zero e) F') := fun N _ _ S w hw => by
  rw [PPExpr.mem_eval_base] at hw ⊢
  exact ⟨hw.1, fun k => h k N S (hw.2 k)⟩

/-- **The rank loss is the dimension of the kernel of the column map.** -/
theorem sum_dim_sub_dim_addImg (F : ι → PPExpr K J Unit) (c : ι → e → K) :
    ∑ k, D.dim (F k) - D.dim (PPExpr.addImg (PPExpr.zero e) F c) =
      D.dim ((PPExpr.base (PPExpr.zero e) F).kerInf (PPExpr.rowMat c)) := by
  rw [← dim_base_zero (e := e) D F,
    D.dim_kernel (PPExpr.rowMat c) (PPExpr.base (PPExpr.zero e) F)]
  ring

/-- **The rank loss decreases as the events shrink.** -/
theorem rankLoss_anti {F F' : ι → PPExpr K J Unit} (h : ∀ k, (F' k).Le (F k)) (c : ι → e → K) :
    ∑ k, D.dim (F' k) - D.dim (PPExpr.addImg (PPExpr.zero e) F' c) ≤
      ∑ k, D.dim (F k) - D.dim (PPExpr.addImg (PPExpr.zero e) F c) := by
  rw [sum_dim_sub_dim_addImg, sum_dim_sub_dim_addImg]
  refine D.dim_mono fun N _ _ S => ?_
  rw [PPExpr.eval_kerInf, PPExpr.eval_kerInf]
  exact inf_le_inf_right _ (base_zero_mono h N S)

theorem rankLoss_nonneg (F : ι → PPExpr K J Unit) (c : ι → e → K) :
    0 ≤ ∑ k, D.dim (F k) - D.dim (PPExpr.addImg (PPExpr.zero e) F c) := by
  rw [sum_dim_sub_dim_addImg]
  exact D.dim_nonneg _

/-- **The column rank grows with the events.** -/
theorem dim_addImg_mono {F F' : ι → PPExpr K J Unit} (h : ∀ k, (F k).Le (F' k))
    (c : ι → e → K) :
    D.dim (PPExpr.addImg (PPExpr.zero e) F c) ≤ D.dim (PPExpr.addImg (PPExpr.zero e) F' c) :=
  D.dim_mono ((base_zero_mono h).image _)

/-- **The column rank does not depend on the order of the columns.** -/
theorem dim_addImg_perm (U : PPExpr K J e) (F : ι → PPExpr K J Unit) (c : ι → e → K)
    (π : ι ≃ ι) :
    D.dim (PPExpr.addImg U (F ∘ π) (c ∘ π)) = D.dim (PPExpr.addImg U F c) :=
  D.dim_eq_of_eval_eq fun N _ _ S => by
    ext w
    rw [PPExpr.mem_eval_addImg, PPExpr.mem_eval_addImg]
    constructor
    · rintro ⟨u, hu, x, hx, rfl⟩
      refine ⟨u, hu, x ∘ π.symm, fun k => by simpa using hx (π.symm k), ?_⟩
      congr 1
      rw [← Equiv.sum_comp π (fun k => fun r => c k r • (x ∘ π.symm) k)]
      simp
    · rintro ⟨u, hu, x, hx, rfl⟩
      refine ⟨u, hu, x ∘ π, fun k => hx (π k), ?_⟩
      congr 1
      rw [← Equiv.sum_comp π]
      rfl

/-- An expression in `X^b` has dimension at most `b dim_* X`. -/
theorem dim_le_mul_top {b : ℕ} (T : PPExpr K J (Fin b)) :
    D.dim T ≤ b * D.dim (PPExpr.top : PPExpr K J Unit) := by
  have h := dim_addImg_single D (fun _ : Fin b => (PPExpr.top : PPExpr K J Unit))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [← h]
  refine D.dim_mono fun N _ _ S w _ => ?_
  rw [PPExpr.mem_eval_addImg]
  refine ⟨0, by rw [PPExpr.eval_zero]; exact Submodule.zero_mem _, w, fun k => ?_, ?_⟩
  · rw [PPExpr.MemOne, PPExpr.eval_top]
    exact Submodule.mem_top
  · funext r
    simp [Finset.sum_apply, Pi.single_apply]

/-- **Vandermonde columns at distinct parameters put their events in direct sum.** -/
theorem dim_addImg_vand {b : ℕ} (F : Fin b → PPExpr K J Unit) {t : Fin b → K}
    (ht : Function.Injective t) :
    D.dim (PPExpr.addImg (PPExpr.zero (Fin b)) F fun k => vand b (t k)) = ∑ k, D.dim (F k) := by
  have hker : D.dim ((PPExpr.base (PPExpr.zero (Fin b)) F).kerInf
      (PPExpr.rowMat fun k => vand b (t k))) = 0 := by
    refine le_antisymm ?_ (D.dim_nonneg _)
    rw [← D.dim_zero_expr (Fin b ⊕ Fin b)]
    refine D.dim_mono fun N _ _ S w hw => ?_
    rw [PPExpr.eval_kerInf, Submodule.mem_inf, PPExpr.mem_eval_base, LinearMap.mem_ker] at hw
    obtain ⟨⟨h0, -⟩, hker⟩ := hw
    rw [PPExpr.eval_zero, Submodule.mem_bot] at h0 ⊢
    set V : Matrix (Fin b) (Fin b) K := (Matrix.vandermonde t).transpose
    have hV : IsUnit V.det := by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ht)
    have hx : Matrix.matMap V (fun k => w (Sum.inr k)) = 0 := by
      funext r
      have := congrFun hker r
      rw [Matrix.matMap_apply, Fintype.sum_sum_type] at this
      simp only [PPExpr.rowMat_inl, PPExpr.rowMat_inr, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at this
      have h0r := congrFun h0 r
      simp only [Pi.zero_apply] at h0r
      rw [h0r, zero_add] at this
      rw [Matrix.matMap_apply]
      simpa [V, vand, Matrix.vandermonde_apply] using this
    have hinv : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV
    have hx0 : (fun k => w (Sum.inr k)) = 0 := by
      exact Matrix.matMap_injective hinv (hx.trans (map_zero _).symm)
    funext y
    rcases y with r | k
    · exact congrFun h0 r
    · exact congrFun hx0 k
  have := sum_dim_sub_dim_addImg D F fun k => vand b (t k)
  linarith

/-- Dropping columns can only decrease the column rank. -/
theorem dim_addImg_comp_le {ι' : Type} [Fintype ι'] [DecidableEq ι'] (F : ι → PPExpr K J Unit)
    (c : ι → e → K) {f : ι' → ι} (hf : Function.Injective f) :
    D.dim (PPExpr.addImg (PPExpr.zero e) (F ∘ f) (c ∘ f)) ≤
      D.dim (PPExpr.addImg (PPExpr.zero e) F c) := by
  classical
  refine D.dim_mono fun N _ _ S w hw => ?_
  rw [PPExpr.mem_eval_addImg] at hw ⊢
  obtain ⟨u, hu, x, hx, rfl⟩ := hw
  refine ⟨u, hu, fun k => if h : ∃ k', f k' = k then x h.choose else 0, fun k => ?_, ?_⟩
  · by_cases h : ∃ k', f k' = k
    · simp only [h, ↓reduceDIte]
      have := hx h.choose
      simp only [Function.comp, h.choose_spec] at this
      exact this
    · simp only [h, ↓reduceDIte, PPExpr.MemOne]
      exact Submodule.zero_mem _
  · congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨f, hf⟩)) fun k _ hk => by
      have : ¬ ∃ k', f k' = k := fun ⟨k', hk'⟩ => hk (by simp [← hk'])
      funext r
      simp [this], Finset.sum_map]
    refine Finset.sum_congr rfl fun k' _ => ?_
    have h : ∃ k'', f k'' = f k' := ⟨k', rfl⟩
    have := hf h.choose_spec
    simp [h, this]

end Cslib.SubspaceExpr
