/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.NoncommPowering.ConcatenationTensor

/-!
# Section 3b: Non-Straddling Pullback Identity & Prefix/Suffix Annihilation (`Lemmas 3.1 & 3.2`)

Proves unconditionally over any commutative ring `K`:
1. Recursive `X`-splitting representation `xSplitList` / `xSplit` of `A ⊗ ℓ_0 ⊗ Ψ` and pure-`τ`
   vanishing (`ctensor_ell0_annihilates_isPureTau`).
2. `Lemma 3.1` (`lemma_3_1_left_prefix_annihilation`) and its right-suffix mirror twin
   (`psiChain_annihilates_zero_step`), unified through a single endpoint-factorization annihilator.
3. `Lemma 3.2` (`lemma_3_2_non_straddling_pullback`):
   `((Φ_pre ⊗ ℓ_0 ⊗ (Ξ ∘ Ĝ⁻¹)) ∘ Ĝ) = (Φ_pre ∘ Ĝ) ⊗ ℓ_0 ⊗ Ξ`.
-/

public section

noncomputable section
open scoped BigOperators

namespace Cslib.Catalytic.NoncommPowering

section NonStraddlingAndLeftPrefix
variable {K : Type*} [CommRing K] {m : ℕ}

/-! ### 1. Recursive `X`-Splitting Representation `xSplit` -/

/-- Recursive `X`-splitting representation of `(A ⊗ ℓ_0 ⊗ Ψ)` on `List (Sym m)`. -/
private def xSplitList (A Ψ : FreeAlg K m →ₗ[K] K) : List (Sym m) → K
  | [] => 0
  | none :: rest =>
      A 1 * Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList rest)) +
        xSplitList (leftMulFunc A (genX K m)) Ψ rest
  | some j :: rest =>
      xSplitList (leftMulFunc A (genTau K j)) Ψ rest

/-- Linear functional induced by `xSplitList A Ψ`. -/
private def xSplit (A Ψ : FreeAlg K m →ₗ[K] K) : FreeAlg K m →ₗ[K] K :=
  evalFunc fun w => xSplitList A Ψ (FreeMonoid.toList w)

@[simp] private lemma xSplit_one (A Ψ : FreeAlg K m →ₗ[K] K) : xSplit A Ψ 1 = 0 := by
  simp [xSplit, xSplitList]

private lemma ctensorFull_ell0_eq_xSplit (A : FreeAlg K m →ₗ[K] K) {Ψ : FreeAlg K m →ₗ[K] K}
    (hΨ : InLPlus Ψ) :
    ctensorFull A (ctensor (ell 0) Ψ) = xSplit A Ψ := by
  refine linearFunc_ext fun w => ?_
  induction w using FreeMonoid.mulRecOn generalizing A with
  | one => rw [map_one, ctensorFull_one, ctensor_one, mul_zero, xSplit_one]
  | of_mul s ws ih =>
    rw [ctensorFull_cons, ih]
    cases s with
    | none =>
      rw [map_mul, ← genX, ctensor_ell_genX_mul 0 hΨ]
      simp [xSplit, xSplitList, genX]
    | some j =>
      rw [map_mul, ctensor_ell_of_mul 0 hΨ (some j), ← genTau, ell_genTau, Pi.zero_apply,
        zero_mul, mul_zero, zero_add]
      simp [xSplit, xSplitList, genTau]

private lemma ctensor_ell0_eq_xSplit {A Ψ : FreeAlg K m →ₗ[K] K}
    (hA : InLPlus A) (hΨ : InLPlus Ψ) :
    ctensor A (ctensor (ell 0) Ψ) = xSplit A Ψ := by
  rw [ctensor_eq_ctensorFull hA (ctensor_inLPlus _ _), ctensorFull_ell0_eq_xSplit A hΨ]

private lemma xSplit_genX_mul (A Ψ : FreeAlg K m →ₗ[K] K) (Q : FreeAlg K m) :
    xSplit A Ψ (genX K m * Q) = A 1 * Ψ Q + xSplit (leftMulFunc A (genX K m)) Ψ Q :=
  DFunLike.congr_fun
    (show leftMulFunc (xSplit A Ψ) (genX K m) = (A 1) • Ψ + xSplit (leftMulFunc A (genX K m)) Ψ
      from linearFunc_ext fun _ => by simp [leftMulFunc_apply, genX, xSplit, xSplitList]) Q

private lemma xSplit_pureTau_word_mul (A Ψ : FreeAlg K m →ₗ[K] K) {u : Word m}
    (hu : (none : Sym m) ∉ FreeMonoid.toList u) (Q : FreeAlg K m) :
    xSplit A Ψ (MonoidAlgebra.of K (Word m) u * Q) =
      xSplit (leftMulFunc A (MonoidAlgebra.of K (Word m) u)) Ψ Q := by
  induction u using FreeMonoid.mulRecOn generalizing A with
  | one => rw [map_one, one_mul, leftMulFunc_one]
  | of_mul s us ih =>
    rw [FreeMonoid.toList_of_mul, List.mem_cons, not_or] at hu
    cases s with
    | none => exact (hu.1 rfl).elim
    | some j =>
      have hstep : leftMulFunc (xSplit A Ψ) (genTau K j) =
          xSplit (leftMulFunc A (genTau K j)) Ψ :=
        linearFunc_ext fun _ => by simp [leftMulFunc_apply, genTau, xSplit, xSplitList]
      rw [(MonoidAlgebra.of K (Word m)).map_mul, mul_assoc, ← genTau, ← leftMulFunc_apply, hstep,
        ih (leftMulFunc A (genTau K j)) hu.2, leftMulFunc_mul, genTau, ← map_mul]

private lemma xSplit_zero_left {Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ) :
    xSplit 0 Ψ = 0 := by
  rw [← ctensorFull_ell0_eq_xSplit 0 hΨ]
  exact linearFunc_ext fun _ => by simp [ctensorFull]

private lemma xSplit_add_left (A₁ A₂ : FreeAlg K m →ₗ[K] K)
    {Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ) :
    xSplit (A₁ + A₂) Ψ = xSplit A₁ Ψ + xSplit A₂ Ψ := by
  rw [← ctensorFull_ell0_eq_xSplit _ hΨ, ← ctensorFull_ell0_eq_xSplit _ hΨ,
    ← ctensorFull_ell0_eq_xSplit _ hΨ, ctensorFull_add_left]

private lemma xSplit_smul_left (c : K) (A : FreeAlg K m →ₗ[K] K) {Ψ : FreeAlg K m →ₗ[K] K}
    (hΨ : InLPlus Ψ) :
    xSplit (c • A) Ψ = c • xSplit A Ψ := by
  rw [← ctensorFull_ell0_eq_xSplit _ hΨ, ← ctensorFull_ell0_eq_xSplit _ hΨ, ctensorFull_smul_left]

private lemma xSplit_sum_leftMulFunc {ι : Type*} (s : Finset ι) (A : FreeAlg K m →ₗ[K] K)
    {Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ) (f : ι → FreeAlg K m) (Q : FreeAlg K m) :
    xSplit (leftMulFunc A (∑ i ∈ s, f i)) Ψ Q =
      ∑ i ∈ s, xSplit (leftMulFunc A (f i)) Ψ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leftMulFunc_zero, xSplit_zero_left hΨ]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, leftMulFunc_add, xSplit_add_left _ _ hΨ, LinearMap.add_apply,
      Finset.sum_insert ha, ih]

private lemma xSplit_isPureTau_mul (A : FreeAlg K m →ₗ[K] K)
    {Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ)
    {P : FreeAlg K m} (hP : IsPureTau P) (Q : FreeAlg K m) :
    xSplit A Ψ (P * Q) = xSplit (leftMulFunc A P) Ψ Q := by
  classical
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single P]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single P]
  rw [Finsupp.sum, Finset.sum_mul, map_sum, xSplit_sum_leftMulFunc _ A hΨ]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, smul_mul_assoc, map_smul,
    leftMulFunc_smul, xSplit_smul_left _ _ hΨ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    xSplit_pureTau_word_mul A Ψ (hP u hu) Q]

/-- Pure-`τ` vanishing: `(A ⊗ ℓ_0 ⊗ Ψ)(h) = 0` for all `A, Ψ ∈ ℒ_+` and pure-`τ` `h`. -/
lemma ctensor_ell0_annihilates_isPureTau {A Ψ : FreeAlg K m →ₗ[K] K}
    (hA : InLPlus A) (hΨ : InLPlus Ψ) {h : FreeAlg K m} (hh : IsPureTau h) :
    ctensor A (ctensor (ell 0) Ψ) h = 0 := by
  rw [ctensor_ell0_eq_xSplit hA hΨ, ← mul_one h, xSplit_isPureTau_mul A hΨ hh, xSplit_one]

/-! ### 2. Unified Endpoint Annihilation (`Lemma 3.1` and Right-Suffix Mirror Twin) -/

private lemma annihilates_unipotent_sigma_of_factor
    {Ω : FreeAlg K m →ₗ[K] K} (hΩ : InLPlus Ω) (φ : Fin (m + 1) → K)
    {G : FreeAut K m} (hG : IsUnipotentAut G)
    (op : FreeAlg K m → FreeAlg K m → FreeAlg K m)
    (hop_add : ∀ a b c, op (a + b) c = op a c + op b c)
    (hdecomp : ∀ w : Word m, 1 ≤ wordLen w → (none : Sym m) ∉ FreeMonoid.toList w →
      ∃ (j : Fin (m + 1)) (W : FreeAlg K m),
        G.hom ((sigmaAut φ).hom (MonoidAlgebra.of K (Word m) w)) =
          op (G.hom ((sigmaAut φ).hom (genTau K j))) W)
    (hlin : ∀ (j : Fin (m + 1)) (W : FreeAlg K m),
      Ω (op (genTau K j + (φ j) • genX K m) W) = 0)
    (haug2 : ∀ (g W : FreeAlg K m), IsPureTau g → InAugPow 2 g → Ω (op g W) = 0)
    {h : FreeAlg K m} (hPure : IsPureTau h) :
    Ω (G.hom ((sigmaAut φ).hom h)) = 0 := by
  refine linearFunc_eq_zero_of_support
    (Λ := pullFunc Ω (G.hom.comp (sigmaAut φ).hom)) fun w hw => ?_
  rcases Nat.eq_zero_or_pos (wordLen w) with h0 | hpos
  · rw [wordLen_eq_zero_iff.mp h0, pullFunc_apply, map_one, map_one]
    exact hΩ
  · obtain ⟨j, W, hfac⟩ := hdecomp w hpos (hPure w hw)
    set g := G.hom (genTau K j) - genTau K j
    have h1 : G.hom ((sigmaAut φ).hom (genTau K j)) = (genTau K j + (φ j) • genX K m) + g := by
      simp only [sigmaAut, mkEndo_genTau, map_add, map_smul, G.hom_X, g]
      abel
    change Ω (G.hom ((sigmaAut φ).hom (MonoidAlgebra.of K (Word m) w))) = 0
    rw [hfac, h1, hop_add, map_add, hlin j W,
      haug2 g W (isPureTau_sub (hG.1.1 j) (isPureTau_genTau j)) (hG.2 j), add_zero]

/-- **`Lemma 3.1` (Universal Left-Prefix Annihilation Law):**
    For any `φ₂ : Fin (m + 1) → K`, unipotent pure-`τ` automorphism `Ĝ₂`, and `Θ ∈ ℒ_+`,
    `Ω := ℓ_{-φ₂} ⊗ ℓ_0 ⊗ Θ` vanishes on `h` and on `Ĝ₂(Σ_{φ₂}(h))` for every `h ∈ 𝔪_τ`. -/
theorem lemma_3_1_left_prefix_annihilation (φ₂ : Fin (m + 1) → K)
    {G₂ : FreeAut K m} (hG₂ : IsUnipotentAut G₂)
    {Θ : FreeAlg K m →ₗ[K] K} (hΘ : InLPlus Θ)
    {h : FreeAlg K m} (hPure : IsPureTau h) (_hAug1 : InAugPow 1 h) :
    let Ω := ctensor (ell (-φ₂)) (ctensor (ell 0) Θ)
    Ω h = 0 ∧ Ω (G₂.hom ((sigmaAut φ₂).hom h)) = 0 := by
  intro Ω
  refine ⟨ctensor_ell0_annihilates_isPureTau (ell_inLPlus _) hΘ hPure,
    annihilates_unipotent_sigma_of_factor (ctensor_inLPlus _ _) φ₂ hG₂ (· * ·) add_mul
      ?_ (fun j W => by simp [ctensor_ell_lin_mul (-φ₂) (ctensor_inLPlus _ _)]) ?_ hPure⟩
  · intro w hw1 hnw
    cases w using FreeMonoid.mulCasesOn with
    | one => simp at hw1
    | of_mul s ws =>
      rw [FreeMonoid.toList_of_mul, List.mem_cons, not_or] at hnw
      cases s with
      | none => exact (hnw.1 rfl).elim
      | some j =>
        exact ⟨j, G₂.hom ((sigmaAut φ₂).hom (MonoidAlgebra.of K (Word m) ws)), by
          rw [(MonoidAlgebra.of K (Word m)).map_mul, map_mul, map_mul]
          rfl⟩
  · intro g W hgPure hgAug2
    refine linearFunc_eq_zero_of_support (Λ := Ω.comp (LinearMap.mulRight K W)) fun u hu => ?_
    have hu2 := mem_support_wordLen_ge hgAug2 hu
    have hnu := hgPure u hu
    cases u using FreeMonoid.mulCasesOn with
    | one => simp at hu2
    | of_mul s₁ u₁ =>
      cases u₁ using FreeMonoid.mulCasesOn with
      | one => simp [wordLen_of] at hu2
      | of_mul s₂ u₂ =>
        rw [FreeMonoid.toList_of_mul, FreeMonoid.toList_of_mul, List.mem_cons, List.mem_cons,
          not_or, not_or] at hnu
        cases s₁ with
        | none => exact (hnu.1 rfl).elim
        | some i₁ =>
          cases s₂ with
          | none => exact (hnu.2.1 rfl).elim
          | some i₂ =>
            simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, map_mul, mul_assoc]
            rw [ctensor_ell_of_mul (-φ₂) (ctensor_inLPlus _ _),
              ctensor_ell_of_mul 0 hΘ (some i₂),
              show MonoidAlgebra.of K (Word m) (FreeMonoid.of (some i₂)) = genTau K i₂ from rfl,
              ell_genTau, Pi.zero_apply, zero_mul, mul_zero]

/-- Right-suffix mirror of `Lemma 3.1`: `(Φ_pre ⊗ ℓ_0 ⊗ ℓ_{-α₀})(G₀(Σ_{α₀}(h))) = 0`. -/
lemma psiChain_annihilates_zero_step (α₀ : Fin (m + 1) → K)
    {G₀ : FreeAut K m} (hG₀ : IsUnipotentAut G₀)
    {Φ_pre : FreeAlg K m →ₗ[K] K} (hΦ : InLPlus Φ_pre)
    {h : FreeAlg K m} (hPure : IsPureTau h) :
    ctensor Φ_pre (ctensor (ell 0) (ell (-α₀))) (G₀.hom ((sigmaAut α₀).hom h)) = 0 := by
  rw [← ctensor_assoc hΦ (ell_inLPlus 0) (ell_inLPlus (-α₀))]
  refine annihilates_unipotent_sigma_of_factor (ctensor_inLPlus _ _) α₀ hG₀ (fun a b => b * a)
    (fun a b c => mul_add c a b) ?_
    (fun i W => by simp [ctensor_mul_ell_lin (ctensor_inLPlus _ _) (-α₀)]) ?_ hPure
  · intro w hw1 hnw
    obtain ⟨ws, s, rfl⟩ := word_snoc_of_pos hw1
    rw [FreeMonoid.toList_mul, List.mem_append, not_or] at hnw
    cases s with
    | none => exact (hnw.2 (by simp)).elim
    | some i =>
      exact ⟨i, G₀.hom ((sigmaAut α₀).hom (MonoidAlgebra.of K (Word m) ws)), by
        rw [(MonoidAlgebra.of K (Word m)).map_mul, map_mul, map_mul]
        rfl⟩
  · intro g W hgPure hgAug2
    refine linearFunc_eq_zero_of_support
      (Λ := leftMulFunc (ctensor (ctensor Φ_pre (ell 0)) (ell (-α₀))) W) fun u hu => ?_
    obtain ⟨u_pre, s₁, s₂, rfl⟩ := word_snoc2_of_ge_two (mem_support_wordLen_ge hgAug2 hu)
    have hnu := hgPure _ hu
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, List.mem_append, List.mem_append,
      not_or, not_or] at hnu
    cases s₁ with
    | none => exact (hnu.1.2 (by simp)).elim
    | some i₁ =>
      cases s₂ with
      | none => exact (hnu.2 (by simp)).elim
      | some i₂ =>
        simp only [leftMulFunc_apply, map_mul, ← mul_assoc]
        rw [ctensor_mul_ell_of (ctensor_inLPlus _ _) (-α₀), ctensor_mul_ell_of hΦ 0 _ (some i₁),
          ← genTau]
        simp

/-! ### 3. `Lemma 3.2`: The Non-Straddling Pullback Identity -/

private lemma xSplit_pullback_pureTauAut {G : FreeAut K m} (hG : IsPureTauAut G)
    {Ξ : FreeAlg K m →ₗ[K] K} (hΞ : InLPlus Ξ) (A : FreeAlg K m →ₗ[K] K) (w : Word m) :
    xSplit A (pullFunc Ξ G.inv) (G.hom (MonoidAlgebra.of K (Word m) w)) =
      xSplit (pullFunc A G.hom) Ξ (MonoidAlgebra.of K (Word m) w) := by
  have hΨ := pullFunc_inLPlus hΞ G.inv
  induction w using FreeMonoid.mulRecOn generalizing A with
  | one => rw [map_one, map_one, xSplit_one, xSplit_one]
  | of_mul s ws ih =>
    rw [map_mul, map_mul]
    cases s with
    | none =>
      have hcomm : pullFunc (leftMulFunc A (genX K m)) G.hom =
          leftMulFunc (pullFunc A G.hom) (genX K m) :=
        LinearMap.ext fun _ => by simp [G.hom_X]
      rw [← genX, G.hom_X, xSplit_genX_mul, xSplit_genX_mul, pullFunc_apply, G.inv_hom_apply,
        ih (leftMulFunc A (genX K m)), hcomm]
      simp
    | some j =>
      have hcomm : pullFunc (leftMulFunc A (G.hom (genTau K j))) G.hom =
          leftMulFunc (pullFunc A G.hom) (genTau K j) :=
        LinearMap.ext fun _ => by simp [map_mul]
      rw [← genTau, xSplit_isPureTau_mul A hΨ (hG.1 j),
        xSplit_isPureTau_mul (pullFunc A G.hom) hΞ (isPureTau_genTau j),
        ih (leftMulFunc A (G.hom (genTau K j))), hcomm]

/-- **`Lemma 3.2` (The Non-Straddling Pullback Identity):**
    For any unipotent pure-`τ` automorphism `Ĝ`, `Φ_pre ∈ ℒ_+`, and `Ξ ∈ ℒ_+`, setting
    `Ψ̃ := Ξ ∘ Ĝ⁻¹`, we have `((Φ_pre ⊗ ℓ_0 ⊗ Ψ̃) ∘ Ĝ) = (Φ_pre ∘ Ĝ) ⊗ ℓ_0 ⊗ Ξ`
    on all of `FreeAlg K m`. -/
theorem lemma_3_2_non_straddling_pullback {G : FreeAut K m} (hG : IsUnipotentAut G)
    {Φ_pre Ξ : FreeAlg K m →ₗ[K] K} (hΦ : InLPlus Φ_pre) (hΞ : InLPlus Ξ) :
    pullFunc (ctensor Φ_pre (ctensor (ell 0) (pullFunc Ξ G.inv))) G.hom =
      ctensor (pullFunc Φ_pre G.hom) (ctensor (ell 0) Ξ) := by
  rw [ctensor_ell0_eq_xSplit hΦ (pullFunc_inLPlus hΞ G.inv),
    ctensor_ell0_eq_xSplit (pullFunc_inLPlus hΦ G.hom) hΞ]
  exact linearFunc_ext (xSplit_pullback_pureTauAut hG.1 hΞ Φ_pre)

end NonStraddlingAndLeftPrefix
end Cslib.Catalytic.NoncommPowering

end
