/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.NoncommPowering.FreeAut

/-!
# Section 3a: Dual Functionals and Concatenation Tensor Calculus (`Definition 3.0`)

Develops the linear-functional and concatenation-tensor algebra on `FreeAlg K m` unconditionally
over any commutative ring `K`:
- Basis functionals `evalFunc`, pullbacks `pullFunc`, left-multiplication shifts `leftMulFunc`,
  and the augmentation-annihilating space `InLPlus`.
- Single-letter functionals `ell θ`, exact shift law `ell_comp_sigmaAut`, and shift-invariance
  of differences `ell_sub_ell_zero_comp_sigmaAut`.
- Concatenation tensor `ctensor` (and full convolution `ctensorFull`), associativity
  `ctensor_assoc`, left/right single-letter factorizations (`ctensor_ell_of_mul`,
  `ctensor_mul_ell_of`), exact distributivity `ctensor_comp_sigmaAut`, and iterated left powers
  `tensorLeftPow`.
-/

public section

noncomputable section
open scoped BigOperators

namespace Cslib.Catalytic.NoncommPowering

section ConcatenationTensorCalculus
variable {K : Type*} [CommRing K] {m : ℕ}

/-! ### 1. Basis Functionals, Pullbacks, and Left Multiplication -/

/-- Canonical `K`-linear extension of `f : Word m → K` to `FreeAlg K m →ₗ[K] K`. -/
@[expose] def evalFunc (f : Word m → K) : FreeAlg K m →ₗ[K] K where
  toFun P := P.coeff.sum fun w c => c * f w
  map_add' A B := by
    rw [MonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  map_smul' r A := by
    rw [MonoidAlgebra.coeff_smul, RingHom.id_apply,
      Finsupp.sum_smul_index' (fun _ => zero_mul _), Finsupp.sum, Finsupp.sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun w _ => smul_mul_assoc r (A.coeff w) (f w)

@[simp] lemma evalFunc_single (f : Word m → K) (w : Word m) (c : K) :
    evalFunc f (MonoidAlgebra.single w c) = c * f w := by
  change (MonoidAlgebra.single w c).coeff.sum (fun u a => a * f u) = c * f w
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

lemma evalFunc_of (f : Word m → K) (w : Word m) :
    evalFunc f (MonoidAlgebra.of K (Word m) w) = f w := by
  rw [MonoidAlgebra.of_apply, evalFunc_single, one_mul]

@[simp] lemma evalFunc_one (f : Word m → K) : evalFunc f 1 = f 1 := evalFunc_of f 1

lemma linearFunc_ext {Λ₁ Λ₂ : FreeAlg K m →ₗ[K] K}
    (h : ∀ w : Word m, Λ₁ (MonoidAlgebra.of K (Word m) w) =
      Λ₂ (MonoidAlgebra.of K (Word m) w)) : Λ₁ = Λ₂ := by
  classical
  refine LinearMap.ext fun P => ?_
  have hP := (MonoidAlgebra.sum_coeff_single P).symm
  conv_lhs => rw [hP]
  conv_rhs => rw [hP]
  rw [map_finsuppSum, map_finsuppSum, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, map_smul, map_smul, h w]

/-- If a `K`-linear functional `Λ` vanishes on every basis word in the support of `P`, then
    `Λ P = 0`. -/
lemma linearFunc_eq_zero_of_support {Λ : FreeAlg K m →ₗ[K] K} {P : FreeAlg K m}
    (h : ∀ w ∈ P.coeff.support, Λ (MonoidAlgebra.of K (Word m) w) = 0) : Λ P = 0 := by
  classical
  rw [← MonoidAlgebra.sum_coeff_single P, map_finsuppSum, Finsupp.sum]
  refine Finset.sum_eq_zero fun w hw => ?_
  rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, map_smul, h w hw, smul_zero]

/-- Pullback `Λ ∘ Φ` of a `K`-linear functional along a `K`-algebra endomorphism `Φ`. -/
@[expose] def pullFunc (Λ : FreeAlg K m →ₗ[K] K) (Φ : FreeAlg K m →ₐ[K] FreeAlg K m) :
    FreeAlg K m →ₗ[K] K :=
  Λ.comp Φ.toLinearMap

@[simp] lemma pullFunc_apply (Λ : FreeAlg K m →ₗ[K] K) (Φ : FreeAlg K m →ₐ[K] FreeAlg K m)
    (P : FreeAlg K m) : pullFunc Λ Φ P = Λ (Φ P) := rfl

@[simp] lemma pullFunc_id (Λ : FreeAlg K m →ₗ[K] K) :
    pullFunc Λ (AlgHom.id K (FreeAlg K m)) = Λ := rfl

lemma pullFunc_comp (Λ : FreeAlg K m →ₗ[K] K) (Φ Ψ : FreeAlg K m →ₐ[K] FreeAlg K m) :
    pullFunc (pullFunc Λ Φ) Ψ = pullFunc Λ (Φ.comp Ψ) := rfl

/-- Left-multiplication functional `Q ↦ A(P * Q)`. -/
@[expose] def leftMulFunc (A : FreeAlg K m →ₗ[K] K) (P : FreeAlg K m) : FreeAlg K m →ₗ[K] K where
  toFun Q := A (P * Q)
  map_add' Q₁ Q₂ := by rw [mul_add, map_add]
  map_smul' r Q := by rw [mul_smul_comm, map_smul, RingHom.id_apply]

@[simp] lemma leftMulFunc_apply (A : FreeAlg K m →ₗ[K] K) (P Q : FreeAlg K m) :
    leftMulFunc A P Q = A (P * Q) := rfl

@[simp] lemma leftMulFunc_one (A : FreeAlg K m →ₗ[K] K) : leftMulFunc A 1 = A :=
  LinearMap.ext fun _ => by simp

lemma leftMulFunc_mul (A : FreeAlg K m →ₗ[K] K) (P₁ P₂ : FreeAlg K m) :
    leftMulFunc (leftMulFunc A P₁) P₂ = leftMulFunc A (P₁ * P₂) :=
  LinearMap.ext fun _ => by simp [mul_assoc]

lemma leftMulFunc_zero (A : FreeAlg K m →ₗ[K] K) : leftMulFunc A 0 = 0 :=
  LinearMap.ext fun _ => by simp

lemma leftMulFunc_add (A : FreeAlg K m →ₗ[K] K) (P₁ P₂ : FreeAlg K m) :
    leftMulFunc A (P₁ + P₂) = leftMulFunc A P₁ + leftMulFunc A P₂ :=
  LinearMap.ext fun _ => by simp [add_mul]

lemma leftMulFunc_smul (A : FreeAlg K m →ₗ[K] K) (c : K) (P : FreeAlg K m) :
    leftMulFunc A (c • P) = c • leftMulFunc A P :=
  LinearMap.ext fun _ => by simp

/-- Augmentation-annihilating functional space `ℒ_+ = {Φ : Φ(1) = 0}` (`Definition 3.0(2)`). -/
@[expose] def InLPlus (Φ : FreeAlg K m →ₗ[K] K) : Prop := Φ 1 = 0

lemma pullFunc_inLPlus {Φ : FreeAlg K m →ₗ[K] K} (hΦ : InLPlus Φ)
    (Ψ : FreeAlg K m →ₐ[K] FreeAlg K m) : InLPlus (pullFunc Φ Ψ) := by
  simpa [InLPlus] using hΦ

/-! ### 2. Single-Letter Functionals `ell θ` and Shift Law -/

/-- Single-letter evaluation functional `ℓ_θ` (`Definition 3.0(1)`). -/
@[expose] def ell (θ : Fin (m + 1) → K) : FreeAlg K m →ₗ[K] K :=
  evalFunc fun w =>
    match FreeMonoid.toList w with
    | [none] => 1
    | [some j] => θ j
    | _ => 0

@[simp] lemma ell_one (θ : Fin (m + 1) → K) : ell θ 1 = 0 := by simp [ell]

lemma ell_inLPlus (θ : Fin (m + 1) → K) : InLPlus (ell θ) := ell_one θ

@[simp] lemma ell_genX (θ : Fin (m + 1) → K) : ell θ (genX K m) = 1 := by
  simp [ell, genX]

@[simp] lemma ell_genTau (θ : Fin (m + 1) → K) (j : Fin (m + 1)) :
    ell θ (genTau K j) = θ j := by
  simp [ell, genTau]

lemma ell_of_wordLen_ne_one (θ : Fin (m + 1) → K) {w : Word m} (hw : wordLen w ≠ 1) :
    ell θ (MonoidAlgebra.of K (Word m) w) = 0 := by
  rw [ell, evalFunc_of]
  rcases hL : FreeMonoid.toList w with _ | ⟨s, _ | ⟨s', rest⟩⟩
  · rfl
  · exact absurd (by simp [wordLen, hL]) hw
  · cases s <;> rfl

lemma ell_eq_zero_of_inAugPow_two (θ : Fin (m + 1) → K) {Q : FreeAlg K m}
    (hQ : InAugPow 2 Q) : ell θ Q = 0 :=
  linearFunc_eq_zero_of_support fun _ hu =>
    ell_of_wordLen_ne_one θ (Nat.ne_of_gt (mem_support_wordLen_ge hQ hu))

/-- Exact Shift Law (`Definition 3.0(1)`): `ℓ_θ ∘ Σ_ψ = ℓ_{θ + ψ}`. -/
@[simp] theorem ell_comp_sigmaAut (θ ψ : Fin (m + 1) → K) :
    pullFunc (ell θ) (sigmaAut ψ).hom = ell (θ + ψ) := by
  refine linearFunc_ext fun w => ?_
  rcases hL : FreeMonoid.toList w with _ | ⟨s, _ | ⟨s', rest⟩⟩
  · have hw : w = 1 := FreeMonoid.ext_iff.mpr (by simpa using hL)
    rw [hw, map_one, pullFunc_apply, map_one, ell_one, ell_one]
  · have hw : w = FreeMonoid.of s := FreeMonoid.ext_iff.mpr (by simpa using hL)
    subst hw
    cases s with
    | none =>
      rw [← genX]
      simp [sigmaAut]
    | some j =>
      rw [← genTau]
      simp [sigmaAut]
  · have hw2 : 2 ≤ wordLen w := by simp [wordLen, hL]
    have hsig2 : InAugPow 2 ((sigmaAut ψ).hom (MonoidAlgebra.of K (Word m) w)) :=
      inAugPow_mono hw2 (algHom_word_inAugPow (by simp [sigmaAut, inAugPow_genX])
        (sigmaAut_inAugPow_one ψ) w)
    rw [pullFunc_apply, ell_eq_zero_of_inAugPow_two θ hsig2,
      ell_of_wordLen_ne_one (θ + ψ) (by omega)]

/-- Shift-invariance of single-letter differences: `(ℓ_c - ℓ_0) ∘ Σ_ψ = ℓ_c - ℓ_0`. -/
lemma ell_sub_ell_zero_comp_sigmaAut (c ψ : Fin (m + 1) → K) :
    pullFunc (ell c - ell 0) (sigmaAut ψ).hom = ell c - ell 0 := by
  have hsub : pullFunc (ell c - ell 0) (sigmaAut ψ).hom = ell (c + ψ) - ell ψ :=
    LinearMap.ext fun P => by
      simp [pullFunc_apply, ← pullFunc_apply (ell c), ← pullFunc_apply (ell 0)]
  rw [hsub]
  refine linearFunc_ext fun w => ?_
  simp only [LinearMap.sub_apply, ell, evalFunc_of]
  rcases FreeMonoid.toList w with _ | ⟨s, _ | ⟨_, _⟩⟩
  · simp
  · cases s <;> simp
  · cases s <;> simp

/-! ### 3. Concatenation Tensor `ctensor` and Full Convolution `ctensorFull` -/

/-- Inhomogeneous concatenation tensor product `Φ ⊗ Ψ` (`Definition 3.0(2)`). -/
@[expose] def ctensor (Φ Ψ : FreeAlg K m →ₗ[K] K) : FreeAlg K m →ₗ[K] K :=
  evalFunc fun w =>
    let L := FreeMonoid.toList w
    ∑ t ∈ Finset.Ico 1 L.length,
      Φ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (L.take t))) *
        Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (L.drop t)))

/-- Defining evaluation formula for `ctensor Φ Ψ` on basis words `w`. -/
lemma ctensor_of (Φ Ψ : FreeAlg K m →ₗ[K] K) (w : Word m) :
    ctensor Φ Ψ (MonoidAlgebra.of K (Word m) w) =
      let L := FreeMonoid.toList w
      ∑ t ∈ Finset.Ico 1 L.length,
        Φ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (L.take t))) *
          Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (L.drop t))) :=
  evalFunc_of _ w

/-- Full coalgebra convolution summing over `0 ≤ t ≤ |w|` (coincides with `ctensor` on `ℒ_+`). -/
@[expose] def ctensorFull (Φ Ψ : FreeAlg K m →ₗ[K] K) : FreeAlg K m →ₗ[K] K :=
  evalFunc fun w =>
    let L := FreeMonoid.toList w
    ∑ t ∈ Finset.range (L.length + 1),
      Φ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (L.take t))) *
        Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.ofList (L.drop t)))

@[simp] lemma ctensor_one (Φ Ψ : FreeAlg K m →ₗ[K] K) : ctensor Φ Ψ 1 = 0 := by simp [ctensor]

lemma ctensor_inLPlus (Φ Ψ : FreeAlg K m →ₗ[K] K) : InLPlus (ctensor Φ Ψ) := ctensor_one Φ Ψ

@[simp] lemma ctensorFull_one (Φ Ψ : FreeAlg K m →ₗ[K] K) :
    ctensorFull Φ Ψ 1 = Φ 1 * Ψ 1 := by
  simp [ctensorFull, ← MonoidAlgebra.one_def]

private lemma ctensorFull_word_eq_ctensor_add_boundary (Φ Ψ : FreeAlg K m →ₗ[K] K)
    {w : Word m} (hw : 1 ≤ wordLen w) :
    ctensorFull Φ Ψ (MonoidAlgebra.of K (Word m) w) =
      ctensor Φ Ψ (MonoidAlgebra.of K (Word m) w) +
        Φ 1 * Ψ (MonoidAlgebra.of K (Word m) w) +
        Φ (MonoidAlgebra.of K (Word m) w) * Ψ 1 := by
  simp only [ctensorFull, ctensor, evalFunc_of]
  set L := FreeMonoid.toList w
  obtain ⟨d, hd⟩ : ∃ d, L.length = d + 1 := ⟨L.length - 1, (Nat.sub_add_cancel hw).symm⟩
  rw [Finset.sum_range_succ, List.drop_length, List.take_length, FreeMonoid.ofList_nil,
    FreeMonoid.ofList_toList, hd, Finset.sum_range_succ', List.take_zero, List.drop_zero,
    FreeMonoid.ofList_nil, FreeMonoid.ofList_toList, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, add_comm 1]
  rfl

lemma ctensor_eq_ctensorFull {Φ Ψ : FreeAlg K m →ₗ[K] K}
    (hΦ : InLPlus Φ) (hΨ : InLPlus Ψ) : ctensor Φ Ψ = ctensorFull Φ Ψ := by
  refine linearFunc_ext fun w => ?_
  rcases Nat.eq_zero_or_pos (wordLen w) with h0 | hpos
  · rw [wordLen_eq_zero_iff.mp h0]
    change ctensor Φ Ψ 1 = ctensorFull Φ Ψ 1
    rw [ctensor_one, ctensorFull_one, hΦ, zero_mul]
  · rw [ctensorFull_word_eq_ctensor_add_boundary Φ Ψ hpos, hΦ, hΨ, zero_mul, mul_zero,
      add_zero, add_zero]

lemma ctensorFull_cons (Φ Ψ : FreeAlg K m →ₗ[K] K) (s : Sym m) (ws : Word m) :
    ctensorFull Φ Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s * ws)) =
      Φ 1 * Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s * ws)) +
      ctensorFull (leftMulFunc Φ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s))) Ψ
        (MonoidAlgebra.of K (Word m) ws) := by
  simp only [ctensorFull, evalFunc_of, FreeMonoid.toList_of_mul]
  rw [List.length_cons, Finset.sum_range_succ', List.take_zero, List.drop_zero,
    FreeMonoid.ofList_nil, FreeMonoid.ofList_cons, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [List.take_succ_cons, List.drop_succ_cons, FreeMonoid.ofList_cons, map_mul,
    leftMulFunc_apply]

private lemma leftMulFunc_ctensorFull (Φ Ψ : FreeAlg K m →ₗ[K] K) (s : Sym m) :
    leftMulFunc (ctensorFull Φ Ψ) (MonoidAlgebra.of K (Word m) (FreeMonoid.of s)) =
      (Φ 1) • leftMulFunc Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s)) +
      ctensorFull (leftMulFunc Φ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s))) Ψ := by
  refine linearFunc_ext fun ws => ?_
  simp only [leftMulFunc_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    ← map_mul, ctensorFull_cons]

private lemma ctensorFull_of_mul (Φ Ψ : FreeAlg K m →ₗ[K] K) (s : Sym m) (Q : FreeAlg K m) :
    ctensorFull Φ Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s) * Q) =
      Φ 1 * Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s) * Q) +
      ctensorFull (leftMulFunc Φ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s))) Ψ Q :=
  DFunLike.congr_fun (leftMulFunc_ctensorFull Φ Ψ s) Q

lemma ctensorFull_add_left (Φ₁ Φ₂ Ψ : FreeAlg K m →ₗ[K] K) :
    ctensorFull (Φ₁ + Φ₂) Ψ = ctensorFull Φ₁ Ψ + ctensorFull Φ₂ Ψ := by
  refine linearFunc_ext fun w => ?_
  simp [ctensorFull, add_mul, Finset.sum_add_distrib]

lemma ctensorFull_smul_left (c : K) (Φ Ψ : FreeAlg K m →ₗ[K] K) :
    ctensorFull (c • Φ) Ψ = c • ctensorFull Φ Ψ := by
  refine linearFunc_ext fun w => ?_
  simp only [ctensorFull, LinearMap.smul_apply, evalFunc_of, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => by ring

private lemma ctensorFull_assoc (Φ₁ Φ₂ Φ₃ : FreeAlg K m →ₗ[K] K) :
    ctensorFull (ctensorFull Φ₁ Φ₂) Φ₃ = ctensorFull Φ₁ (ctensorFull Φ₂ Φ₃) := by
  refine linearFunc_ext fun w => ?_
  induction w using FreeMonoid.mulRecOn generalizing Φ₁ with
  | one =>
    change ctensorFull (ctensorFull Φ₁ Φ₂) Φ₃ 1 = ctensorFull Φ₁ (ctensorFull Φ₂ Φ₃) 1
    simp [mul_assoc]
  | of_mul s ws ih =>
    rw [ctensorFull_cons, ctensorFull_cons, ctensorFull_cons, leftMulFunc_ctensorFull,
      ctensorFull_add_left, ctensorFull_smul_left]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ctensorFull_one]
    rw [ih (leftMulFunc Φ₁ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s)))]
    ring

/-- Associativity of `ctensor` on `ℒ_+` (`Definition 3.0(2)`). -/
theorem ctensor_assoc {Φ₁ Φ₂ Φ₃ : FreeAlg K m →ₗ[K] K}
    (h₁ : InLPlus Φ₁) (h₂ : InLPlus Φ₂) (h₃ : InLPlus Φ₃) :
    ctensor (ctensor Φ₁ Φ₂) Φ₃ = ctensor Φ₁ (ctensor Φ₂ Φ₃) := by
  rw [ctensor_eq_ctensorFull (ctensor_inLPlus _ _) h₃, ctensor_eq_ctensorFull h₁ h₂,
    ctensor_eq_ctensorFull h₁ (ctensor_inLPlus _ _), ctensor_eq_ctensorFull h₂ h₃]
  exact ctensorFull_assoc Φ₁ Φ₂ Φ₃

/-! ### 4. Single-Letter Factorizations and Distributivity of `sigmaAut` -/

/-- Left-factorization `(ℓ_θ ⊗ Ψ)(a * Q) = ℓ_θ(a) * Ψ(Q)` for single-letter `a`, `Ψ ∈ ℒ_+`. -/
lemma ctensor_ell_of_mul (θ : Fin (m + 1) → K) {Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ)
    (s : Sym m) (Q : FreeAlg K m) :
    ctensor (ell θ) Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s) * Q) =
      ell θ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s)) * Ψ Q := by
  have heq : leftMulFunc (ctensor (ell θ) Ψ) (MonoidAlgebra.of K (Word m) (FreeMonoid.of s)) =
      ell θ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s)) • Ψ := by
    refine linearFunc_ext fun ws => ?_
    simp only [leftMulFunc_apply, LinearMap.smul_apply, smul_eq_mul, ← map_mul]
    rw [ctensor_eq_ctensorFull (ell_inLPlus θ) hΨ, ctensorFull_cons, ell_one, zero_mul, zero_add]
    cases ws using FreeMonoid.mulCasesOn with
    | one => rw [map_one, ctensorFull_one, hΨ, mul_zero, mul_zero]
    | of_mul s' rest =>
      simp only [ctensorFull, evalFunc_of]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro t _ ht0
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht0
        simp only [leftMulFunc_apply, ← map_mul]
        rw [ell_of_wordLen_ne_one θ (by simp [wordLen]), zero_mul]
      · exact fun h0 => (h0 (Finset.mem_range.mpr (Nat.succ_pos _))).elim
  exact DFunLike.congr_fun heq Q

lemma ctensor_ell_genX_mul (θ : Fin (m + 1) → K) {Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ)
    (Q : FreeAlg K m) :
    ctensor (ell θ) Ψ (genX K m * Q) = Ψ Q := by
  have h := ctensor_ell_of_mul θ hΨ none Q
  rw [← genX, ell_genX, one_mul] at h
  exact h

lemma ctensor_ell_lin_mul (θ : Fin (m + 1) → K) {Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ)
    (j : Fin (m + 1)) (c : K) (Q : FreeAlg K m) :
    ctensor (ell θ) Ψ ((genTau K j + c • genX K m) * Q) =
      (θ j + c) * Ψ Q := by
  rw [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul,
    ctensor_ell_genX_mul θ hΨ Q]
  have h1 := ctensor_ell_of_mul θ hΨ (some j) Q
  rw [← genTau, ell_genTau] at h1
  rw [h1]
  ring

/-- Right-factorization `(Φ ⊗ ℓ_θ)(P * a) = Φ(P) * ℓ_θ(a)` for `Φ ∈ ℒ_+`, single-letter `a`. -/
lemma ctensor_mul_ell_of {Φ : FreeAlg K m →ₗ[K] K} (hΦ : InLPlus Φ) (θ : Fin (m + 1) → K)
    (P : FreeAlg K m) (s : Sym m) :
    ctensor Φ (ell θ) (P * MonoidAlgebra.of K (Word m) (FreeMonoid.of s)) =
      Φ P * ell θ (MonoidAlgebra.of K (Word m) (FreeMonoid.of s)) := by
  let os := MonoidAlgebra.of K (Word m) (FreeMonoid.of s)
  have heq : (ctensor Φ (ell θ)).comp (LinearMap.mulRight K os) = ell θ os • Φ := by
    refine linearFunc_ext fun w => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply, smul_eq_mul,
      os, ← map_mul, ctensor, evalFunc_of]
    set L := FreeMonoid.toList w
    have hLw : FreeMonoid.toList (w * FreeMonoid.of s) = L ++ [s] := rfl
    rw [hLw, List.length_append, List.length_singleton]
    rcases Nat.eq_zero_or_pos L.length with h0 | hpos
    · have hw : w = 1 := FreeMonoid.ext_iff.mpr (List.length_eq_zero_iff.mp h0)
      subst hw
      rw [h0, zero_add, Finset.Ico_self, Finset.sum_empty, map_one, hΦ, mul_zero]
    · rw [Finset.sum_eq_single L.length]
      · rw [List.take_left, List.drop_left, FreeMonoid.ofList_toList, FreeMonoid.ofList_singleton,
          mul_comm]
      · intro t ht hne
        rw [Finset.mem_Ico] at ht
        have hlen : wordLen (FreeMonoid.ofList ((L ++ [s]).drop t)) ≠ 1 := by
          simp only [wordLen, List.length_drop, List.length_append, List.length_singleton]
          omega
        rw [ell_of_wordLen_ne_one θ hlen, mul_zero]
      · exact fun hnot => (hnot (Finset.mem_Ico.mpr ⟨hpos, Nat.lt_succ_self _⟩)).elim
  have hp := DFunLike.congr_fun heq P
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.smul_apply,
    smul_eq_mul, os] at hp
  rw [hp, mul_comm]

lemma ctensor_mul_ell_lin {Φ : FreeAlg K m →ₗ[K] K} (hΦ : InLPlus Φ) (θ : Fin (m + 1) → K)
    (P : FreeAlg K m) (j : Fin (m + 1)) (c : K) :
    ctensor Φ (ell θ) (P * (genTau K j + c • genX K m)) =
      Φ P * (θ j + c) := by
  rw [mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul]
  have h1 := ctensor_mul_ell_of hΦ θ P (some j)
  have h2 := ctensor_mul_ell_of hΦ θ P none
  rw [← genTau, ell_genTau] at h1
  rw [← genX, ell_genX, mul_one] at h2
  rw [h1, h2]
  ring

private lemma ctensorFull_comp_sigmaAut (Φ Ψ : FreeAlg K m →ₗ[K] K) (ψ : Fin (m + 1) → K) :
    pullFunc (ctensorFull Φ Ψ) (sigmaAut ψ).hom =
      ctensorFull (pullFunc Φ (sigmaAut ψ).hom) (pullFunc Ψ (sigmaAut ψ).hom) := by
  refine linearFunc_ext fun w => ?_
  induction w using FreeMonoid.mulRecOn generalizing Φ with
  | one =>
    rw [pullFunc_apply, map_one, map_one, ctensorFull_one, ctensorFull_one]
    simp
  | of_mul s ws ih =>
    rw [ctensorFull_cons, pullFunc_apply, map_mul, map_mul]
    let Q := (sigmaAut ψ).hom (MonoidAlgebra.of K (Word m) ws)
    cases s with
    | none =>
      have hcomm : pullFunc (leftMulFunc Φ (genX K m)) (sigmaAut ψ).hom =
          leftMulFunc (pullFunc Φ (sigmaAut ψ).hom) (genX K m) :=
        LinearMap.ext fun _ => by simp [map_mul, (sigmaAut ψ).hom_X]
      have hih := ih (leftMulFunc Φ (genX K m))
      rw [pullFunc_apply, hcomm] at hih
      rw [← genX, (sigmaAut ψ).hom_X]
      change ctensorFull Φ Ψ (MonoidAlgebra.of K (Word m) (FreeMonoid.of none) * Q) = _
      rw [ctensorFull_of_mul (s := none), ← genX]
      simp only [Q, hih, pullFunc_apply, map_one, map_mul, (sigmaAut ψ).hom_X]
    | some j =>
      have htau : (sigmaAut ψ).hom (genTau K j) * Q =
          genTau K j * Q + (ψ j) • (genX K m * Q) := by
        simp [sigmaAut, add_mul]
      have hcomm : pullFunc (leftMulFunc Φ (genTau K j)) (sigmaAut ψ).hom +
          (ψ j) • pullFunc (leftMulFunc Φ (genX K m)) (sigmaAut ψ).hom =
          leftMulFunc (pullFunc Φ (sigmaAut ψ).hom) (genTau K j) :=
        LinearMap.ext fun _ => by simp [sigmaAut, add_mul, map_mul, map_add, map_smul]
      have hihT := ih (leftMulFunc Φ (genTau K j))
      have hihX := ih (leftMulFunc Φ (genX K m))
      rw [pullFunc_apply] at hihT hihX
      rw [← genTau]
      change ctensorFull Φ Ψ ((sigmaAut ψ).hom (genTau K j) * Q) = _
      rw [htau, map_add, map_smul, genTau, genX, ctensorFull_of_mul (s := some j),
        ctensorFull_of_mul (s := none), ← genTau, ← genX]
      change (Φ 1 * Ψ (genTau K j * Q) + ctensorFull (leftMulFunc Φ (genTau K j)) Ψ Q) +
          (ψ j) • (Φ 1 * Ψ (genX K m * Q) + ctensorFull (leftMulFunc Φ (genX K m)) Ψ Q) = _
      rw [show Q = (sigmaAut ψ).hom (MonoidAlgebra.of K (Word m) ws) from rfl, hihT, hihX,
        ← hcomm, ctensorFull_add_left, ctensorFull_smul_left]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, pullFunc_apply, map_one,
        map_mul,
        show (sigmaAut ψ).hom (genTau K j) * (sigmaAut ψ).hom (MonoidAlgebra.of K (Word m) ws) =
          genTau K j * Q + (ψ j) • (genX K m * Q) from htau, map_add, map_smul]
      ring

private lemma ctensorFull_eq_ctensor_add_boundary_of_aug1 (Φ Ψ : FreeAlg K m →ₗ[K] K)
    {P : FreeAlg K m} (hP : InAugPow 1 P) :
    ctensorFull Φ Ψ P = ctensor Φ Ψ P + Φ 1 * Ψ P + Φ P * Ψ 1 := by
  have hD : (ctensorFull Φ Ψ - ctensor Φ Ψ - (Φ 1) • Ψ - (Ψ 1) • Φ) P = 0 :=
    linearFunc_eq_zero_of_support fun w hw => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        ctensorFull_word_eq_ctensor_add_boundary Φ Ψ (mem_support_wordLen_ge hP hw)]
      ring
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hD
  rw [← sub_eq_zero, ← hD]
  ring

/-- Distributivity of `Σ_ψ` over `ctensor` (`Definition 3.0(2)`):
    `(Φ ⊗ Ψ) ∘ Σ_ψ = (Φ ∘ Σ_ψ) ⊗ (Ψ ∘ Σ_ψ)`. -/
theorem ctensor_comp_sigmaAut (Φ Ψ : FreeAlg K m →ₗ[K] K) (ψ : Fin (m + 1) → K) :
    pullFunc (ctensor Φ Ψ) (sigmaAut ψ).hom =
      ctensor (pullFunc Φ (sigmaAut ψ).hom) (pullFunc Ψ (sigmaAut ψ).hom) := by
  refine linearFunc_ext fun w => ?_
  cases w using FreeMonoid.mulCasesOn with
  | one => rw [pullFunc_apply, map_one, map_one, ctensor_one, ctensor_one]
  | of_mul s ws =>
    have hw1 : InAugPow 1 (MonoidAlgebra.of K (Word m) (FreeMonoid.of s * ws)) := by
      rw [MonoidAlgebra.of_apply]
      exact inAugPow_single (by simp [wordLen_mul, wordLen_of])
    have hsig1 := algHom_preserves_inAugPow (by simp [sigmaAut, inAugPow_genX])
      (sigmaAut_inAugPow_one ψ) hw1
    have hfull := DFunLike.congr_fun (ctensorFull_comp_sigmaAut Φ Ψ ψ)
      (MonoidAlgebra.of K (Word m) (FreeMonoid.of s * ws))
    rw [pullFunc_apply, ctensorFull_eq_ctensor_add_boundary_of_aug1 Φ Ψ hsig1,
      ctensorFull_eq_ctensor_add_boundary_of_aug1 _ _ hw1] at hfull
    simp only [pullFunc_apply, map_one] at hfull ⊢
    exact add_right_cancel (add_right_cancel hfull)

/-! ### 5. Augmentation Vanishing and Iterated Left Tensor Powers -/

lemma ctensor_ell_vanishes_on_augPow {θ : Fin (m + 1) → K} {Ψ : FreeAlg K m →ₗ[K] K}
    (hΨ0 : InLPlus Ψ) {q : ℕ} (hΨ : ∀ P : FreeAlg K m, InAugPow q P → Ψ P = 0)
    {P : FreeAlg K m} (hP : InAugPow (q + 1) P) :
    ctensor (ell θ) Ψ P = 0 := by
  refine linearFunc_eq_zero_of_support fun w hw => ?_
  have hwq := mem_support_wordLen_ge hP hw
  cases w using FreeMonoid.mulCasesOn with
  | one => simp at hwq
  | of_mul s ws =>
    rw [wordLen_mul, wordLen_of] at hwq
    rw [map_mul, ctensor_ell_of_mul θ hΨ0 s,
      hΨ _ ((MonoidAlgebra.of_apply K (Word m) ws).symm ▸ inAugPow_single (by omega)), mul_zero]

lemma ctensor_ell0_left_annihilates_pureTau {Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ)
    {h : FreeAlg K m} (hPure : IsPureTau h) :
    ctensor (ell 0) Ψ h = 0 := by
  refine linearFunc_eq_zero_of_support fun w hw => ?_
  have hnw := hPure w hw
  cases w using FreeMonoid.mulCasesOn with
  | one => rw [map_one, ctensor_one]
  | of_mul s ws =>
    rw [FreeMonoid.toList_of_mul, List.mem_cons, not_or] at hnw
    cases s with
    | none => exact (hnw.1 rfl).elim
    | some j =>
      rw [map_mul, ctensor_ell_of_mul 0 hΨ (some j), ← genTau]
      simp

lemma ctensor_ell0_right_annihilates_pureTau {Φ : FreeAlg K m →ₗ[K] K} (hΦ : InLPlus Φ)
    {h : FreeAlg K m} (hPure : IsPureTau h) :
    ctensor Φ (ell 0) h = 0 := by
  refine linearFunc_eq_zero_of_support fun w hw => ?_
  rcases Nat.eq_zero_or_pos (wordLen w) with h0 | hpos
  · rw [wordLen_eq_zero_iff.mp h0, map_one, ctensor_one]
  · obtain ⟨ws, s, rfl⟩ := word_snoc_of_pos hpos
    have hnw := hPure _ hw
    rw [FreeMonoid.toList_mul, List.mem_append, not_or] at hnw
    cases s with
    | none => exact (hnw.2 (by simp)).elim
    | some j =>
      rw [map_mul, ctensor_mul_ell_of hΦ 0 _ (some j), ← genTau]
      simp

/-- Iterated left tensor power `Φ^{⊗ n} ⊗ Ψ` (`n = 0` returns `Ψ`). -/
@[expose] def tensorLeftPow (Φ : FreeAlg K m →ₗ[K] K) :
    ℕ → (FreeAlg K m →ₗ[K] K) → (FreeAlg K m →ₗ[K] K)
  | 0, Ψ => Ψ
  | n + 1, Ψ => ctensor Φ (tensorLeftPow Φ n Ψ)

lemma tensorLeftPow_inLPlus {Φ Ψ : FreeAlg K m →ₗ[K] K} (hΨ : InLPlus Ψ) :
    ∀ n : ℕ, InLPlus (tensorLeftPow Φ n Ψ)
  | 0 => hΨ
  | _ + 1 => ctensor_inLPlus _ _

lemma tensorLeftPow_vanishes_on_augPow (θ : Fin (m + 1) → K) {Ψ : FreeAlg K m →ₗ[K] K}
    (hΨ0 : InLPlus Ψ) {q : ℕ} (hΨ : ∀ P : FreeAlg K m, InAugPow q P → Ψ P = 0) :
    ∀ (n : ℕ) {P : FreeAlg K m}, InAugPow (n + q) P → tensorLeftPow (ell θ) n Ψ P = 0
  | 0, _, hP => hΨ _ (by simpa using hP)
  | n + 1, _, hP =>
    ctensor_ell_vanishes_on_augPow (tensorLeftPow_inLPlus hΨ0 n)
      (fun _ hQ => tensorLeftPow_vanishes_on_augPow θ hΨ0 hΨ n hQ)
      ((show (n + 1) + q = (n + q) + 1 by omega) ▸ hP)

lemma tensorLeftPow_genX_pow (θ : Fin (m + 1) → K) {Ψ : FreeAlg K m →ₗ[K] K}
    (hΨ0 : InLPlus Ψ) :
    ∀ (n d : ℕ), tensorLeftPow (ell θ) n Ψ ((genX K m) ^ (n + d)) = Ψ ((genX K m) ^ d)
  | 0, d => by simp [tensorLeftPow]
  | n + 1, d => by
    rw [Nat.succ_add, pow_succ', tensorLeftPow,
      ctensor_ell_genX_mul θ (tensorLeftPow_inLPlus hΨ0 n)]
    exact tensorLeftPow_genX_pow θ hΨ0 n d

lemma tensorLeftPow_comp_sigmaAut (Φ : FreeAlg K m →ₗ[K] K) (ψ : Fin (m + 1) → K)
    (Ψ : FreeAlg K m →ₗ[K] K) :
    ∀ n : ℕ, pullFunc (tensorLeftPow Φ n Ψ) (sigmaAut ψ).hom =
      tensorLeftPow (pullFunc Φ (sigmaAut ψ).hom) n (pullFunc Ψ (sigmaAut ψ).hom)
  | 0 => rfl
  | n + 1 => by
    rw [tensorLeftPow, ctensor_comp_sigmaAut, tensorLeftPow_comp_sigmaAut Φ ψ Ψ n]
    rfl

lemma ctensor_tensorLeftPow_ell0_reassoc {A Ψ : FreeAlg K m →ₗ[K] K}
    (hA : InLPlus A) (hΨ : InLPlus Ψ) :
    ∀ n : ℕ, ∃ Φ_pre : FreeAlg K m →ₗ[K] K, InLPlus Φ_pre ∧
      ctensor A (tensorLeftPow (ell 0) (n + 1) Ψ) = ctensor Φ_pre (ctensor (ell 0) Ψ)
  | 0 => ⟨A, hA, rfl⟩
  | n + 1 => by
    rw [tensorLeftPow, ← ctensor_assoc hA (ell_inLPlus 0) (tensorLeftPow_inLPlus hΨ (n + 1))]
    exact ctensor_tensorLeftPow_ell0_reassoc (ctensor_inLPlus A (ell 0)) hΨ n

lemma tensorLeftPow_reassoc_right {θ : Fin (m + 1) → K} {Ψ : FreeAlg K m →ₗ[K] K}
    (hΨ : InLPlus Ψ) :
    ∀ n : ℕ, ∃ Φ : FreeAlg K m →ₗ[K] K, InLPlus Φ ∧
      tensorLeftPow (ell θ) (n + 1) Ψ = ctensor Φ Ψ
  | 0 => ⟨ell θ, ell_inLPlus θ, rfl⟩
  | n + 1 => by
    obtain ⟨Φ, hΦ, heq⟩ := tensorLeftPow_reassoc_right hΨ n
    refine ⟨ctensor (ell θ) Φ, ctensor_inLPlus _ _, ?_⟩
    rw [tensorLeftPow, heq, ← ctensor_assoc (ell_inLPlus θ) hΦ hΨ]

end ConcatenationTensorCalculus
end Cslib.Catalytic.NoncommPowering

end
