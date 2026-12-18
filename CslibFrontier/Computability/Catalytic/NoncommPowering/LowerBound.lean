/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.NoncommPowering.ModAugLowerBound

/-!
# Section 4b: All-`C` Lower Bound `Thm 34.3` & Finite-Dimensional Matrix Obstruction `Cor 34.4`

Umbrella module re-exporting `ModAugLowerBound` (including `thm_1_1_1_base_case_k1` and
`no_clean_pow_modAug`), and proving unconditionally (`0` custom axioms) over every nontrivial
commutative ring `K`:
1. `thm_34_3_allC_lower_bound`: for every `k ≥ 2`, `m ≥ 0`, and `C ≤ k`, no `C`-call clean
   register program computes `X^k`.
2. Superdiagonal word-extractor matrices (`superdiagMat`, `superdiag_eval_word`) and
   `upperTri_zero_implies_inAugPow`: vanishing on all `(k + 1) × (k + 1)` upper-triangular
   matrices forces membership in `𝔪^{k+1}`.
3. `cor_34_4_upper_tri_matrix_obstruction` and `cor_34_4_matrix_obstruction`: for every `k ≥ 2`
   and `C ≤ k`, no `C`-call register program computes `x^k` cleanly on `(k + 1) × (k + 1)`
   upper-triangular (nor full) matrices over `K`.

In all of these the update polynomials have coefficients in `K` (`RegProg K m`). On matrices this
excludes updates with matrix coefficients, which can read single entries of a register.
-/

public section

noncomputable section
open scoped BigOperators

namespace Cslib.Catalytic.NoncommPowering

section MainLowerBounds
variable {K : Type*} [CommRing K] {m : ℕ}

/-- **`Theorem 34.3` (All-`C`, All-Characteristic Lower Bound `C*_K(k) ≥ k + 1`):**
    Over every nontrivial commutative ring `K` (in particular every field `F` of arbitrary
    characteristic `p ≥ 0`), for every `k ≥ 2`, every `m ≥ 0`, and every `C ≤ k`, no `C`-call
    clean register program (active or passive, any finite shear degree) computes `X^k`. -/
theorem thm_34_3_allC_lower_bound {K : Type*} [CommRing K] [Nontrivial K]
    {m : ℕ} {P : RegProg K m} {k : ℕ} (hk : 2 ≤ k) (hCk : P.numCalls ≤ k) :
    ¬ CleanlyComputesPowFree P k := by
  intro hClean
  refine no_clean_pow_modAug hk hCk fun j => ?_
  rw [← evalProgFree_eq_progAut]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · rw [hClean.1, outAut_hom_genTau_zero]
    exact modAugEq_refl (k + 1) _
  · rw [hClean.2 i, outAut_hom_genTau_of_ne k (Fin.succ_ne_zero i)]
    exact modAugEq_refl (k + 1) _

/-! ### `Corollary 34.4`: Finite-Dimensional `(k + 1) × (k + 1)` Matrix-Algebra Obstruction -/

/-- Superdiagonal word-extractor matrix `M_sym L c ∈ Matrix (Fin (k + 1)) (Fin (k + 1)) K`. -/
private def superdiagMat (k : ℕ) (L : List (Sym m)) (c : Sym m) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
  Matrix.of fun a b =>
    if ha : a.val < L.length then
      if b.val = a.val + 1 ∧ L[a.val]'ha = c then 1 else 0
    else 0

private lemma superdiagMat_isUpperTriangular (k : ℕ) (L : List (Sym m)) (c : Sym m) :
    (superdiagMat (K := K) k L c).IsUpperTriangular := by
  intro a b hba
  simp only [superdiagMat, Matrix.of_apply]
  have hlt : b.val < a.val := hba
  split_ifs with ha hcond
  · omega
  · rfl
  · rfl

/-- Exact entry evaluation of any monomial `u` on the superdiagonal word-extractor tuple
    `(superdiagMat k L none, fun i => superdiagMat k L (some i))`. -/
private lemma superdiag_eval_word (k : ℕ) (L : List (Sym m)) (u : Word m) :
    let x : Matrix (Fin (k + 1)) (Fin (k + 1)) K := superdiagMat k L none
    let tau : Fin (m + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
      fun i => superdiagMat k L (some i)
    ∀ a b : Fin (k + 1),
      (evalFreeInAlg x tau (MonoidAlgebra.of K (Word m) u)) a b =
        if b.val = a.val + wordLen u ∧ (L.drop a.val).take (wordLen u) = FreeMonoid.toList u
        then 1 else 0 := by
  intro x tau
  induction u using FreeMonoid.mulRecOn with
  | one =>
    intro a b
    have h1 : evalFreeInAlg x tau (MonoidAlgebra.of K (Word m) 1) = 1 := by rw [map_one, map_one]
    have hab : a = b ↔ b.val = a.val := ⟨fun h => by rw [h], fun h => Fin.ext h.symm⟩
    rw [h1, Matrix.one_apply]
    simp [hab]
  | of_mul s us ih =>
    intro a b
    have hmul : evalFreeInAlg x tau (MonoidAlgebra.of K (Word m) (FreeMonoid.of s * us)) =
        superdiagMat (K := K) k L s * evalFreeInAlg x tau (MonoidAlgebra.of K (Word m) us) := by
      rw [map_mul, map_mul]
      congr 1
      cases s with
      | none => exact evalFreeInAlg_genX x tau
      | some i => exact evalFreeInAlg_genTau x tau i
    rw [hmul, Matrix.mul_apply]
    by_cases hstep : a.val < L.length ∧ a.val + 1 < k + 1
    · let mid0 : Fin (k + 1) := ⟨a.val + 1, hstep.2⟩
      rw [Finset.sum_eq_single mid0]
      · rw [ih mid0 b, wordLen_mul, wordLen_of, Nat.add_comm 1 (wordLen us),
          List.drop_eq_getElem_cons hstep.1, List.take_succ_cons, FreeMonoid.toList_of_mul]
        have h1 : superdiagMat (K := K) k L s a mid0 = if L[a.val]'hstep.1 = s then 1 else 0 := by
          simp [superdiagMat, hstep.1, mid0]
        rw [h1]
        dsimp only [mid0]
        by_cases hsc : L[a.val]'hstep.1 = s
        · have harith : b.val = a.val + 1 + wordLen us ↔ b.val = a.val + (wordLen us + 1) := by
            omega
          simp [hsc, harith]
        · simp [hsc]
      · intro mid _ hne
        have h0 : superdiagMat (K := K) k L s a mid = 0 := by
          simp only [superdiagMat, Matrix.of_apply, hstep.1, ↓reduceDIte]
          exact ite_eq_right_iff.mpr fun hc => (hne (Fin.ext hc.1)).elim
        rw [h0, zero_mul]
      · exact fun hnot => (hnot (Finset.mem_univ mid0)).elim
    · rw [Finset.sum_eq_zero fun mid _ => by
          have h0 : superdiagMat (K := K) k L s a mid = 0 := by
            simp only [superdiagMat, Matrix.of_apply]
            split_ifs with ha hcond <;> [exact (hstep ⟨ha, hcond.1 ▸ mid.isLt⟩).elim; rfl; rfl]
          rw [h0, zero_mul], eq_comm]
      refine ite_eq_right_iff.mpr fun ⟨hb, htake⟩ => ?_
      by_cases ha : a.val < L.length
      · rw [wordLen_mul, wordLen_of] at hb
        exact (hstep ⟨ha, by omega⟩).elim
      · rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt ha), List.take_nil,
          FreeMonoid.toList_of_mul] at htake
        cases htake

private lemma evalFreeInAlg_single_apply {N : ℕ}
    (x : Matrix (Fin N) (Fin N) K) (tau : Fin (m + 1) → Matrix (Fin N) (Fin N) K)
    (u : Word m) (c : K) (a b : Fin N) :
    (evalFreeInAlg x tau (MonoidAlgebra.single u c)) a b =
      c * (evalFreeInAlg x tau (MonoidAlgebra.of K (Word m) u)) a b := by
  have h : evalFreeInAlg x tau (MonoidAlgebra.single u c) =
      c • evalFreeInAlg x tau (MonoidAlgebra.of K (Word m) u) := by
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of, ← Algebra.smul_def, map_smul]
  rw [h, Matrix.smul_apply, smul_eq_mul]

private lemma upperTri_zero_implies_inAugPow {k : ℕ} {Δ : FreeAlg K m}
    (hZero : ∀ (x : Matrix (Fin (k + 1)) (Fin (k + 1)) K)
      (tau : Fin (m + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) K),
      x.IsUpperTriangular → (∀ i, (tau i).IsUpperTriangular) → evalFreeInAlg x tau Δ = 0) :
    InAugPow (k + 1) Δ := by
  classical
  intro w hw
  set L := FreeMonoid.toList w
  set d := wordLen w
  let x : Matrix (Fin (k + 1)) (Fin (k + 1)) K := superdiagMat k L none
  let tau : Fin (m + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
    fun i => superdiagMat k L (some i)
  let a0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  let bd : Fin (k + 1) := ⟨d, hw⟩
  have hentry := congrArg (fun M => M a0 bd)
    (hZero x tau (superdiagMat_isUpperTriangular k L none)
      (fun i => superdiagMat_isUpperTriangular k L (some i)))
  conv_lhs at hentry => rw [← MonoidAlgebra.sum_coeff_single Δ, map_finsuppSum, Finsupp.sum]
  rw [Matrix.sum_apply] at hentry
  have hterm : ∀ u : Word m,
      (evalFreeInAlg x tau (MonoidAlgebra.single u (Δ.coeff u))) a0 bd =
        if u = w then Δ.coeff w else 0 := fun u => by
    rw [evalFreeInAlg_single_apply, superdiag_eval_word k L u a0 bd]
    by_cases huw : u = w
    · subst huw
      have htake : L.take (wordLen u) = FreeMonoid.toList u := List.take_length
      simp [a0, bd, d, htake]
    · simp only [huw, ↓reduceIte]
      have hnot : ¬ (bd.val = a0.val + wordLen u ∧
          (L.drop a0.val).take (wordLen u) = FreeMonoid.toList u) := fun ⟨hlen, htake⟩ => by
        have hlen' : wordLen u = L.length := by simpa [a0, bd, d, wordLen] using hlen.symm
        rw [List.drop_zero, hlen', List.take_length] at htake
        exact huw (FreeMonoid.ext_iff.mpr htake.symm)
      simp [hnot]
  simp_rw [hterm] at hentry
  by_cases hwmem : w ∈ Δ.coeff.support
  · simpa [hwmem] using hentry
  · exact Finsupp.notMem_support_iff.mp hwmem

/-- **`Corollary 34.4` (Upper-Triangular `(k + 1) × (k + 1)` Matrix Obstruction):**
    Over any nontrivial commutative ring `K` (`in particular, every field F, including F_2`),
    for every `k ≥ 2` and `C ≤ k`, no `C`-call register program (active or passive, arbitrary
    `m ≥ 0`, arbitrary degree, with or without scalar constants) computes `x^k` cleanly on
    upper-triangular matrices in `Matrix (Fin (k + 1)) (Fin (k + 1)) K`. The update polynomials
    have coefficients in `K`; matrix coefficients are not covered. -/
theorem cor_34_4_upper_tri_matrix_obstruction {K : Type*} [CommRing K] [Nontrivial K]
    {m : ℕ} {P : RegProg K m} {k : ℕ} (hk : 2 ≤ k) (hCk : P.numCalls ≤ k) :
    ¬ CleanlyComputesPowUpperTri P (k + 1) k := by
  intro hUT
  refine no_clean_pow_modAug hk hCk fun j => ?_
  refine upperTri_zero_implies_inAugPow fun x tau hx htau => ?_
  rw [map_sub, sub_eq_zero, ← evalProgInAlg_apply_eq]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · rw [(hUT x tau hx htau).1, outAut_hom_genTau_zero]
    simp
  · rw [(hUT x tau hx htau).2 i, outAut_hom_genTau_of_ne k (Fin.succ_ne_zero i)]
    simp

/-- **`Corollary 34.4` (Full `Matrix (Fin (k + 1)) (Fin (k + 1)) K` Obstruction):** the same bound,
    again for update polynomials with coefficients in `K`, on all matrices. -/
theorem cor_34_4_matrix_obstruction {K : Type*} [CommRing K] [Nontrivial K]
    {m : ℕ} {P : RegProg K m} {k : ℕ} (hk : 2 ≤ k) (hCk : P.numCalls ≤ k) :
    ¬ CleanlyComputesPowInAlg (Matrix (Fin (k + 1)) (Fin (k + 1)) K) P k := by
  intro hAll
  exact cor_34_4_upper_tri_matrix_obstruction hk hCk fun x tau _ _ => hAll x tau

end MainLowerBounds
end Cslib.Catalytic.NoncommPowering

end
