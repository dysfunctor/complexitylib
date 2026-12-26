/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.NoncommPowering.GrayCode
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Nat.Log
public import Mathlib.RingTheory.AdjoinRoot
import CslibFrontier.Computability.Catalytic.NoncommPowering.MonicPolyCRT
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Int

/-!
# Section 5a: Adjugate Bézout Inversion, Two-Modulus CRT, & Modular Lagrange Identity

Proves from first principles (`0` custom axioms) all commutative-algebraic and number-theoretic
building blocks for `Theorem 34.5` (decoupled from the non-commutative lower-bound stack):
1. Re-exports the Binary Reflected Gray Code from `GrayCode`.
2. Multiplication-matrix algebra (`mulMat`, `mulMat_mul`, `mulMat_one`, `mulMat_congr_mk`),
   division-free adjugate Bézout inversion via `Matrix.mul_adjugate`, and modular Lagrange
   interpolation over `ℤ[X]`, packaged into `exists_two_modulus_sylvester_crt` (with bit-polynomial
   encoding `bitPoly` and quotient bridge `modByMonic_eq_iff_mk_eq`).
-/

public section

noncomputable section
open scoped BigOperators
open Polynomial

namespace Cslib.Catalytic.NoncommPowering

/-! ### 1. Division-Free Adjugate Bézout Inversion Modulo Monic `Φ` -/

/-- Multiplication-by-`δ` matrix mod monic degree-`d` `Φ` in the power basis `1, …, X^{d-1}`. -/
private def mulMat {R : Type*} [CommRing R] (Φ δ : R[X]) (d : ℕ) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun i j => ((δ * X ^ j.val) %ₘ Φ).coeff i.val

/-- Quotient-ring congruence bridge: `P %ₘ Φ = Q %ₘ Φ` iff `P` and `Q` agree in `AdjoinRoot Φ`. -/
lemma modByMonic_eq_iff_mk_eq {R : Type*} [CommRing R] {Φ P Q : R[X]} (hΦ : Φ.Monic) :
    P %ₘ Φ = Q %ₘ Φ ↔ AdjoinRoot.mk Φ P = AdjoinRoot.mk Φ Q :=
  ⟨fun h => by
    have := congrArg (AdjoinRoot.mk Φ) h
    rwa [← AdjoinRoot.modByMonicHom_mk hΦ, ← AdjoinRoot.modByMonicHom_mk hΦ,
      AdjoinRoot.mk_leftInverse hΦ, AdjoinRoot.mk_leftInverse hΦ] at this,
   congrArg (AdjoinRoot.modByMonicHom hΦ)⟩

private lemma sum_C_mul_X_pow_modByMonic {R : Type*} [CommRing R] {d : ℕ}
    {Φ : R[X]} (hΦ : Φ.Monic) (hdeg : Φ.natDegree = d) (v : Fin d → R) :
    (∑ i : Fin d, C (v i) * X ^ i.val) %ₘ Φ = ∑ i : Fin d, C (v i) * X ^ i.val :=
  modByMonic_eq_self_of_coeff_ge_zero hΦ hdeg fun m hm => by
    rw [coeff_sum_C_mul_X_pow, dite_eq_right_iff.mpr fun h => absurd h (by omega)]

private lemma mk_mul_sum_basis {R : Type*} [CommRing R] {d : ℕ}
    {Φ : R[X]} (hΦ : Φ.Monic) (hdeg : Φ.natDegree = d) (δ : R[X]) (v : Fin d → R) :
    AdjoinRoot.mk Φ (δ * ∑ j : Fin d, C (v j) * X ^ j.val) =
      AdjoinRoot.mk Φ (∑ i : Fin d, C (∑ j : Fin d, mulMat Φ δ d i j * v j) * X ^ i.val) := by
  rw [Finset.mul_sum, map_sum]
  have hstep (j : Fin d) :
      AdjoinRoot.mk Φ (δ * (C (v j) * X ^ j.val)) =
      ∑ i : Fin d, AdjoinRoot.mk Φ (C (v j) * (C (mulMat Φ δ d i j) * X ^ i.val)) := by
    have hmk : AdjoinRoot.mk Φ (δ * X ^ j.val) =
        AdjoinRoot.mk Φ (∑ i : Fin d, C (mulMat Φ δ d i j) * X ^ i.val) :=
      (modByMonic_eq_iff_mk_eq hΦ).mp (by
        rw [sum_C_mul_X_pow_modByMonic hΦ hdeg]
        exact poly_eq_sum_fin_of_natDegree_lt fun m hm => modByMonic_coeff_ge_zero hΦ hdeg _ hm)
    rw [show δ * (C (v j) * X ^ j.val) = C (v j) * (δ * X ^ j.val) by ring,
      map_mul, hmk, ← map_mul, Finset.mul_sum, map_sum]
  simp_rw [hstep]
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_sum]
  congr 1
  sum_ring [map_sum, map_mul]

private lemma mulMat_mul {R : Type*} [CommRing R] {d : ℕ}
    {Φ : R[X]} (hΦ : Φ.Monic) (hdeg : Φ.natDegree = d) (δ₁ δ₂ : R[X]) :
    mulMat Φ (δ₁ * δ₂) d = mulMat Φ δ₁ d * mulMat Φ δ₂ d := by
  ext i k
  have hmk₂ : AdjoinRoot.mk Φ (δ₂ * X ^ k.val) =
      AdjoinRoot.mk Φ (∑ j : Fin d, C (mulMat Φ δ₂ d j k) * X ^ j.val) :=
    (modByMonic_eq_iff_mk_eq hΦ).mp (by
      rw [sum_C_mul_X_pow_modByMonic hΦ hdeg]
      exact poly_eq_sum_fin_of_natDegree_lt fun m hm => modByMonic_coeff_ge_zero hΦ hdeg _ hm)
  have hmod : ((δ₁ * δ₂) * X ^ k.val) %ₘ Φ =
      (∑ r : Fin d, C (∑ j : Fin d, mulMat Φ δ₁ d r j * mulMat Φ δ₂ d j k) * X ^ r.val) %ₘ Φ :=
    (modByMonic_eq_iff_mk_eq hΦ).mpr (by
      rw [mul_assoc, map_mul, hmk₂, ← map_mul, mk_mul_sum_basis hΦ hdeg])
  rw [sum_C_mul_X_pow_modByMonic hΦ hdeg] at hmod
  have hcoeff := congrArg (fun P => P.coeff i.val) hmod
  rw [coeff_sum_C_mul_X_pow] at hcoeff
  simpa [mulMat, Matrix.mul_apply, i.isLt] using hcoeff

private lemma mulMat_one {R : Type*} [CommRing R] {d : ℕ}
    {Φ : R[X]} (hΦ : Φ.Monic) (hdeg : Φ.natDegree = d) :
    mulMat Φ 1 d = 1 := by
  ext i k
  have hmod : (X ^ k.val : R[X]) %ₘ Φ = X ^ k.val :=
    modByMonic_eq_self_of_coeff_ge_zero hΦ hdeg fun m hm => by
      simp [coeff_X_pow, show m ≠ k.val by omega]
  simp [mulMat, hmod, coeff_X_pow, Fin.ext_iff, Matrix.one_apply]

private lemma mulMat_congr_mk {R : Type*} [CommRing R] {Φ δ₁ δ₂ : R[X]} (hΦ : Φ.Monic)
    (h : AdjoinRoot.mk Φ δ₁ = AdjoinRoot.mk Φ δ₂) (d : ℕ) :
    mulMat Φ δ₁ d = mulMat Φ δ₂ d := by
  ext i j
  have hmod : (δ₁ * X ^ j.val) %ₘ Φ = (δ₂ * X ^ j.val) %ₘ Φ :=
    (modByMonic_eq_iff_mk_eq hΦ).mpr (by rw [map_mul, map_mul, h])
  simp [mulMat, hmod]

/-- Adjugate Bézout polynomial `B` (`degree < d`): `(δ * B) %ₘ Φ = C (det (mulMat Φ δ d))`. -/
private def bezoutInvPoly {R : Type*} [CommRing R] (Φ δ : R[X]) (d : ℕ) (hd : 0 < d) : R[X] :=
  let A := mulMat Φ δ d
  ∑ j : Fin d, C (Matrix.adjugate A j ⟨0, hd⟩) * X ^ j.val

private lemma bezoutInvPoly_modByMonic {R : Type*} [CommRing R]
    {d : ℕ} (hd : 0 < d) {Φ : R[X]} (hΦ : Φ.Monic) (hdeg : Φ.natDegree = d) (δ : R[X]) :
    (δ * bezoutInvPoly Φ δ d hd) %ₘ Φ = C (mulMat Φ δ d).det := by
  have hmk : AdjoinRoot.mk Φ (δ * bezoutInvPoly Φ δ d hd) =
      AdjoinRoot.mk Φ (C (mulMat Φ δ d).det) := by
    rw [bezoutInvPoly, mk_mul_sum_basis hΦ hdeg]
    congr 1
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp [← Matrix.mul_apply, Matrix.mul_adjugate]
    · intro i _ hi
      simp [← Matrix.mul_apply, Matrix.mul_adjugate, Matrix.one_apply_ne hi]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [(modByMonic_eq_iff_mk_eq hΦ).mpr hmk, C_modByMonic_of_pos hΦ (hdeg.symm ▸ hd)]

private lemma mulMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {Φ : R[X]} (hΦ : Φ.Monic) (δ : R[X]) (d : ℕ) :
    f.mapMatrix (mulMat Φ δ d) = mulMat (Φ.map f) (δ.map f) d := by
  ext i j
  simp [mulMat, ← coeff_map, map_modByMonic _ hΦ]

private lemma mulMat_det_ne_zero_of_irred {K : Type*} [Field K] {d : ℕ}
    {ψ δ : K[X]} (hψ_mon : ψ.Monic) (hψ_irr : Irreducible ψ) (hψ_deg : ψ.natDegree = d)
    (hδ_ne : δ ≠ 0) (hδ_deg : δ.natDegree < d) :
    (mulMat ψ δ d).det ≠ 0 := by
  rcases hψ_irr.coprime_iff_not_dvd.mpr
      (hψ_mon.not_dvd_of_natDegree_lt hδ_ne (hψ_deg ▸ hδ_deg)) with ⟨U, V, hUV⟩
  have hmk1 : AdjoinRoot.mk ψ (δ * V) = AdjoinRoot.mk ψ 1 :=
    AdjoinRoot.mk_eq_mk.mpr ⟨-U, by linear_combination hUV⟩
  have hprod : mulMat ψ δ d * mulMat ψ V d = 1 := by
    rw [← mulMat_mul hψ_mon hψ_deg, mulMat_congr_mk hψ_mon hmk1, mulMat_one hψ_mon hψ_deg]
  intro hdet0
  have h1 := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

/-! ### 2. Gray-Code Polynomials & Modular Lagrange Interpolation over `AdjoinRoot Φ` -/

/-- Integer polynomial `γ(t) = ∑_{j < d} g_j t^j ∈ ℤ[X]` of a `d`-bit vector `g : Fin d → Bool`. -/
@[expose] def bitPoly {d : ℕ} (g : Fin d → Bool) : ℤ[X] :=
  ∑ j : Fin d, C ((Bool.toNat (g j) : ℕ) : ℤ) * X ^ j.val

private lemma bitPoly_sub_mod_p_ne_zero {d p : ℕ} [Fact p.Prime] {g₁ g₂ : Fin d → Bool}
    (hne : g₁ ≠ g₂) :
    ((bitPoly g₁ - bitPoly g₂).map (Int.castRingHom (ZMod p))) ≠ 0 ∧
      ((bitPoly g₁ - bitPoly g₂).map (Int.castRingHom (ZMod p))).natDegree < d := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin d, g₁ j ≠ g₂ j :=
    by_contra fun hall => hne (funext fun j => by_contra fun hj => hall ⟨j, hj⟩)
  have hcoeff_j₀ :
      ((bitPoly g₁ - bitPoly g₂).map (Int.castRingHom (ZMod p))).coeff j₀.val ≠ 0 := by
    rw [coeff_map, coeff_sub, bitPoly, bitPoly, coeff_sum_C_mul_X_pow, coeff_sum_C_mul_X_pow]
    simp only [j₀.isLt, ↓reduceDIte]
    cases hb1 : g₁ j₀ <;> cases hb2 : g₂ j₀ <;>
      first | exact (hj₀ (hb1.trans hb2.symm)).elim | simp
  refine ⟨fun h0 => hcoeff_j₀ (by simp [h0]),
    natDegree_lt_of_coeff_eq_zero (Nat.zero_lt_of_lt j₀.isLt) fun m hm => ?_⟩
  rw [coeff_map, coeff_sub, bitPoly, bitPoly, coeff_sum_C_mul_X_pow, coeff_sum_C_mul_X_pow]
  simp [show ¬ m < d by omega]

private lemma adjoinRoot_int_smul_eq_zero {Φ : ℤ[X]} (hΦ : Φ.Monic) {r : ℤ} (hr : r ≠ 0)
    {z : AdjoinRoot Φ} (hz : (r : AdjoinRoot Φ) * z = 0) : z = 0 := by
  have hmod := congrArg (AdjoinRoot.modByMonicHom hΦ) (show r • z = 0 by rwa [zsmul_eq_mul])
  rw [LinearMap.map_smul, LinearMap.map_zero] at hmod
  have hmod0 : AdjoinRoot.modByMonicHom hΦ z = 0 := by
    ext m
    have hm := congrArg (fun P => P.coeff m) hmod
    rw [Polynomial.smul_eq_C_mul, coeff_C_mul, coeff_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left hr
  have := congrArg (AdjoinRoot.mk Φ) hmod0
  rwa [AdjoinRoot.mk_leftInverse hΦ, map_zero] at this

private lemma poly_dvd_prod_X_sub_C_of_roots {A : Type*} [CommRing A]
    {ι : Type*} (s : Finset ι) (x : ι → A)
    (hreg : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ∀ z : A, (x u - x v) * z = 0 → z = 0)
    {H : A[X]} (hroots : ∀ u ∈ s, H.eval (x u) = 0) :
    (∏ u ∈ s, (X - C (x u))) ∣ H := by
  classical
  induction s using Finset.induction_on generalizing H with
  | empty => simp
  | @insert a s ha ih =>
    rcases dvd_iff_isRoot.mpr (hroots a (Finset.mem_insert_self a s)) with ⟨Q, hQ⟩
    rw [Finset.prod_insert ha, hQ]
    refine mul_dvd_mul_left _ (ih
      (fun u hu v hv => hreg u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv))
      fun u hu => hreg u (Finset.mem_insert_of_mem hu) a (Finset.mem_insert_self a s)
        (fun h => ha (h ▸ hu)) _ ?_)
    simpa [hQ] using hroots u (Finset.mem_insert_of_mem hu)

private lemma prod_C_mul_X_sub_C_deg_and_top {A : Type*} [CommRing A]
    {ι : Type*} (s : Finset ι) (b c : ι → A) :
    (∀ m : ℕ, s.card < m → (∏ v ∈ s, (C (b v) * (X - C (c v)))).coeff m = 0) ∧
      (∏ v ∈ s, (C (b v) * (X - C (c v)))).coeff s.card = ∏ v ∈ s, b v := by
  rw [Finset.prod_mul_distrib, ← map_prod]
  rcases subsingleton_or_nontrivial A with _ | _
  · exact ⟨fun _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · set P : A[X] := ∏ v ∈ s, (X - C (c v))
    have hP_mon : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    have hP_deg : P.natDegree = s.card := by
      rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
      simp
    exact ⟨fun m hm => by
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hP_deg.symm ▸ hm), mul_zero],
      by rw [coeff_C_mul, ← hP_deg, ← leadingCoeff, hP_mon.leadingCoeff, mul_one]⟩

/-- **Modular Lagrange Interpolation Lemma (`core identity in Theorem 34.5`):**
    Given a monic degree-`d` polynomial `Φ ∈ ℤ[X]` whose mod-`p` reduction is irreducible over
    `ZMod p` for at least one prime `p`, on the `(k + 1)` Gray-code nodes `γ_u`, there exist
    `M : ℤ` (`M ≠ 0`, `¬ p ∣ M` for every prime `p` where `Φ mod p` is irreducible) and weights
    `lamPoly : Fin (k + 1) → ℤ[X]` such that for all `0 ≤ q ≤ k`:
    `(∑ u, lamPoly u * (γ u)^q) %ₘ Φ = if q = k then C M else 0`. -/
private theorem modular_lagrange_for_phi {k d : ℕ} (hd : 0 < d)
    (hk_lt : k + 1 ≤ (grayCode d).length)
    {Φ : ℤ[X]} (hΦ_mon : Φ.Monic) (hΦ_deg : Φ.natDegree = d)
    (hIrredExists : ∃ p : ℕ, ∃ (_ : Fact p.Prime), Irreducible (Φ.map (Int.castRingHom (ZMod p)))) :
    ∃ (M : ℤ) (lamPoly : Fin (k + 1) → ℤ[X]),
      M ≠ 0 ∧
      (∀ (p : ℕ) [Fact p.Prime], Irreducible (Φ.map (Int.castRingHom (ZMod p))) → ¬ ((p : ℤ) ∣ M)) ∧
      ∀ q ≤ k,
        (∑ u : Fin (k + 1), lamPoly u *
          (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q) %ₘ Φ =
          if q = k then C M else 0 := by
  let γ : Fin (k + 1) → ℤ[X] :=
    fun u => bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))
  let r_pair : Fin (k + 1) → Fin (k + 1) → ℤ := fun u v => (mulMat Φ (γ u - γ v) d).det
  let D_u : Fin (k + 1) → ℤ := fun u => ∏ v ∈ Finset.univ.erase u, r_pair u v
  let M : ℤ := ∏ u : Fin (k + 1), D_u u
  have hr_not_dvd {p : ℕ} [Fact p.Prime]
      (hΦp : Irreducible (Φ.map (Int.castRingHom (ZMod p))))
      {u v : Fin (k + 1)} (huv : u ≠ v) : ¬ ((p : ℤ) ∣ r_pair u v) := by
    rintro ⟨c, hc⟩
    obtain ⟨hδ_ne, hδ_deg⟩ := bitPoly_sub_mod_p_ne_zero (p := p)
      (fun heq => huv (Fin.ext (grayCode_getElem_inj _ _ heq)))
    refine mulMat_det_ne_zero_of_irred (hΦ_mon.map _) hΦp
      (by rw [hΦ_mon.natDegree_map, hΦ_deg]) hδ_ne hδ_deg ?_
    rw [← mulMat_map _ hΦ_mon, ← RingHom.map_det]
    change (Int.castRingHom (ZMod p)) (r_pair u v) = 0
    simp [hc]
  have hM_not_dvd (p : ℕ) [hp : Fact p.Prime]
      (hΦp : Irreducible (Φ.map (Int.castRingHom (ZMod p)))) (hdvd : (p : ℤ) ∣ M) : False := by
    obtain ⟨u, _, hu⟩ := (Nat.prime_iff_prime_int.mp hp.out).exists_mem_finset_dvd hdvd
    obtain ⟨v, hv, hvd⟩ := (Nat.prime_iff_prime_int.mp hp.out).exists_mem_finset_dvd hu
    exact hr_not_dvd hΦp (Finset.ne_of_mem_erase hv).symm hvd
  rcases hIrredExists with ⟨p₀, hp₀, hirr₀⟩
  let B_pair : Fin (k + 1) → Fin (k + 1) → ℤ[X] := fun u v => bezoutInvPoly Φ (γ u - γ v) d hd
  let M_other : Fin (k + 1) → ℤ := fun u => ∏ w ∈ Finset.univ.erase u, D_u w
  let lamPoly : Fin (k + 1) → ℤ[X] :=
    fun u => (C (M_other u) * ∏ v ∈ Finset.univ.erase u, B_pair u v) %ₘ Φ
  refine ⟨M, lamPoly, fun hM0 => @hM_not_dvd p₀ hp₀ hirr₀ (hM0 ▸ dvd_zero _), hM_not_dvd,
    fun q hqk => ?_⟩
  let A := AdjoinRoot Φ
  let x_node : Fin (k + 1) → A := fun u => AdjoinRoot.mk Φ (γ u)
  let b_pair : Fin (k + 1) → Fin (k + 1) → A := fun u v => AdjoinRoot.mk Φ (B_pair u v)
  have hbez_A {u v : Fin (k + 1)} : (x_node u - x_node v) * b_pair u v = (r_pair u v : A) := by
    change AdjoinRoot.mk Φ ((γ u - γ v) * B_pair u v) = AdjoinRoot.mk Φ (C (r_pair u v))
    rw [← modByMonic_eq_iff_mk_eq hΦ_mon, bezoutInvPoly_modByMonic hd hΦ_mon hΦ_deg,
      C_modByMonic_of_pos hΦ_mon (hΦ_deg.symm ▸ hd)]
  let L_poly : Fin (k + 1) → A[X] := fun u =>
    C (M_other u : A) * ∏ v ∈ Finset.univ.erase u, (C (b_pair u v) * (X - C (x_node v)))
  let H_q : A[X] := (∑ u : Fin (k + 1), L_poly u * C (x_node u ^ q)) - C (M : A) * X ^ q
  have hL_eval (u w : Fin (k + 1)) : (L_poly u).eval (x_node w) = if w = u then (M : A) else 0 := by
    simp only [L_poly, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    split_ifs with hwu
    · subst hwu
      have hp : (∏ v ∈ Finset.univ.erase w, b_pair w v * (x_node w - x_node v)) = (D_u w : A) := by
        simp [D_u, mul_comm, hbez_A]
      rw [hp, ← Int.cast_mul, mul_comm, Finset.mul_prod_erase Finset.univ D_u (Finset.mem_univ w)]
    · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩) (by simp), mul_zero]
  have hHq_zero : H_q = 0 := by
    by_contra hne
    rcases poly_dvd_prod_X_sub_C_of_roots (H := H_q) Finset.univ x_node
      (fun u _ v _ huv z hz => adjoinRoot_int_smul_eq_zero hΦ_mon
        (fun h0 : r_pair u v = 0 => hr_not_dvd hirr₀ huv (h0 ▸ dvd_zero _))
        (by rw [← hbez_A, mul_comm (x_node u - x_node v), mul_assoc, hz, mul_zero]))
      (fun w _ => by
        simp [H_q, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, hL_eval])
      with ⟨Q, hQ⟩
    have : Nontrivial A := ⟨⟨1, 0, fun h10 => one_ne_zero (by
      have hm := congrArg (AdjoinRoot.modByMonicHom hΦ_mon) h10
      rw [LinearMap.map_zero, show (1 : A) = AdjoinRoot.mk Φ 1 from rfl,
        AdjoinRoot.modByMonicHom_mk hΦ_mon, ← C_1,
        C_modByMonic_of_pos hΦ_mon (hΦ_deg.symm ▸ hd), C_1] at hm
      exact hm)⟩⟩
    have hdeg_Hq : k < H_q.natDegree := by
      have hP := monic_prod_of_monic Finset.univ (fun u => X - C (x_node u)) fun _ _ =>
        monic_X_sub_C _
      rw [hQ, hP.natDegree_mul' (fun h0 => hne (by rw [hQ, h0, mul_zero])),
        natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
      omega
    refine leadingCoeff_ne_zero.mpr hne ?_
    change H_q.coeff H_q.natDegree = 0
    generalize hN : H_q.natDegree = N at hdeg_Hq ⊢
    simp only [H_q, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
      show N ≠ q by omega, ↓reduceIte, mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [mul_comm, coeff_C_mul, coeff_C_mul,
      (prod_C_mul_X_sub_C_deg_and_top (Finset.univ.erase u) (b_pair u) x_node).1 N
        ((show (Finset.univ.erase u).card = k by simp).symm ▸ hdeg_Hq), mul_zero, mul_zero]
  have hcoeff_k := congrArg (fun P => P.coeff k) hHq_zero
  rw [coeff_zero, coeff_sub, finsetSum_coeff, coeff_C_mul, coeff_X_pow, sub_eq_zero] at hcoeff_k
  have hsum_top : (∑ x : Fin (k + 1), (L_poly x * C (x_node x ^ q)).coeff k) =
      AdjoinRoot.mk Φ (∑ u : Fin (k + 1), lamPoly u * (γ u) ^ q) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have htop := (prod_C_mul_X_sub_C_deg_and_top (Finset.univ.erase u) (b_pair u) x_node).2
    rw [show (Finset.univ.erase u).card = k by simp] at htop
    rw [mul_comm, coeff_C_mul, coeff_C_mul, htop, map_mul, map_pow, mul_comm]
    congr 1
    dsimp only [lamPoly]
    rw [← AdjoinRoot.modByMonicHom_mk hΦ_mon, AdjoinRoot.mk_leftInverse hΦ_mon, map_mul, map_prod]
    simp [b_pair, M_other]
  have hmod : (∑ u : Fin (k + 1), lamPoly u * (γ u) ^ q) %ₘ Φ =
      (if q = k then C M else 0) %ₘ Φ :=
    (modByMonic_eq_iff_mk_eq hΦ_mon).mpr (by
      rw [← hsum_top, hcoeff_k]
      by_cases h : q = k <;> simp [h, Ne.symm])
  by_cases h : q = k
  · simpa only [h, ↓reduceIte, C_modByMonic_of_pos hΦ_mon (hΦ_deg.symm ▸ hd)] using hmod
  · simpa only [h, ↓reduceIte, zero_modByMonic] using hmod

/-- **Two-Modulus Sylvester–CRT Package (`Section 5`):**
    For every `k ≥ 2`, setting `d := Nat.clog 2 (k + 1)` (`d ≥ 2`), there exist two monic
    degree-`d` polynomials `Φ₁, Φ₂ ∈ ℤ[X]`, non-zero integers `M₁, M₂, a₁, a₂ ∈ ℤ` with
    `a₁ * M₁ + a₂ * M₂ = 1`, and modular Lagrange polynomials `lamPoly1, lamPoly2`
    satisfying `(∑ u, lamPoly_s u * (γ_u)^q) %ₘ Φ_s = if q = k then C M_s else 0` (`s ∈ {1, 2}`). -/
theorem exists_two_modulus_sylvester_crt {k : ℕ} (hk : 2 ≤ k) :
    let d := Nat.clog 2 (k + 1)
    ∃ (_hd : 0 < d) (hk_lt : k + 1 ≤ (grayCode d).length)
      (Φ₁ Φ₂ : ℤ[X]) (M₁ M₂ a₁ a₂ : ℤ) (lamPoly1 lamPoly2 : Fin (k + 1) → ℤ[X]),
      Φ₁.Monic ∧ Φ₁.natDegree = d ∧
      Φ₂.Monic ∧ Φ₂.natDegree = d ∧
      a₁ * M₁ + a₂ * M₂ = 1 ∧
      (∀ q ≤ k,
        (∑ u : Fin (k + 1), lamPoly1 u *
          (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q) %ₘ Φ₁ =
          if q = k then C M₁ else 0) ∧
      (∀ q ≤ k,
        (∑ u : Fin (k + 1), lamPoly2 u *
          (bitPoly ((grayCode d)[u.val]'(lt_of_lt_of_le u.isLt hk_lt))) ^ q) %ₘ Φ₂ =
          if q = k then C M₂ else 0) := by
  intro d
  have hd : 0 < d := Nat.clog_pos (by decide) (by omega)
  have hk_lt : k + 1 ≤ (grayCode d).length :=
    grayCode_length d ▸ Nat.le_pow_clog (by decide) (k + 1)
  have h2_prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Φ₁, hΦ₁_mon, hΦ₁_deg, hΦ₁_irr⟩ :=
    exists_crt_monic_irred_int_poly hd [2] (List.nodup_singleton 2)
      (fun _ hp => (List.mem_singleton.mp hp) ▸ Nat.prime_two)
  obtain ⟨M₁, lamPoly1, hM₁_ne, _, hLam1_lag⟩ :=
    modular_lagrange_for_phi hd hk_lt hΦ₁_mon hΦ₁_deg
      ⟨2, h2_prime, hΦ₁_irr 2 (List.mem_singleton.mpr rfl) h2_prime⟩
  by_cases hM₁_abs1 : M₁.natAbs = 1
  · exact ⟨hd, hk_lt, Φ₁, Φ₁, M₁, M₁, M₁, 0, lamPoly1, lamPoly1,
      hΦ₁_mon, hΦ₁_deg, hΦ₁_mon, hΦ₁_deg,
      by rcases Int.natAbs_eq M₁ with h | h <;> rw [hM₁_abs1] at h <;> rw [h] <;> decide,
      hLam1_lag, hLam1_lag⟩
  · have hM₁_abs_ne0 : M₁.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hM₁_ne
    let p_head := M₁.natAbs.minFac
    have hp_head_prime : Nat.Prime p_head := Nat.minFac_prime hM₁_abs1
    let ps := M₁.natAbs.primeFactorsList.dedup
    have hp_head : Fact p_head.Prime := ⟨hp_head_prime⟩
    obtain ⟨Φ₂, hΦ₂_mon, hΦ₂_deg, hΦ₂_irr⟩ :=
      exists_crt_monic_irred_int_poly hd ps (List.nodup_dedup _)
        (fun _ hp => Nat.prime_of_mem_primeFactorsList (List.mem_dedup.mp hp))
    obtain ⟨M₂, lamPoly2, _, hM₂_ndvd, hLam2_lag⟩ :=
      modular_lagrange_for_phi hd hk_lt hΦ₂_mon hΦ₂_deg
        ⟨p_head, hp_head, hΦ₂_irr p_head
          (List.mem_dedup.mpr ((Nat.mem_primeFactorsList hM₁_abs_ne0).mpr
            ⟨hp_head_prime, Nat.minFac_dvd M₁.natAbs⟩)) hp_head⟩
    have hcop_nat : Nat.Coprime M₁.natAbs M₂.natAbs :=
      Nat.coprime_of_dvd fun p hp hdvd1 hdvd2 =>
        @hM₂_ndvd p ⟨hp⟩
          (hΦ₂_irr p (List.mem_dedup.mpr ((Nat.mem_primeFactorsList hM₁_abs_ne0).mpr ⟨hp, hdvd1⟩))
            ⟨hp⟩)
          (Int.ofNat_dvd_left.mpr hdvd2)
    have hbez := Int.gcd_eq_gcd_ab M₁ M₂
    rw [show Int.gcd M₁ M₂ = 1 from hcop_nat, Nat.cast_one] at hbez
    exact ⟨hd, hk_lt, Φ₁, Φ₂, M₁, M₂, Int.gcdA M₁ M₂, Int.gcdB M₁ M₂, lamPoly1, lamPoly2,
      hΦ₁_mon, hΦ₁_deg, hΦ₂_mon, hΦ₂_deg, by linear_combination hbez.symm, hLam1_lag, hLam2_lag⟩

end Cslib.Catalytic.NoncommPowering

end
