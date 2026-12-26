/-
Copyright (c) 2026 Abhradeep Thakurta, Daniel M. Roy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhradeep Thakurta, Daniel M. Roy
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Monic Polynomial Coefficient Helpers & Inductive CRT Lifting to `ℤ[X]`

Provides shared low-degree polynomial coefficient and `modByMonic` lemmas together with the
inductive Chinese Remainder Theorem lift `exists_crt_monic_irred_int_poly`: for any duplicate-free
list `ps` of primes and `0 < d`, constructs a monic degree-`d` polynomial `Φ ∈ ℤ[X]` whose
mod-`p` reduction is irreducible over `ZMod p` for every `p ∈ ps`.
-/

public section

noncomputable section
open scoped BigOperators
open Polynomial

namespace Cslib.Catalytic.NoncommPowering

/-! ### 1. Shared Low-Degree Polynomial & `modByMonic` Helpers -/

/-- Coefficient extraction for a degree-`< d` power-basis sum `∑ i, C (f i) * X^i`. -/
lemma coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] {d : ℕ} (f : Fin d → R) (m : ℕ) :
    (∑ i : Fin d, C (f i) * X ^ i.val).coeff m = if hm : m < d then f ⟨m, hm⟩ else 0 := by
  rw [finsetSum_coeff]
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro j _ hj
      simp [coeff_C_mul, coeff_X_pow, show m ≠ j.val from fun h => hj (Fin.ext h.symm)]
    · exact fun h => absurd (Finset.mem_univ _) h
  · exact Finset.sum_eq_zero fun j _ => by simp [coeff_C_mul, coeff_X_pow, show m ≠ j.val by omega]

/-- If all coefficients of `P` at degrees `≥ d` (`0 < d`) vanish, then `P.natDegree < d`. -/
lemma natDegree_lt_of_coeff_eq_zero {R : Type*} [Semiring R] {P : R[X]} {d : ℕ}
    (hd : 0 < d) (h : ∀ m : ℕ, d ≤ m → P.coeff m = 0) : P.natDegree < d :=
  Nat.lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr fun m hm => h m (by omega))
    (Nat.sub_lt hd Nat.one_pos)

/-- Constant polynomials are fixed under `modByMonic` modulo any monic polynomial of positive
    `natDegree`. -/
lemma C_modByMonic_of_pos {R : Type*} [CommRing R] {Φ : R[X]} (hΦ : Φ.Monic)
    (hd : 0 < Φ.natDegree) (r : R) : (C r : R[X]) %ₘ Φ = C r := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [modByMonic_eq_self_iff hΦ, degree_eq_natDegree hΦ.ne_zero]
    exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr hd)

/-- Any polynomial with coefficients vanishing at degrees `≥ d` is fixed modulo a monic degree-`d`
    polynomial. -/
lemma modByMonic_eq_self_of_coeff_ge_zero {R : Type*} [CommRing R] {d : ℕ}
    {Φ P : R[X]} (hΦ : Φ.Monic) (hdeg : Φ.natDegree = d)
    (hP : ∀ m : ℕ, d ≤ m → P.coeff m = 0) : P %ₘ Φ = P := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [modByMonic_eq_self_iff hΦ, degree_eq_natDegree hΦ.ne_zero, hdeg]
    exact (degree_lt_iff_coeff_zero P d).mpr hP

/-- Any polynomial whose coefficients vanish at degrees `≥ d` expands in the power basis
    `1, X, …, X^{d-1}`. -/
lemma poly_eq_sum_fin_of_natDegree_lt {R : Type*} [Semiring R] {d : ℕ} {P : R[X]}
    (h : ∀ m : ℕ, d ≤ m → P.coeff m = 0) :
    P = ∑ i : Fin d, C (P.coeff i.val) * X ^ i.val := by
  ext m
  rw [coeff_sum_C_mul_X_pow]
  split_ifs with hm
  · rfl
  · exact h m (Nat.le_of_not_lt hm)

/-- Reduction modulo a monic degree-`d` polynomial kills all coefficients at degrees `≥ d`. -/
lemma modByMonic_coeff_ge_zero {R : Type*} [CommRing R]
    {d : ℕ} {Φ : R[X]} (hΦ : Φ.Monic) (hdeg : Φ.natDegree = d)
    (P : R[X]) {m : ℕ} (hm : d ≤ m) :
    (P %ₘ Φ).coeff m = 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · exact (degree_lt_iff_coeff_zero (P %ₘ Φ) d).mp
      (hdeg ▸ degree_eq_natDegree hΦ.ne_zero ▸ degree_modByMonic_lt P hΦ) m hm

/-! ### 2. Monic Irreducible Polynomials over `ZMod p` & Inductive CRT Lift -/

private lemma exists_monic_irred_zmod (p d : ℕ) [Fact p.Prime] (hd : 0 < d) :
    ∃ ψ : (ZMod p)[X], ψ.Monic ∧ Irreducible ψ ∧ ψ.natDegree = d := by
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod p) (GaloisField p d)
  have hint : IsIntegral (ZMod p) pb.gen := Algebra.IsIntegral.isIntegral pb.gen
  refine ⟨minpoly (ZMod p) pb.gen, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  rw [pb.natDegree_minpoly, ← pb.finrank, GaloisField.finrank p hd.ne']

/-- Lift a monic degree-`d` polynomial `ψ ∈ (ZMod p)[X]` to a monic degree-`d` `ℤ[X]`. -/
private def liftMonicZMod (p d : ℕ) (ψ : (ZMod p)[X]) : ℤ[X] :=
  X ^ d + ∑ i : Fin d, C ((ZMod.val (ψ.coeff i.val) : ℕ) : ℤ) * X ^ i.val

private lemma liftMonicZMod_monic_and_deg {p d : ℕ} [Fact p.Prime]
    {ψ : (ZMod p)[X]} (hmon : ψ.Monic) (hdeg : ψ.natDegree = d) :
    (liftMonicZMod p d ψ).Monic ∧ (liftMonicZMod p d ψ).natDegree = d ∧
      (liftMonicZMod p d ψ).map (Int.castRingHom (ZMod p)) = ψ := by
  set R_low : ℤ[X] := ∑ i : Fin d, C ((ZMod.val (ψ.coeff i.val) : ℕ) : ℤ) * X ^ i.val
  have hdeg_lt : R_low.degree < (X ^ d : ℤ[X]).degree := by
    rw [degree_X_pow]
    refine (degree_lt_iff_coeff_zero R_low d).mpr fun m hm => ?_
    rw [coeff_sum_C_mul_X_pow, dite_eq_right_iff.mpr fun h => absurd h (by omega)]
  refine ⟨(monic_X_pow d).add_of_left hdeg_lt,
    by rw [liftMonicZMod, natDegree_add_eq_left_of_degree_lt hdeg_lt, natDegree_X_pow], ?_⟩
  ext m
  rw [coeff_map, liftMonicZMod, coeff_add, coeff_X_pow, coeff_sum_C_mul_X_pow]
  rcases lt_trichotomy m d with hlt | rfl | hgt
  · simp [hlt, Nat.ne_of_lt hlt]
  · simp [← hdeg, hmon.leadingCoeff]
  · simp [Nat.ne_of_gt hgt, Nat.not_lt.mpr hgt.le, coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hgt)]

/-- Inductive CRT lift: for any duplicate-free list `ps` of primes and `0 < d`, there exists a
    single monic degree-`d` polynomial `Φ ∈ ℤ[X]` whose mod-`p` reduction is irreducible over
    `ZMod p` for every `p ∈ ps`. -/
lemma exists_crt_monic_irred_int_poly {d : ℕ} (hd : 0 < d) :
    ∀ (ps : List ℕ), ps.Nodup → (∀ p ∈ ps, Nat.Prime p) →
      ∃ Φ : ℤ[X], Φ.Monic ∧ Φ.natDegree = d ∧
        ∀ p ∈ ps, ∀ (_ : Fact p.Prime), Irreducible (Φ.map (Int.castRingHom (ZMod p)))
  | [], _, _ => ⟨X ^ d, monic_X_pow d, natDegree_X_pow d, fun _ h => (List.not_mem_nil h).elim⟩
  | p :: rest, hnodup, hprimes => by
    rw [List.nodup_cons] at hnodup
    have hp : Nat.Prime p := hprimes p List.mem_cons_self
    have hp_fact : Fact p.Prime := ⟨hp⟩
    obtain ⟨Φ₀, hmon₀, hdeg₀, hirr₀⟩ :=
      exists_crt_monic_irred_int_poly hd rest hnodup.2
        (fun q hq => hprimes q (List.mem_cons_of_mem _ hq))
    obtain ⟨ψ, hψ_mon, hψ_irr, hψ_deg⟩ := @exists_monic_irred_zmod p d hp_fact hd
    obtain ⟨hΨ_mon, hΨ_deg, hΨ_map⟩ := @liftMonicZMod_monic_and_deg p d hp_fact ψ hψ_mon hψ_deg
    set Ψ := liftMonicZMod p d ψ
    set Q : ℕ := rest.prod
    have hcop : Nat.Coprime Q p := by
      have hcop_all : ∀ l : List ℕ, (∀ q ∈ l, Nat.Coprime q p) → Nat.Coprime l.prod p := by
        intro l
        induction l with
        | nil => exact fun _ => Nat.coprime_one_left p
        | cons q qs ih =>
          intro hq
          rw [List.prod_cons]
          exact (hq q List.mem_cons_self).mul_left
            (ih fun r hr => hq r (List.mem_cons_of_mem _ hr))
      exact hcop_all rest fun q hq =>
        (Nat.coprime_primes (hprimes q (List.mem_cons_of_mem _ hq)) hp).mpr
          fun h => hnodup.1 (h ▸ hq)
    set u : ℤ := (Q : ℤ) * Nat.gcdA Q p
    have hu_bez : (1 : ℤ) - u = (p : ℤ) * Nat.gcdB Q p := by
      have hbez := Nat.gcd_eq_gcd_ab Q p
      rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
      dsimp only [u]
      linear_combination hbez
    have hdeg_lt : (C u * (Ψ - Φ₀)).degree < Φ₀.degree := by
      rw [degree_eq_natDegree hmon₀.ne_zero, hdeg₀]
      refine (degree_lt_iff_coeff_zero _ d).mpr fun m hm => ?_
      rw [coeff_C_mul, coeff_sub]
      rcases eq_or_lt_of_le hm with rfl | hgt
      · rw [← hΨ_deg, ← leadingCoeff, hΨ_mon.leadingCoeff, hΨ_deg, ← hdeg₀, ← leadingCoeff,
          hmon₀.leadingCoeff, sub_self, mul_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (hΨ_deg.symm ▸ hgt),
          coeff_eq_zero_of_natDegree_lt (hdeg₀.symm ▸ hgt), sub_self, mul_zero]
    refine ⟨Φ₀ + C u * (Ψ - Φ₀), hmon₀.add_of_left hdeg_lt,
      by rw [natDegree_add_eq_left_of_degree_lt hdeg_lt, hdeg₀], fun q hq hq_fact => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq_rest
    · have hu1 : (Int.castRingHom (ZMod q)) u = 1 :=
        (sub_eq_zero.mp (by
          have h := congrArg (Int.castRingHom (ZMod q)) hu_bez
          simpa using h)).symm
      rw [Polynomial.map_add, Polynomial.map_mul, map_C, hu1, C_1, one_mul,
        Polynomial.map_sub, add_sub_cancel, hΨ_map]
      exact hψ_irr
    · obtain ⟨k_div, hk_div⟩ := Int.ofNat_dvd.mpr (List.dvd_prod hq_rest)
      have hu0 : (Int.castRingHom (ZMod q)) u = 0 := by
        dsimp only [u]
        rw [hk_div]
        simp
      rw [Polynomial.map_add, Polynomial.map_mul, map_C, hu0, C_0, zero_mul, add_zero]
      exact hirr₀ q hq_rest hq_fact

end Cslib.Catalytic.NoncommPowering

end
