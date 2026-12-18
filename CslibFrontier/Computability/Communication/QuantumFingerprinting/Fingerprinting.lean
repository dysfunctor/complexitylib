/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.QuantumFingerprinting.SwapTest
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reed–Solomon basis-index quantum fingerprinting (`BCWdW 2001`)

Encodes an `n`-bit string `x : BitString n` as the `2 * ⌈log₂ p⌉`-qubit basis-index state
`|h_x⟩ = p^(-1/2) ∑_{a ∈ ZMod p} |a⟩ |p_x(a)⟩` over a prime `p ≥ 2n` and proves the
single-copy SWAP-test completeness and soundness bounds behind the `O(log n)`-qubit quantum SMP
protocol for `equality` [BuhrmanCleveWatrousDeWolf2001], [deWolf2019].

No quantum SMP protocol object and no 3-copy circuit are defined here: the three-repetition
bound is stated as the cube of the single-copy SWAP-test acceptance probability, so the SMP
upper bound itself (and hence a quantum-vs.-classical SMP separation) is not formalized
(#12166).

## Main definitions

* `Cslib.Communication.rsEval`, `Cslib.Communication.rsFingerprint`: Reed–Solomon polynomial
  evaluation and basis-index quantum fingerprint state on `2 * Nat.clog 2 p` qubits.

## Main results

* `Cslib.Communication.swapTest_acceptProb_eq`, `Cslib.Communication.swapTest_rejectProb_eq`:
  exact SWAP-test probabilities `(1 ± ‖⟨φ, ψ⟩‖²) / 2`.
* `Cslib.Communication.norm_rsFingerprint`, `Cslib.Communication.inner_rsFingerprint_eq`,
  `Cslib.Communication.norm_inner_rsFingerprint_le_of_ne`: exact Reed–Solomon fingerprint norm and
  overlap bound `≤ (n - 1) / p`.
* `Cslib.Communication.rsFingerprint_swapTest_completeness`,
  `Cslib.Communication.rsFingerprint_swapTest_soundness`,
  `Cslib.Communication.exists_prime_quantumFingerprint_equality`: a prime `p ∈ [2n, 4n]` whose
  `2 * Nat.clog 2 p`-qubit fingerprints pass the SWAP test with probability `1` on equal strings
  and whose single-copy acceptance probability on distinct ones is `< 5 / 8`, with cube
  `< 125 / 512 < 1 / 4`.

## References

* [H. Buhrman, R. Cleve, J. Watrous, R. de Wolf, *Quantum Fingerprinting*]
  [BuhrmanCleveWatrousDeWolf2001]
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
-/

public section

namespace Cslib.Communication

open Cslib.BitString Cslib.Quantum Finset
open scoped BigOperators

section QuantumFingerprinting

/-- **Exact SWAP-test acceptance probability** [deWolf2019]: measuring control qubit `0` as `false`
after `swapTestCircuit d` on unit states `φ, ψ : Qubits d` succeeds with exact probability
`(1 + ‖⟨φ, ψ⟩‖²) / 2`. -/
theorem swapTest_acceptProb_eq {d : ℕ} {φ ψ : Qubits d} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    measureProb ((swapTestCircuit d).eval (swapInitState φ ψ)) (swapAcceptSet d) =
      (1 + ‖@inner ℂ _ _ φ ψ‖ ^ 2) / 2 := by
  rw [measureProb]
  have hsum_eq :
      (∑ x ∈ swapAcceptSet d, ‖((swapTestCircuit d).eval (swapInitState φ ψ)).ofLp x‖ ^ 2) =
      ∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
        ‖(φ.ofLp u * ψ.ofLp v + φ.ofLp v * ψ.ofLp u) / 2‖ ^ 2 := by
    rw [swapAcceptSet, Finset.sum_filter]
    rw [← (swapSplitEquiv d).symm.sum_comp]
    have hfilt : ∀ p : Bool × (Fin d → Bool) × (Fin d → Bool),
        ((swapSplitEquiv d).symm p ⟨0, by omega⟩ = false) ↔ p.1 = false := by
      intro p; simp [swapSplitEquiv]
    simp_rw [hfilt]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.true_eq_false, ↓reduceIte, sum_const_zero, zero_add, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [swapTestCircuit_eval_apply]
    simp
  rw [hsum_eq]
  have hterm (u v : Fin d → Bool) :
      ‖(φ.ofLp u * ψ.ofLp v + φ.ofLp v * ψ.ofLp u) / 2‖ ^ 2 =
        (‖φ.ofLp u‖ ^ 2 * ‖ψ.ofLp v‖ ^ 2 + ‖φ.ofLp v‖ ^ 2 * ‖ψ.ofLp u‖ ^ 2 +
          2 * ((φ.ofLp u * star (ψ.ofLp u)) * (ψ.ofLp v * star (φ.ofLp v))).re) / 4 := by
    have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.normSq z := fun z => (Complex.normSq_eq_norm_sq z).symm
    rw [norm_div, Complex.norm_ofNat, div_pow, hsq, Complex.normSq_add]
    have h1 : Complex.normSq (φ.ofLp u * ψ.ofLp v) = ‖φ.ofLp u‖ ^ 2 * ‖ψ.ofLp v‖ ^ 2 := by
      rw [map_mul, hsq, hsq]
    have h2 : Complex.normSq (φ.ofLp v * ψ.ofLp u) = ‖φ.ofLp v‖ ^ 2 * ‖ψ.ofLp u‖ ^ 2 := by
      rw [map_mul, hsq, hsq]
    have h3 : (φ.ofLp u * ψ.ofLp v * starRingEnd ℂ (φ.ofLp v * ψ.ofLp u)).re =
        ((φ.ofLp u * star (ψ.ofLp u)) * (ψ.ofLp v * star (φ.ofLp v))).re := by
      congr 1; simp only [map_mul, RCLike.star_def]; ring
    rw [h1, h2, h3]
    norm_num
  simp_rw [hterm, ← sum_div, sum_add_distrib, ← mul_sum]
  have hφ2 : ∑ u : Fin d → Bool, ‖φ.ofLp u‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hφ, one_pow]
  have hψ2 : ∑ v : Fin d → Bool, ‖ψ.ofLp v‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
  have hS2 : (∑ u : Fin d → Bool, ∑ v : Fin d → Bool, ‖φ.ofLp v‖ ^ 2 * ‖ψ.ofLp u‖ ^ 2) = 1 := by
    simp_rw [← sum_mul, hφ2, one_mul, hψ2]
  have hinner :
      (∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
        ((φ.ofLp u * star (ψ.ofLp u)) * (ψ.ofLp v * star (φ.ofLp v))).re) =
        ‖@inner ℂ _ _ φ ψ‖ ^ 2 := by
    simp_rw [← Complex.re_sum, ← mul_sum, ← sum_mul]
    have hA : (∑ v : Fin d → Bool, ψ.ofLp v * star (φ.ofLp v)) = @inner ℂ _ _ φ ψ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine sum_congr rfl fun v _ => ?_
      simp
    have hB : (∑ u : Fin d → Bool, φ.ofLp u * star (ψ.ofLp u)) =
        starRingEnd ℂ (@inner ℂ _ _ φ ψ) := by
      rw [← hA, map_sum]
      refine sum_congr rfl fun u _ => ?_
      simp [RCLike.star_def, mul_comm]
    rw [hA, hB, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hψ2, hS2, hinner]
  simp_rw [mul_one, hφ2]
  ring

/-- **Exact SWAP-test rejection probability**: measuring control qubit `0` as `true` (`|1⟩`)
occurs with probability `(1 - ‖⟨φ, ψ⟩‖²) / 2`. -/
theorem swapTest_rejectProb_eq {d : ℕ} {φ ψ : Qubits d} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    measureProb ((swapTestCircuit d).eval (swapInitState φ ψ)) (swapAcceptSet d)ᶜ =
      (1 - ‖@inner ℂ _ _ φ ψ‖ ^ 2) / 2 := by
  have hcompl := measureProb_compl ((swapTestCircuit d).eval (swapInitState φ ψ)) (swapAcceptSet d)
  rw [Circuit.norm_eval, norm_sq_swapInitState, hφ, hψ, one_pow, mul_one,
    swapTest_acceptProb_eq hφ hψ] at hcompl
  linarith

/-- Reed–Solomon polynomial evaluation `p_x(a) = ∑_{j < n} x_j · a^j` over `ZMod p`. -/
@[expose] def rsEval {n p : ℕ} (x : BitString n) (a : ZMod p) : ZMod p :=
  ∑ j : Fin n, if x j then a ^ (j : ℕ) else 0

/-- Concatenate two `k`-bit strings into a `(2 * k)`-bit string. -/
private def pairBits {k : ℕ} (u v : BitString k) : BitString (2 * k) :=
  fun i => if h : i.val < k then u ⟨i.val, h⟩ else v ⟨i.val - k, by omega⟩

private theorem pairBits_injective {k : ℕ} :
    Function.Injective (fun p : BitString k × BitString k => pairBits p.1 p.2) := by
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have hi := congrFun h ⟨i.val, by omega⟩
    simp only [pairBits, i.isLt, ↓reduceDIte] at hi
    exact hi
  · have hi := congrFun h ⟨k + i.val, by omega⟩
    have hlt : ¬(k + i.val < k) := by omega
    simp only [pairBits, hlt, ↓reduceDIte] at hi
    simpa only [Nat.add_sub_cancel_left] using hi

/-- Encode an element of `ZMod p` as a `(Nat.clog 2 p)`-bit string via `BitString.indexBits`. -/
private def encodeZMod (p : ℕ) [NeZero p] (a : ZMod p) : BitString (Nat.clog 2 p) :=
  BitString.indexBits ⟨a.val, a.val_lt⟩

private theorem encodeZMod_injective (p : ℕ) [NeZero p] : Function.Injective (encodeZMod p) := by
  intro a b h
  have hfin := BitString.indexBits_injective h
  exact ZMod.val_injective p (congrArg Fin.val hfin)

/-- The **Reed–Solomon basis-index quantum fingerprint** of `x : BitString n` over `ZMod p`
(`2 * Nat.clog 2 p` qubits) [BuhrmanCleveWatrousDeWolf2001], [deWolf2019]:
`|h_x⟩ = p^(-1/2) ∑_{a ∈ ZMod p} |a⟩ |p_x(a)⟩`. -/
noncomputable def rsFingerprint {n p : ℕ} [NeZero p] (x : BitString n) :
    Qubits (2 * Nat.clog 2 p) :=
  (((Real.sqrt p)⁻¹ : ℝ) : ℂ) •
    ∑ a : ZMod p, ket (pairBits (encodeZMod p a) (encodeZMod p (rsEval x a)))

/-- **Exact inner product of Reed–Solomon fingerprints**:
`⟨h_x, h_y⟩ = #{a ∈ ZMod p | p_x(a) = p_y(a)} / p` (always real and nonnegative). -/
theorem inner_rsFingerprint_eq {n p : ℕ} [NeZero p] (x y : BitString n) :
    @inner ℂ _ _ (rsFingerprint (p := p) x) (rsFingerprint (p := p) y) =
      ((#{a : ZMod p | rsEval x a = rsEval y a} : ℕ) : ℂ) / (p : ℂ) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (NeZero.pos p)
  have hsqrt : (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * (((Real.sqrt p)⁻¹ : ℝ) : ℂ) = (p : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hp0.le, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  rw [rsFingerprint, rsFingerprint, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, ← mul_assoc, hsqrt, sum_inner]
  have hket (a : ZMod p) :
      @inner ℂ _ _ (ket (pairBits (encodeZMod p a) (encodeZMod p (rsEval x a))))
        (∑ b : ZMod p, ket (pairBits (encodeZMod p b) (encodeZMod p (rsEval y b)))) =
        if rsEval x a = rsEval y a then 1 else 0 := by
    rw [inner_sum]
    have hterm (b : ZMod p) :
        @inner ℂ _ _ (ket (pairBits (encodeZMod p a) (encodeZMod p (rsEval x a))))
          (ket (pairBits (encodeZMod p b) (encodeZMod p (rsEval y b)))) =
          if b = a ∧ rsEval x a = rsEval y a then 1 else 0 := by
      rw [ket, EuclideanSpace.inner_single_left, ket_apply]
      simp only [map_one, one_mul]
      have hiff : pairBits (encodeZMod p a) (encodeZMod p (rsEval x a)) =
          pairBits (encodeZMod p b) (encodeZMod p (rsEval y b)) ↔
          b = a ∧ rsEval x a = rsEval y a := by
        constructor
        · intro h
          have hp := pairBits_injective
            (a₁ := (encodeZMod p a, encodeZMod p (rsEval x a)))
            (a₂ := (encodeZMod p b, encodeZMod p (rsEval y b))) h
          have hab := encodeZMod_injective p (congrArg Prod.fst hp)
          have hev := encodeZMod_injective p (congrArg Prod.snd hp)
          exact ⟨hab.symm, by rw [← hab] at hev; exact hev⟩
        · rintro ⟨rfl, h⟩
          rw [h]
      exact if_congr hiff rfl rfl
    simp_rw [hterm]
    by_cases h : rsEval x a = rsEval y a <;> simp [h]
  simp_rw [hket]
  rw [Finset.sum_boole, div_eq_inv_mul]

/-- Every Reed–Solomon quantum fingerprint `rsFingerprint x` is a unit vector (`‖|h_x⟩‖ = 1`). -/
theorem norm_rsFingerprint {n p : ℕ} [NeZero p] (x : BitString n) :
    ‖rsFingerprint (p := p) x‖ = 1 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have hinner := inner_rsFingerprint_eq (p := p) x x
  rw [inner_self_eq_norm_sq_to_K] at hinner
  have hcard : #{a : ZMod p | rsEval x a = rsEval x a} = p := by simp [ZMod.card]
  rw [hcard, div_self hp0] at hinner
  have hsqR : ‖rsFingerprint (p := p) x‖ ^ 2 = 1 := by
    have hre : ((‖rsFingerprint (p := p) x‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
      rw [Complex.ofReal_pow]; exact hinner
    exact_mod_cast hre
  nlinarith [norm_nonneg (rsFingerprint (p := p) x)]

private theorem card_filter_rsEval_eq_le {n p : ℕ} [Fact p.Prime] {x y : BitString n}
    (hne : x ≠ y) :
    #{a : ZMod p | rsEval x a = rsEval y a} ≤ n - 1 := by
  let px : Polynomial (ZMod p) := ∑ j : Fin n, if x j then Polynomial.X ^ (j : ℕ) else 0
  let py : Polynomial (ZMod p) := ∑ j : Fin n, if y j then Polynomial.X ^ (j : ℕ) else 0
  have heval (z : BitString n) (a : ZMod p) :
      (∑ j : Fin n, if z j then Polynomial.X ^ (j : ℕ) else (0 : Polynomial (ZMod p))).eval a =
        rsEval z a := by
    change Polynomial.evalRingHom a
        (∑ j : Fin n, if z j then Polynomial.X ^ (j : ℕ) else 0) = rsEval z a
    rw [map_sum, rsEval]
    refine sum_congr rfl fun j _ => ?_
    cases z j <;> simp
  have hcoeff (z : BitString n) (k : ℕ) :
      (∑ j : Fin n, if z j then Polynomial.X ^ (j : ℕ) else (0 : Polynomial (ZMod p))).coeff k =
        if hk : k < n then (if z ⟨k, hk⟩ then 1 else 0) else 0 := by
    change Polynomial.lcoeff (ZMod p) k
        (∑ j : Fin n, if z j then Polynomial.X ^ (j : ℕ) else 0) = _
    rw [map_sum]
    by_cases hk : k < n
    · rw [dite_eq_left hk]
      have hterm (j : Fin n) :
          Polynomial.lcoeff (ZMod p) k
              (if z j then Polynomial.X ^ (j : ℕ) else (0 : Polynomial (ZMod p))) =
            if j = ⟨k, hk⟩ then (if z ⟨k, hk⟩ then 1 else 0) else 0 := by
        by_cases hj : j = ⟨k, hk⟩
        · subst hj; cases z ⟨k, hk⟩ <;> simp
        · have hne' : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
          cases z j <;> simp [hj, Polynomial.coeff_X_pow, Ne.symm hne']
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [dite_eq_right hk]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne' : (j : ℕ) ≠ k := fun h => hk (h ▸ j.isLt)
      cases z j <;> simp [Polynomial.coeff_X_pow, Ne.symm hne']
  have hne_poly : px ≠ py := by
    intro hEq
    apply hne
    funext j
    have hc := congrArg (fun f : Polynomial (ZMod p) => f.coeff j.val) hEq
    rw [hcoeff x j.val, hcoeff y j.val, dite_eq_left j.isLt, dite_eq_left j.isLt] at hc
    cases hx : x j <;> cases hy : y j <;> simp [hx, hy] at hc ⊢
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hne (funext fun j => Fin.elim0 j)
  have hdeg (z : BitString n) :
      (∑ j : Fin n, if z j then Polynomial.X ^ (j : ℕ) else
        (0 : Polynomial (ZMod p))).natDegree ≤ n - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    have hkn : ¬(k < n) := by omega
    rw [hcoeff z k, dite_eq_right hkn]
  have hfilt : #{a : ZMod p | rsEval x a = rsEval y a} =
      #{a : ZMod p | px.eval (id a) = py.eval (id a)} := by
    congr 1; ext a; simp [px, py, heval]
  rw [hfilt]
  exact Cslib.Code.card_filter_eval_eq_eval_le Function.injective_id (hdeg x) (hdeg y) hne_poly

/-- **Reed–Solomon fingerprint overlap bound**: distinct `n`-bit strings `x ≠ y` have
`‖⟨h_x, h_y⟩‖ ≤ (n - 1) / p`. -/
theorem norm_inner_rsFingerprint_le_of_ne {n p : ℕ} [Fact p.Prime] {x y : BitString n}
    (hne : x ≠ y) :
    ‖@inner ℂ _ _ (rsFingerprint (p := p) x) (rsFingerprint (p := p) y)‖ ≤
      ((n - 1 : ℕ) : ℝ) / (p : ℝ) := by
  rw [inner_rsFingerprint_eq, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (card_filter_rsEval_eq_le hne))
    (Nat.cast_nonneg p)

/-- **Completeness of Reed–Solomon quantum fingerprinting**: on equal inputs `x = y`, the SWAP
test accepts with probability `1`. -/
theorem rsFingerprint_swapTest_completeness {n p : ℕ} [NeZero p] (x : BitString n) :
    measureProb
      ((swapTestCircuit (2 * Nat.clog 2 p)).eval
        (swapInitState (rsFingerprint (p := p) x) (rsFingerprint (p := p) x)))
      (swapAcceptSet (2 * Nat.clog 2 p)) = 1 := by
  have hnorm := norm_rsFingerprint (p := p) x
  rw [swapTest_acceptProb_eq hnorm hnorm, inner_self_eq_norm_sq_to_K, hnorm]
  norm_num

/-- **Single-copy soundness of Reed–Solomon quantum fingerprinting**: for any prime `p ≥ 2n` and
distinct `x ≠ y`, one SWAP test on the fingerprints of `x` and `y` accepts with probability
`< 5 / 8`. -/
theorem rsFingerprint_swapTest_soundness {n p : ℕ} [Fact p.Prime] (hp : 2 * n ≤ p)
    {x y : BitString n} (hne : x ≠ y) :
    measureProb
      ((swapTestCircuit (2 * Nat.clog 2 p)).eval
        (swapInitState (rsFingerprint (p := p) x) (rsFingerprint (p := p) y)))
      (swapAcceptSet (2 * Nat.clog 2 p)) < 5 / 8 := by
  have hnormx := norm_rsFingerprint (p := p) x
  have hnormy := norm_rsFingerprint (p := p) y
  rw [swapTest_acceptProb_eq hnormx hnormy]
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hn1 : ((n - 1 : ℕ) : ℝ) / (p : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)]
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      exact hne (funext fun j => Fin.elim0 j)
    have hreal : ((n - 1 : ℕ) : ℝ) * 2 < (p : ℝ) := by exact_mod_cast (by omega : (n - 1) * 2 < p)
    linarith
  have hinner : ‖@inner ℂ _ _ (rsFingerprint (p := p) x) (rsFingerprint (p := p) y)‖ < 1 / 2 :=
    (norm_inner_rsFingerprint_le_of_ne hne).trans_lt hn1
  have hsq : ‖@inner ℂ _ _ (rsFingerprint (p := p) x) (rsFingerprint (p := p) y)‖ ^ 2 < 1 / 4 := by
    nlinarith [norm_nonneg (@inner ℂ _ _ (rsFingerprint (p := p) x) (rsFingerprint (p := p) y))]
  linarith

/-- **Reed–Solomon fingerprint parameters for `EQ_n`** (the SWAP-test analysis behind
[BuhrmanCleveWatrousDeWolf2001] §2): for every `n ≥ 1`, Bertrand's postulate supplies a prime
`p ∈ [2n, 4n]` with `6 * Nat.clog 2 p ≤ 6 * Nat.clog 2 n + 12`, such that the single-copy SWAP test
on `2 * Nat.clog 2 p`-qubit fingerprints accepts `x = y` with probability `1`, and the cube of its
acceptance probability on `x ≠ y` is `< (5 / 8) ^ 3 = 125 / 512 < 1 / 4`.

This is not the quantum SMP upper bound: no 3-copy circuit or SMP protocol object is defined, and
the three-repetition error is only the arithmetic cube of the single-copy probability (#12166). -/
theorem exists_prime_quantumFingerprint_equality {n : ℕ} (hn : 1 ≤ n) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      6 * Nat.clog 2 p ≤ 6 * Nat.clog 2 n + 12 ∧
      (∀ x : BitString n,
        measureProb
          ((swapTestCircuit (2 * Nat.clog 2 p)).eval
            (swapInitState (rsFingerprint (p := p) x) (rsFingerprint (p := p) x)))
          (swapAcceptSet (2 * Nat.clog 2 p)) = 1) ∧
      (∀ x y : BitString n, x ≠ y →
        (measureProb
          ((swapTestCircuit (2 * Nat.clog 2 p)).eval
            (swapInitState (rsFingerprint (p := p) x) (rsFingerprint (p := p) y)))
          (swapAcceptSet (2 * Nat.clog 2 p))) ^ 3 < 125 / 512) := by
  obtain ⟨p, hpPrime, hpLt, hpLe⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * n) (by omega)
  have hfact : Fact p.Prime := ⟨hpPrime⟩
  have hclog : Nat.clog 2 p ≤ Nat.clog 2 n + 2 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    calc p ≤ 2 * (2 * n) := hpLe
      _ = 2 ^ 2 * n := by ring
      _ ≤ 2 ^ 2 * 2 ^ Nat.clog 2 n :=
          Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) n)
      _ = 2 ^ (Nat.clog 2 n + 2) := by rw [← pow_add, add_comm]
  exact ⟨p, hfact, by omega, fun x => rsFingerprint_swapTest_completeness x,
    fun x y hne => (pow_lt_pow_left₀ (rsFingerprint_swapTest_soundness hpLt.le hne)
      (measureProb_nonneg _ _) three_ne_zero).trans_eq (by norm_num)⟩

end QuantumFingerprinting

end Cslib.Communication
