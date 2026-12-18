/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Circuit.Boolean.Smolensky.RankProperty
import CslibFrontier.Computability.Circuit.Boolean.ACC0.Gadgets
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Approximation
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.RankProperty.Useful
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.ZModRank
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# All-Prime Constructivity, Subexponential Usefulness, and `ZMod p` Rank Property

Building directly on `CslibFrontier.Computability.Circuit.Boolean.Smolensky.RankProperty`
(`zeroSumMatrixMod`, `rankTestMod`, `rankPropertyMod`),
`CslibFrontier.Computability.Circuit.Boolean.Smolensky.RankProperty.Useful`
(`isLarge_rankPropertyMod`, `isUseful_AC0Mod_rankPropertyMod`), and
`CslibFrontier.Computability.Circuit.Boolean.ZModRank` (`synthesis_le_rank_zmod`), this module
establishes:

* **The `ZMod p`-valued rank property (`rankTestZMod`, `rankPropertyZMod`)**: exact `≥ 1/2`
  largeness on `BitString n → ZMod p`, `AC⁰[p]` indicator-circuit rank bounds and finite
  size–depth tradeoffs, and subexponential `2 ^ (m ^ γ)` usefulness against `AC⁰[p]`
  (`subexpUseful_ZMod_AC0Mod_rankPropertyZMod`, `subexpUseful_AC0Mod_rankPropertyMod`).
* **`O_p(8 ^ n)` De Morgan constructivity and `P/poly`-naturality for every prime `p`**:
  synthesizing `rankTestZModBool` from one-hot `ZMod p` indicators in `340 * p ^ 3 * 8 ^ n` gates
  (`synthesis_rankTestZMod_of_oneHot`), deciding `truthTableTest (rankTestMod p n a)` in
  `342 * p ^ 3 * 8 ^ n` gates (`synthesis_truthTableTest_rankTestMod`), proving
  `truthTableLanguage (rankPropertyMod p) ∈ PPoly`, and combining with
  `isLarge_rankPropertyMod` and `isUseful_AC0Mod_rankPropertyMod` to obtain
  `IsNatural PPoly (rankPropertyMod p) ∧ IsUseful (AC0Mod p) (rankPropertyMod p)` for every
  prime `p` (`isNatural_PPoly_and_isUseful_AC0Mod_rankPropertyMod`).

Only De Morgan gate count is bounded (`P/poly`); depth (`NC²`) is not certified here.

## Main definitions

* `Cslib.Circuits.Boolean.Smolensky.rankTestZMod`,
  `Cslib.Circuits.Boolean.Smolensky.rankTestZModBool`,
  `Cslib.Circuits.Boolean.Smolensky.rankPropertyZMod`: the `ZMod p`-valued rank test and
  middle-slice property built on `zeroSumMatrixMod`.

## Main results

* `Cslib.Circuits.Boolean.Smolensky.pow_two_pow_le_two_mul_ncard_rankTestZMod`: exact `≥ 1/2`
  largeness of `rankTestZMod p n a` on `ZMod p`-valued functions.
* `Cslib.Circuits.Boolean.Smolensky.rankMod_zmod_mul_two_pow_le_size`,
  `Cslib.Circuits.Boolean.Smolensky.two_mul_two_pow_le_size_of_mem_rankTestZMod`,
  `Cslib.Circuits.Boolean.Smolensky.two_mul_two_pow_le_size_of_mem_rankPropertyZMod`: `AC⁰[p]`
  indicator-circuit rank bounds and quantitative `2^{Ω_p(m^{1/(2 d)})}` tradeoffs.
* `Cslib.Circuits.Boolean.Smolensky.subexpUseful_ZMod_AC0Mod_rankPropertyZMod`,
  `Cslib.Circuits.Boolean.Smolensky.subexpUseful_AC0Mod_rankPropertyMod`: subexponential
  (`∃ γ > 0`) usefulness against `AC⁰[p]` for every prime `p`.
* `Cslib.Circuits.Boolean.Smolensky.synthesis_rankTestZMod_of_oneHot`,
  `Cslib.Circuits.Boolean.Smolensky.synthesis_truthTableTest_rankTestMod`,
  `Cslib.Circuits.Boolean.Smolensky.complexity_truthTableTest_rankTestMod_le`: `O_p(8 ^ n)` De
  Morgan circuit synthesis for `rankTestZModBool` and `rankTestMod`.
* `Cslib.Circuits.Boolean.Smolensky.truthTableLanguage_rankPropertyMod_mem_PPoly`,
  `Cslib.Circuits.Boolean.Smolensky.isNatural_PPoly_rankPropertyMod`,
  `Cslib.Circuits.Boolean.Smolensky.isNatural_PPoly_and_isUseful_AC0Mod_rankPropertyMod`:
  `P/poly`-constructivity, `P/poly`-naturality, and `AC⁰[p]`-usefulness of `rankPropertyMod p` for
  every prime `p`.

## References

* [A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*][Razborov1987]
* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
* [A. A. Razborov, S. Rudich, *Natural proofs*, §3.2][RazborovRudich1997]
* [M. L. Carmosino, R. Impagliazzo, V. Kabanets, A. Kolokolova, *Learning algorithms from natural
  proofs*, Theorem 5.3][CarmosinoImpagliazzoKabanetsKolokolova2016]
-/

public section

namespace Cslib.Circuits.Boolean.Smolensky

open Finset Matrix BitString Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Circuits.Boolean.NaturalProof Filter

/-! ### `ZMod p`-valued rank test: largeness and `AC⁰[p]` indicator tradeoffs -/

section ZModRankTest

variable {p n : ℕ}

/-- The all-prime rank test on `ZMod p`-valued functions `F : BitString n → ZMod p`: accepts `F`
when `zeroSumMatrixMod p a F` has rank at least `C(n, a) / 2`. -/
def rankTestZMod (p : ℕ) [Fact p.Prime] (n a : ℕ) : Set (BitString n → ZMod p) :=
  {F | n.choose a ≤ 2 * (zeroSumMatrixMod p a F).rank}

/-- Membership in `rankTestZMod`. -/
theorem mem_rankTestZMod [Fact p.Prime] {a : ℕ} {F : BitString n → ZMod p} :
    F ∈ rankTestZMod p n a ↔ n.choose a ≤ 2 * (zeroSumMatrixMod p a F).rank := by
  exact Iff.rfl

/-- Boolean indicator of `rankTestZMod p n a`. -/
noncomputable def rankTestZModBool (p : ℕ) [Fact p.Prime] (n a : ℕ)
    (F : BitString n → ZMod p) : Bool :=
  open scoped Classical in decide (F ∈ rankTestZMod p n a)

@[simp] theorem rankTestZModBool_eq_true_iff [Fact p.Prime] {a : ℕ} {F : BitString n → ZMod p} :
    rankTestZModBool p n a F = true ↔ F ∈ rankTestZMod p n a := by
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- The `ZMod p`-valued rank property along the middle-slice level
`⌈n / 2⌉ - ⌊√(n + 1)⌋ / 10`. -/
def rankPropertyZMod (p : ℕ) [Fact p.Prime] (n : ℕ) : Set (BitString n → ZMod p) :=
  rankTestZMod p n ((n + 1) / 2 - Nat.sqrt (n + 1) / 10)

@[simp] theorem rankPropertyZMod_apply (p : ℕ) [Fact p.Prime] (n : ℕ) :
    rankPropertyZMod p n = rankTestZMod p n ((n + 1) / 2 - Nat.sqrt (n + 1) / 10) := by
  rfl

/-- **Exact `≥ 1/2` largeness on `ZMod p`-valued functions for every prime `p`**: the involution
`ψ F x := bitVal (ZMod p) (decide (weight x = n - a)) - F x` satisfies
`M(F) + M(ψ F) = (-1)^{n - a} • 1`, of full rank `C(n, a)`. -/
theorem pow_two_pow_le_two_mul_ncard_rankTestZMod [Fact p.Prime] (n a : ℕ) :
    p ^ 2 ^ n ≤ 2 * (rankTestZMod p n a).ncard := by
  let g : BitString n → ZMod p := fun x => bitVal (ZMod p) (decide (weight x = n - a))
  let ψ : (BitString n → ZMod p) → (BitString n → ZMod p) := fun F x => g x - F x
  have hψ : Function.Involutive ψ := fun F => funext fun x => by simp only [ψ, sub_sub_cancel]
  have hcover (F : BitString n → ZMod p) :
      F ∈ rankTestZMod p n a ∨ ψ F ∈ rankTestZMod p n a := by
    have hsum : zeroSumMatrixMod p a F + zeroSumMatrixMod p a (ψ F) =
        (-1 : ZMod p) ^ (n - a) • 1 := by
      rw [← zeroSumMatrixMod_add]
      have hg : (fun x => F x + ψ F x) = g := funext fun x => by simp [ψ]
      have hdec := zeroSumMatrixMod_decide_weight (ι := Fin n) p a
      rw [Fintype.card_fin] at hdec
      exact (congrArg (zeroSumMatrixMod p a) hg).trans hdec
    have hsq : ((-1 : ZMod p) ^ (n - a) • (1 : Matrix {I : Finset (Fin n) // #I = a}
        {I : Finset (Fin n) // #I = a} (ZMod p))) *
        ((-1 : ZMod p) ^ (n - a) • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow]; simp
    have hfull : n.choose a ≤ (zeroSumMatrixMod p a F + zeroSumMatrixMod p a (ψ F)).rank := by
      have h1 : (1 : Matrix {I : Finset (Fin n) // #I = a}
          {I : Finset (Fin n) // #I = a} (ZMod p)).rank = n.choose a := by
        rw [Matrix.rank_one, Fintype.card_finset_len, Fintype.card_fin]
      rw [← h1, ← hsq, ← hsum]
      exact Matrix.rank_mul_le_left _ _
    have hle :=
      hfull.trans (Cslib.ForMathlib.Matrix.rank_add_le
        (zeroSumMatrixMod p a F) (zeroSumMatrixMod p a (ψ F)))
    simp only [mem_rankTestZMod]
    omega
  have hcard := (Set.ncard_le_ncard
    (show (Set.univ : Set (BitString n → ZMod p)) ⊆ rankTestZMod p n a ∪ ψ ⁻¹' rankTestZMod p n a
      from fun F _ => hcover F) (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, ← hψ.image_eq_preimage_symm,
    Set.ncard_image_of_injective _ hψ.injective] at hcard
  omega

/-- **Rank bound for `ZMod p`-valued functions computed by `AC⁰[p]` indicator circuits**: if each
indicator `x ↦ decide (F x = c)` has an `AC⁰[p]` circuit of depth `≤ d` and size `≤ S`, then
`(zeroSumMatrixMod p a F).rank * 2 ^ r ≤ p * S * 2 ^ n` whenever `((p - 1) * r) ^ d + 2 * a < n`
and `1 ≤ r`. -/
theorem rankMod_zmod_mul_two_pow_le_size [Fact p.Prime] {F : BitString n → ZMod p} {d S : ℕ}
    (hF : ∀ c : ZMod p, ∃ C : Circuit Unbounded.extSignature n 1,
      C.Computes (Unbounded.extInterpretation (modGate p)) (single fun x => decide (F x = c)) ∧
        C.depth ≤ d ∧ C.size ≤ S)
    {r a : ℕ} (hr : 1 ≤ r) (hd : ((p - 1) * r) ^ d + 2 * a < n) :
    (zeroSumMatrixMod p a F).rank * 2 ^ r ≤ p * S * 2 ^ n := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hbase : 1 ≤ (p - 1) * r := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  choose C hCc hCd hCs using hF
  have happrox : ∀ c : ZMod p, ∃ Q ∈ lowDegree (ZMod p) (Fin n) (((p - 1) * r) ^ d),
      #(univ.filter fun x => Q x ≠ bitVal (ZMod p) (decide (F x = c))) * 2 ^ r ≤ S * 2 ^ n := by
    intro c
    obtain ⟨Q, hQ, herr⟩ := Smolensky.exists_lowDegree_approx (R := ZMod p) (p := p) hr (C c)
    have heval : ∀ x, (C c).eval (Unbounded.extInterpretation (modGate p)) x 0 =
        decide (F x = c) := fun x => congrFun (hCc c x) 0
    simp only [heval] at herr
    refine ⟨Q, lowDegree_mono (Nat.pow_le_pow_right hbase (hCd c)) hQ,
      herr.trans (Nat.mul_le_mul_right _ (hCs c))⟩
  choose Q hQ herr using happrox
  let Qsum : BitString n → ZMod p := fun x => ∑ c : ZMod p, c * Q c x
  have hQsum : Qsum ∈ lowDegree (ZMod p) (Fin n) (((p - 1) * r) ^ d) := by
    have hEq : Qsum = ∑ c : ZMod p, c • Q c := funext fun x => by
      simp only [Qsum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hEq]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ c (hQ c)
  set Ec : ZMod p → Finset (BitString n) :=
    fun c => univ.filter fun x => Q c x ≠ bitVal (ZMod p) (decide (F x = c))
  set E : Finset (BitString n) := univ.biUnion Ec
  have hagree : ∀ x ∉ E, F x - Qsum x = 0 := by
    intro x hx
    have hxc : ∀ c : ZMod p, Q c x = bitVal (ZMod p) (decide (F x = c)) := fun c => by
      by_contra hne
      exact hx (mem_biUnion.2 ⟨c, mem_univ c, mem_filter.2 ⟨mem_univ x, hne⟩⟩)
    have hQx : Qsum x = F x := by
      dsimp only [Qsum]; simp_rw [hxc]
      rw [sum_eq_single (F x)]
      · simp only [decide_true, bitVal_true, mul_one]
      · intro c _ hne; simp only [decide_eq_false hne.symm, bitVal_false, mul_zero]
      · exact fun h => (h (mem_univ _)).elim
    rw [hQx, sub_self]
  have hsub := zeroSumMatrixMod_sub p a F Qsum
  rw [zeroSumMatrixMod_eq_zero_of_mem_lowDegree hQsum (by rwa [Fintype.card_fin]), sub_zero] at hsub
  have hrank : (zeroSumMatrixMod p a F).rank ≤ #E :=
    hsub ▸ rank_zeroSumMatrixMod_le_card (E := E) hagree
  calc (zeroSumMatrixMod p a F).rank * 2 ^ r
      ≤ #E * 2 ^ r := Nat.mul_le_mul_right _ hrank
    _ ≤ (∑ c : ZMod p, #(Ec c)) * 2 ^ r := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ c : ZMod p, #(Ec c) * 2 ^ r := sum_mul _ _ _
    _ ≤ ∑ _c : ZMod p, S * 2 ^ n := sum_le_sum fun c _ => herr c
    _ = p * S * 2 ^ n := by rw [sum_const, card_univ, ZMod.card, smul_eq_mul, mul_assoc]

/-- **Size–depth tradeoff for `rankTestZMod`**: if `100 * s ^ 2 ≤ n + 1`,
`F ∈ rankTestZMod p n ((n + 1) / 2 - s)`, and each indicator of `F` has a depth-`≤ d`, size-`≤ S`
`AC⁰[p]` circuit, then `2 * 2 ^ r ≤ 5 * p * (n + 1) * S` whenever `1 ≤ r` and
`((p - 1) * r) ^ d + 2 ≤ 2 * s`. -/
theorem two_mul_two_pow_le_size_of_mem_rankTestZMod [Fact p.Prime] {s d r S : ℕ}
    (h : 100 * s ^ 2 ≤ n + 1) {F : BitString n → ZMod p}
    (hF : F ∈ rankTestZMod p n ((n + 1) / 2 - s))
    (hC : ∀ c : ZMod p, ∃ C : Circuit Unbounded.extSignature n 1,
      C.Computes (Unbounded.extInterpretation (modGate p)) (single fun x => decide (F x = c)) ∧
        C.depth ≤ d ∧ C.size ≤ S)
    (hr : 1 ≤ r) (hd : ((p - 1) * r) ^ d + 2 ≤ 2 * s) :
    2 * 2 ^ r ≤ 5 * p * (n + 1) * S := by
  have hs2 : s ≤ s ^ 2 := Nat.le_self_pow two_ne_zero s
  have hres := two_mul_two_pow_le_of_rank_bound h (mem_rankTestZMod.mp hF)
    (rankMod_zmod_mul_two_pow_le_size hC hr (by omega))
  simpa only [mul_assoc, mul_left_comm] using hres

/-- **Quantitative size–depth tradeoff for `rankPropertyZMod`**: if `F ∈ rankPropertyZMod p m` has
depth-`≤ d`, size-`≤ S` `AC⁰[p]` indicator circuits, then `2 * 2 ^ r ≤ 5 * p * (m + 1) * S`
whenever `1 ≤ r` and `100 * (((p - 1) * r) ^ d + 1) ^ 2 ≤ m + 1`. -/
theorem two_mul_two_pow_le_size_of_mem_rankPropertyZMod [Fact p.Prime] {m d r S : ℕ}
    (hr : 1 ≤ r) (hm : 100 * (((p - 1) * r) ^ d + 1) ^ 2 ≤ m + 1)
    {F : BitString m → ZMod p} (hF : F ∈ rankPropertyZMod p m)
    (hC : ∀ c : ZMod p, ∃ C : Circuit Unbounded.extSignature m 1,
      C.Computes (Unbounded.extInterpretation (modGate p)) (single fun x => decide (F x = c)) ∧
        C.depth ≤ d ∧ C.size ≤ S) :
    2 * 2 ^ r ≤ 5 * p * (m + 1) * S := by
  obtain ⟨hsq, hgap⟩ := middleSliceGap_bounds hm
  exact two_mul_two_pow_le_size_of_mem_rankTestZMod hsq
    (rankPropertyZMod_apply p m ▸ hF) hC hr (by omega)

/-! ### Subexponential usefulness against `AC⁰[p]` -/

/-- Convert natural-number polynomial bounds on `m` into the real `rpow` bounds used for
subexponential usefulness. -/
private theorem subexp_real_bounds {p k m j : ℕ} (hm_pow : 2 ^ (k + 1) * m ≤ j ^ (k + 1))
    (hsq_nat : (5 * p * (m + 1)) ^ 2 < 2 ^ j) :
    (m : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤ (j : ℝ) / 2 ∧
      (5 * p * (m + 1) : ℝ) < (2 : ℝ) ^ ((j : ℝ) / 2) := by
  refine ⟨?_, ?_⟩
  · have hpow_r : (m : ℝ) ≤ ((j : ℝ) / 2) ^ (k + 1 : ℕ) := by
      rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
      exact_mod_cast hm_pow
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    calc (m : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))
        ≤ (((j : ℝ) / 2) ^ (k + 1 : ℕ)) ^ (1 / ((k + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) hpow_r (by positivity)
      _ = (j : ℝ) / 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel hk1_pos.ne', Real.rpow_one]
  · have hsq_r : ((5 * p * (m + 1) : ℝ)) ^ (2 : ℕ) < ((2 : ℝ) ^ ((j : ℝ) / 2)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), Nat.cast_ofNat,
        div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
      exact_mod_cast hsq_nat
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_r

/-- Parameter choice via `Nat.findGreatest` for subexponential `2 ^ (m ^ γ)` usefulness against
depth-`d` `AC⁰[p]` circuits. -/
private theorem exists_subexp_param [Fact p.Prime] (d : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ m in atTop, ∃ j : ℕ, 1 ≤ j ∧
      100 * (((p - 1) * j) ^ (d + 1) + 1) ^ 2 ≤ m + 1 ∧
      (m : ℝ) ^ γ ≤ (j : ℝ) / 2 ∧
      (5 * p * (m + 1) : ℝ) < (2 : ℝ) ^ ((j : ℝ) / 2) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let k : ℕ := 2 * (d + 1)
  refine ⟨1 / ((k + 1 : ℕ) : ℝ), by positivity, ?_⟩
  have hpoly : PolynomiallyBounded fun j => (2005 * p * ((p - 1) * (j + 1)) ^ k) ^ 2 := by
    fun_prop
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hpoly.eventually_lt_two_pow
  let L : ℕ := max L₀ (max 2 (2 ^ (k + 1) * 401 * (2 * (p - 1)) ^ k))
  filter_upwards [eventually_ge_atTop (100 * (((p - 1) * L) ^ (d + 1) + 1) ^ 2 + L)] with m hm
  set j := Nat.findGreatest (fun r => 100 * (((p - 1) * r) ^ (d + 1) + 1) ^ 2 ≤ m + 1) m with hj
  have hPL : 100 * (((p - 1) * L) ^ (d + 1) + 1) ^ 2 ≤ m + 1 := by omega
  have hLj : L ≤ j := Nat.le_findGreatest (by omega) hPL
  have hj1 : 1 ≤ j := le_trans (le_trans (by omega : 1 ≤ 2) (le_max_left 2 _))
    (le_trans (le_max_right L₀ _) hLj)
  have hjm : 100 * (((p - 1) * j) ^ (d + 1) + 1) ^ 2 ≤ m + 1 := by
    rw [hj]
    exact Nat.findGreatest_spec
      (P := fun r => 100 * (((p - 1) * r) ^ (d + 1) + 1) ^ 2 ≤ m + 1) (m := L) (by omega) hPL
  have hQ : m + 1 ≤ 100 * (((p - 1) * (j + 1)) ^ (d + 1) + 1) ^ 2 + 1 := by
    rcases Nat.lt_or_ge j m with hlt | hge
    · have := Nat.findGreatest_is_greatest
        (P := fun r => 100 * (((p - 1) * r) ^ (d + 1) + 1) ^ 2 ≤ m + 1)
        (n := m) (k := j + 1) (by rw [← hj]; omega) (by omega)
      simp only [not_le] at this; omega
    · have h1 : j + 1 ≤ ((p - 1) * (j + 1)) ^ (d + 1) :=
        (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_self_pow (by omega) _)
      have h2 : ((p - 1) * (j + 1)) ^ (d + 1) + 1 ≤ (((p - 1) * (j + 1)) ^ (d + 1) + 1) ^ 2 :=
        Nat.le_self_pow (by omega) _
      omega
  have hm_le : m + 1 ≤ 401 * ((p - 1) * (j + 1)) ^ k := by
    set w := ((p - 1) * (j + 1)) ^ (d + 1)
    have hw1 : 1 ≤ w := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (Nat.succ_pos j))
    have h100 : 100 * (w + 1) ^ 2 + 1 ≤ 401 * (w * w) := by nlinarith
    exact hQ.trans (h100.trans_eq (by dsimp only [w, k]; rw [← pow_add, two_mul]))
  have hm_pow : 2 ^ (k + 1) * m ≤ j ^ (k + 1) := by
    have hj_big : 2 ^ (k + 1) * 401 * (2 * (p - 1)) ^ k ≤ j :=
      (le_max_right 2 _).trans ((le_max_right L₀ _).trans hLj)
    have hj_add : (p - 1) * (j + 1) ≤ (2 * (p - 1)) * j := by nlinarith
    calc 2 ^ (k + 1) * m
        ≤ 2 ^ (k + 1) * (401 * ((p - 1) * (j + 1)) ^ k) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 ^ (k + 1) * (401 * ((2 * (p - 1)) * j) ^ k) := by gcongr
      _ = (2 ^ (k + 1) * 401 * (2 * (p - 1)) ^ k) * j ^ k := by rw [Nat.mul_pow]; ring
      _ ≤ j * j ^ k := Nat.mul_le_mul_right _ hj_big
      _ = j ^ (k + 1) := by rw [pow_succ']
  have hsq_nat : (5 * p * (m + 1)) ^ 2 < 2 ^ j := by
    have h1 : 5 * p * (m + 1) ≤ 2005 * p * ((p - 1) * (j + 1)) ^ k := by
      calc 5 * p * (m + 1) ≤ 5 * p * (401 * ((p - 1) * (j + 1)) ^ k) := by gcongr
        _ = 2005 * p * ((p - 1) * (j + 1)) ^ k := by ring
    exact (Nat.pow_le_pow_left h1 2).trans_lt (hL₀ j ((le_max_left L₀ _).trans hLj))
  exact ⟨j, hj1, hjm, subexp_real_bounds hm_pow hsq_nat⟩

/-- **Subexponential usefulness of `rankPropertyZMod` against `AC⁰[p]` indicator circuits**
(for every prime `p` and depth `d`): there exists `γ > 0` such that eventually no `ZMod p`-valued
function whose value indicators have depth-`≤ d`, size-`≤ 2 ^ (m ^ γ)` `AC⁰[p]` circuits lies in
`rankPropertyZMod p m`. -/
theorem subexpUseful_ZMod_AC0Mod_rankPropertyZMod [Fact p.Prime] (d : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ m in atTop,
      ∀ (F : BitString m → ZMod p) (S : ℕ),
        (S : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ γ) →
        (∀ c : ZMod p, ∃ C : Circuit Unbounded.extSignature m 1,
          C.Computes (Unbounded.extInterpretation (modGate p)) (single fun x => decide (F x = c)) ∧
            C.depth ≤ d ∧ C.size ≤ S) →
        F ∉ rankPropertyZMod p m := by
  obtain ⟨γ, hγ, hEv⟩ := exists_subexp_param (p := p) d
  refine ⟨γ, hγ, hEv.mono fun m ⟨j, hj1, hjm, hm_gamma_le, hfac_lt⟩ F S hS hC hF => ?_⟩
  have hC' : ∀ c : ZMod p, ∃ C : Circuit Unbounded.extSignature m 1,
      C.Computes (Unbounded.extInterpretation (modGate p)) (single fun x => decide (F x = c)) ∧
        C.depth ≤ d + 1 ∧ C.size ≤ S := fun c =>
    let ⟨C, hc, hd, hs⟩ := hC c; ⟨C, hc, hd.trans (Nat.le_succ d), hs⟩
  have htrade_r : (2 : ℝ) * (2 : ℝ) ^ j ≤ (5 * p * (m + 1) : ℝ) * (S : ℝ) := by
    exact_mod_cast two_mul_two_pow_le_size_of_mem_rankPropertyZMod hj1 hjm hF hC'
  have hS' : (S : ℝ) ≤ (2 : ℝ) ^ ((j : ℝ) / 2) :=
    hS.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_gamma_le)
  have hprod_lt : (5 * p * (m + 1) : ℝ) * (S : ℝ) < (2 : ℝ) ^ j := by
    calc (5 * p * (m + 1) : ℝ) * (S : ℝ)
        ≤ (5 * p * (m + 1) : ℝ) * (2 : ℝ) ^ ((j : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hS' (by positivity)
      _ < (2 : ℝ) ^ ((j : ℝ) / 2) * (2 : ℝ) ^ ((j : ℝ) / 2) :=
          mul_lt_mul_of_pos_right hfac_lt (by positivity)
      _ = (2 : ℝ) ^ (j : ℝ) := by rw [← Real.rpow_add (by norm_num), add_halves]
      _ = (2 : ℝ) ^ j := Real.rpow_natCast 2 j
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  linarith

/-- **Subexponential usefulness of `rankPropertyMod p` against `AC⁰[p]` for every prime `p`**:
derived directly from `subexpUseful_ZMod_AC0Mod_rankPropertyZMod` at depth `d + 1` using indicator
circuits `G`, `¬G`, and `false`. -/
theorem subexpUseful_AC0Mod_rankPropertyMod [Fact p.Prime] (d : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ ℓ in atTop,
      ∀ G : Circuit Unbounded.extSignature ℓ 1, G.depth ≤ d →
        (G.size : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) ^ γ) →
        ∀ F ∈ rankPropertyMod p ℓ,
          ¬ G.Computes (Unbounded.extInterpretation (modGate p)) (single F) := by
  obtain ⟨γ₀, hγ₀, hEv⟩ := subexpUseful_ZMod_AC0Mod_rankPropertyZMod (p := p) (d + 1)
  let γ : ℝ := γ₀ / 2
  have hγ : 0 < γ := half_pos hγ₀
  have htend : Tendsto (fun ℓ : ℕ => (ℓ : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hEv, htend.eventually (eventually_ge_atTop (2 : ℝ)), eventually_ge_atTop 1]
    with ℓ hZMod hℓγ hℓ1 G hGd hGs F hf hGc
  have hS_le : ((G.size + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) ^ γ₀) := by
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) ^ γ) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hexp_le : (ℓ : ℝ) ^ γ + 1 ≤ (ℓ : ℝ) ^ γ₀ := by
      have hsq : (ℓ : ℝ) ^ γ * (ℓ : ℝ) ^ γ = (ℓ : ℝ) ^ γ₀ := by
        rw [← Real.rpow_add (by exact_mod_cast hℓ1)]; congr 1; dsimp only [γ]; ring
      nlinarith
    calc ((G.size + 1 : ℕ) : ℝ) = (G.size : ℝ) + 1 := by push_cast; rfl
      _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) ^ γ) + (2 : ℝ) ^ ((ℓ : ℝ) ^ γ) := add_le_add hGs hpow_ge1
      _ = (2 : ℝ) ^ ((ℓ : ℝ) ^ γ + 1) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) ^ γ₀) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hF_zmod : (fun x => bitVal (ZMod p) (F x)) ∈ rankPropertyZMod p ℓ := by
    rw [rankPropertyMod_apply, mem_rankTestMod] at hf
    rwa [rankPropertyZMod_apply, mem_rankTestZMod]
  refine hZMod (fun x => bitVal (ZMod p) (F x)) (G.size + 1) hS_le (fun c => ?_) hF_zmod
  by_cases hc1 : c = 1
  · subst hc1
    refine ⟨G, fun x => funext fun o => ?_, hGd.trans (Nat.le_succ d), Nat.le_succ _⟩
    have hFx := congrFun (hGc x) o
    rw [hFx, single_apply, single_apply]
    cases F x <;> simp [bitVal, zero_ne_one]
  · by_cases hc0 : c = 0
    · subst hc0
      let notG : Circuit Unbounded.extSignature ℓ 1 :=
        (Circuit.oneGate (σ := Unbounded.extSignature) (.ac .not) fun _ => 0).comp G
      refine ⟨notG, fun x => funext fun o => ?_, ?_, ?_⟩
      · have hFx := congrFun (hGc x) 0
        simp only [notG, Circuit.eval_comp, Circuit.eval_oneGate, Unbounded.extInterpretation,
          Unbounded.interpretation, single_apply]
        rw [hFx, single_apply]
        cases F x <;> simp [bitVal, one_ne_zero]
      · exact (Circuit.depth_comp_le _ _).trans (by simp only [Circuit.depth_oneGate]; omega)
      · simp only [notG, Circuit.size_comp, Circuit.size_oneGate]; omega
    · refine ⟨Unbounded.constCircuit Unbounded.toExt false, fun x => funext fun o => ?_, ?_, ?_⟩
      · simp only [Unbounded.eval_constCircuit, single_apply]
        cases F x <;> simp [bitVal, Ne.symm hc0, Ne.symm hc1]
      · exact (Unbounded.depth_constCircuit_le false).trans (by omega)
      · simp only [Unbounded.size_constCircuit]; omega

end ZModRankTest

/-! ### `O_p(8 ^ n)` De Morgan constructivity and `P/poly`-naturality of `rankPropertyMod p` -/

section ZModConstructivity

private noncomputable def subsetEquivMod (n a : ℕ) :
    {I : Finset (Fin n) // #I = a} ≃ Fin (n.choose a) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])

/-- One-hot modular addition of two `ZMod p` values given their one-hot indicator families:
costs `p * (2 * p + 1)` gates. -/
private theorem synthesis_oneHot_add {p N : ℕ} [Fact p.Prime] {s : Set (BooleanFunction N)}
    (f g : BitString N → ZMod p)
    (hf : ∀ v : ZMod p, (fun x => decide (f x = v)) ∈ s)
    (hg : ∀ v : ZMod p, (fun x => decide (g x = v)) ∈ s) :
    Synthesis interpretation s
      (Set.range fun v : ZMod p => fun x => decide (f x + g x = v)) (p * (2 * p + 1)) := by
  have hstep : ∀ v : ZMod p,
      Synthesis interpretation s {fun x => decide (f x + g x = v)} (2 * p + 1) := by
    intro v
    have h := Synthesis.exists_mem (univ : Finset (ZMod p))
      (fun a x => decide (f x = a) && decide (g x = v - a)) (fun _ => 1) fun a _ =>
        (Synthesis.of_mem (hf a)).and (Synthesis.of_mem (hg (v - a)))
    refine (Synthesis.congr_iff h fun x => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
    · simp only [decide_eq_true_eq, mem_univ, true_and, Bool.and_eq_true]
      exact ⟨fun ⟨_, ha, hg'⟩ => by rw [ha, hg', add_sub_cancel],
        fun hfg => ⟨f x, rfl, by rw [← hfg, add_sub_cancel_left]⟩⟩
    · simp only [sum_const, card_univ, ZMod.card, smul_eq_mul]
      omega
  refine (Synthesis.family (fun v x => decide (f x + g x = v)) (fun _ => 2 * p + 1) hstep).mono
    Set.Subset.rfl Set.Subset.rfl ?_
  simp only [sum_const, card_univ, ZMod.card, smul_eq_mul, le_refl]

/-- One-hot indicators of a finite `ZMod p` sum `∑ t ∈ T, sgn t * F t`, built by folding
`synthesis_oneHot_add`, costing `#T * (p * (2 * p + 1)) + p` gates on top of the one-hot
indicators of `F`. -/
private theorem synthesis_oneHot_signed_sum {p N : ℕ} [Fact p.Prime] {α : Type*}
    {s : Set (BooleanFunction N)} (T : Finset α) (sgn : α → ZMod p) (hsgn : ∀ t, IsUnit (sgn t))
    (F : α → BitString N → ZMod p)
    (hF : ∀ t ∈ T, ∀ v : ZMod p, (fun x => decide (F t x = v)) ∈ s) :
    Synthesis interpretation s
      (Set.range fun v : ZMod p => fun x => decide (∑ t ∈ T, sgn t * F t x = v))
      (#T * (p * (2 * p + 1)) + p) := by
  classical
  induction T using Finset.induction with
  | empty =>
    refine (Synthesis.family (fun v (_ : BitString N) => decide ((0 : ZMod p) = v))
      (fun _ => 1) fun v => Synthesis.const _).mono Set.Subset.rfl ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨v, funext fun x => by simp only [sum_empty]; exact decide_eq_decide.mpr Iff.rfl⟩
    · simp only [sum_const, card_univ, ZMod.card, smul_eq_mul, mul_one, card_empty, zero_mul,
        zero_add, le_refl]
  | @insert t₀ T ht₀ ih =>
    have hT := ih (fun t ht => hF t (mem_insert_of_mem ht))
    set s₁ := s ∪ Set.range fun v : ZMod p => fun x => decide (∑ t ∈ T, sgn t * F t x = v)
    have hterm : ∀ v : ZMod p, (fun x => decide (sgn t₀ * F t₀ x = v)) ∈ s₁ := by
      intro v
      obtain ⟨u, hu⟩ := hsgn t₀
      have heq : (fun x => decide (sgn t₀ * F t₀ x = v)) =
          fun x => decide (F t₀ x = ↑u⁻¹ * v) := funext fun x => by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, ← hu]
        exact ⟨fun h => by rw [← h, ← mul_assoc, Units.inv_mul, one_mul],
          fun h => by rw [h, ← mul_assoc, Units.mul_inv, one_mul]⟩
      rw [heq]
      exact Or.inl (hF t₀ (mem_insert_self t₀ T) _)
    have hadd := synthesis_oneHot_add (s := s₁)
      (fun x => sgn t₀ * F t₀ x) (fun x => ∑ t ∈ T, sgn t * F t x)
      hterm (fun v => Or.inr ⟨v, rfl⟩)
    refine (hT.trans hadd).mono Set.Subset.rfl ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨v, funext fun x => by dsimp only; rw [sum_insert ht₀]⟩
    · rw [card_insert_of_notMem ht₀]; ring_nf; exact le_rfl

/-- **Unified `O_p(8 ^ n)` De Morgan synthesis of `rankTestZModBool`**: given any ambient set `s`
containing the one-hot indicators `x ↦ decide (G x y = v)` for every point `y : BitString n` and
`v : ZMod p`, deciding `rankTestZModBool p n a (G x)` costs at most `340 * p ^ 3 * 8 ^ n` De
Morgan gates. -/
theorem synthesis_rankTestZMod_of_oneHot {p N n a : ℕ} [Fact p.Prime]
    {s : Set (BooleanFunction N)} (G : BitString N → BitString n → ZMod p)
    (hG : ∀ (y : BitString n) (v : ZMod p), (fun x => decide (G x y = v)) ∈ s) :
    Synthesis interpretation s
      {fun x => rankTestZModBool p n a (G x)}
      (340 * p ^ 3 * 8 ^ n) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set M := n.choose a
  set e := subsetEquivMod n a
  let mat : BitString N → Matrix (Fin M) (Fin M) (ZMod p) :=
    fun x => (zeroSumMatrixMod p a (G x)).reindex e e
  have hrank : ∀ x, (mat x).rank = (zeroSumMatrixMod p a (G x)).rank :=
    fun x => Matrix.rank_reindex e e _
  let S : Fin M × Fin M → Finset (BitString n) := fun ij =>
    univ.filter fun y => ∀ k ∈ (e.symm ij.1).val ∪ (e.symm ij.2).val, y k = false
  have hentries : Synthesis interpretation s (entryOneHot mat)
      (M * M * (2 ^ n * (p * (2 * p + 1)) + p)) := by
    have hall := Synthesis.iUnion (I := interpretation) (s := s)
      (fun ij : Fin M × Fin M =>
        Set.range fun v : ZMod p => fun x => decide (mat x ij.1 ij.2 = v))
      (fun _ => 2 ^ n * (p * (2 * p + 1)) + p) fun ij => by
        have hsum := synthesis_oneHot_signed_sum (s := s) (S ij)
          (fun y => (-1 : ZMod p) ^ weight y)
          (fun y => isUnit_one.neg.pow (weight y))
          (fun y x => G x y) (fun y _ v => hG y v)
        refine hsum.mono Set.Subset.rfl ?_ ?_
        · rintro _ ⟨v, rfl⟩
          refine ⟨v, funext fun x => ?_⟩
          simp only [mat, Matrix.reindex_apply, Matrix.submatrix_apply, zeroSumMatrixMod_apply]
          congr 2
          exact sum_congr (by ext; simp [S]) fun _ _ => rfl
        · have hS : #(S ij) ≤ 2 ^ n := (card_filter_le _ _).trans (by simp [BitString])
          gcongr
    refine hall.mono Set.Subset.rfl ?_ ?_
    · intro f hf
      obtain ⟨i, l, v, rfl⟩ := mem_entryOneHot.mp hf
      exact Set.mem_iUnion.2 ⟨(i, l), ⟨v, rfl⟩⟩
    · simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, le_refl]
  have hgj := synthesis_le_rank_zmod_of_synthesis mat hentries ((M + 1) / 2)
  refine (Synthesis.congr_iff hgj fun x => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
  · rw [decide_eq_true_iff, rankTestZModBool_eq_true_iff, mem_rankTestZMod, hrank]
    omega
  · have hM : M ≤ 2 ^ n := Nat.choose_le_two_pow n a
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h8 : 8 ^ n = 2 ^ n * 2 ^ n * 2 ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
    rw [h8]
    have hp_bound : p * (2 * p + 1) + p ≤ 4 * p ^ 3 := by
      have hp_sq : 4 ≤ p ^ 2 := by nlinarith
      have : p * (2 * p + 1) + p = 2 * p ^ 2 + 2 * p := by ring
      nlinarith
    have hterm1 : M * M * (2 ^ n * (p * (2 * p + 1)) + p) ≤
        4 * p ^ 3 * (2 ^ n * 2 ^ n * 2 ^ n) := by
      have h1 : 2 ^ n * (p * (2 * p + 1)) + p ≤ 2 ^ n * (p * (2 * p + 1) + p) := by nlinarith
      calc M * M * (2 ^ n * (p * (2 * p + 1)) + p)
          ≤ 2 ^ n * 2 ^ n * (2 ^ n * (p * (2 * p + 1) + p)) := by gcongr
        _ ≤ 2 ^ n * 2 ^ n * (2 ^ n * (4 * p ^ 3)) := by gcongr
        _ = 4 * p ^ 3 * (2 ^ n * 2 ^ n * 2 ^ n) := by ring
    have hterm2 : 14 * p ^ 3 * (M + 1) * (M + 1) * (M + M + 1) ≤
        336 * p ^ 3 * (2 ^ n * 2 ^ n * 2 ^ n) := by
      calc 14 * p ^ 3 * (M + 1) * (M + 1) * (M + M + 1)
          ≤ 14 * p ^ 3 * (2 ^ n + 2 ^ n) * (2 ^ n + 2 ^ n) * (2 ^ n + 2 ^ n + 2 ^ n) := by gcongr
        _ = 168 * p ^ 3 * (2 ^ n * 2 ^ n * 2 ^ n) := by ring
        _ ≤ 336 * p ^ 3 * (2 ^ n * 2 ^ n * 2 ^ n) := by gcongr; norm_num
    linarith [hterm1, hterm2]

/-- **Constructivity of `rankTestMod p n a`**: De Morgan circuits of size at most
`342 * p ^ 3 * 8 ^ n` decide `truthTableTest (rankTestMod p n a)` from truth tables. -/
theorem synthesis_truthTableTest_rankTestMod {p : ℕ} [Fact p.Prime] (n a : ℕ) :
    Synthesis interpretation (inputs (2 ^ n))
      {truthTableTest (rankTestMod p n a)} (342 * p ^ 3 * 8 ^ n) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let G : BitString (2 ^ n) → BitString n → ZMod p :=
    fun T y => bitVal (ZMod p) ((MCSP.truthTable n).symm T y)
  have hneg : Synthesis interpretation (inputs (2 ^ n))
      (Set.range fun j : Fin (2 ^ n) => fun T : BitString (2 ^ n) => !T j) (2 ^ n) := by
    refine (Synthesis.family (fun j (T : BitString (2 ^ n)) => !T j) (fun _ => 1) fun j =>
      (Synthesis.of_mem (s := inputs (2 ^ n)) ⟨j, rfl⟩).not).mono Set.Subset.rfl Set.Subset.rfl ?_
    simp
  have hprep : Synthesis interpretation (inputs (2 ^ n))
      ((Set.range fun j : Fin (2 ^ n) => fun T : BitString (2 ^ n) => !T j) ∪
        {fun _ : BitString (2 ^ n) => false}) (2 ^ n + 1) :=
    hneg.comp (Synthesis.const false)
  have hOH : ∀ (y : BitString n) (v : ZMod p),
      (fun T : BitString (2 ^ n) => decide (G T y = v)) ∈
        inputs (2 ^ n) ∪
          ((Set.range fun j : Fin (2 ^ n) => fun T : BitString (2 ^ n) => !T j) ∪
            {fun _ : BitString (2 ^ n) => false}) := by
    intro y v
    by_cases hv0 : v = 0
    · subst hv0
      refine Or.inr (Or.inl ⟨BitString.equivFin n y, funext fun T => ?_⟩)
      simp only [G, MCSP.truthTable_symm_apply]
      rcases Bool.eq_false_or_eq_true (T (BitString.equivFin n y)) with h | h <;> simp [h]
    · by_cases hv1 : v = 1
      · subst hv1
        refine Or.inl ⟨BitString.equivFin n y, funext fun T => ?_⟩
        simp only [G, MCSP.truthTable_symm_apply]
        rcases Bool.eq_false_or_eq_true (T (BitString.equivFin n y)) with h | h <;> simp [h]
      · refine Or.inr (Or.inr (Set.mem_singleton_iff.2 (funext fun T => ?_)))
        simp only [G, MCSP.truthTable_symm_apply]
        rcases Bool.eq_false_or_eq_true (T (BitString.equivFin n y)) with h | h <;>
          simp [h, Ne.symm hv0, Ne.symm hv1]
  have h := hprep.trans (synthesis_rankTestZMod_of_oneHot (p := p) (a := a) G hOH)
  refine (Synthesis.congr_iff h fun T => ?_).mono Set.Subset.rfl Set.Subset.rfl ?_
  · rw [rankTestZModBool_eq_true_iff, truthTableTest_eq_true_iff, mem_rankTestMod, mem_rankTestZMod]
  · have h2le8 : 2 ^ n ≤ 8 ^ n := Nat.pow_le_pow_left (by norm_num) n
    have h1le8 : 1 ≤ 8 ^ n := Nat.one_le_pow n 8 (by norm_num)
    have hp3 : 8 ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
    nlinarith

/-- Circuit complexity of `truthTableTest (rankTestMod p n a)` is at most
`342 * p ^ 3 * 8 ^ n`. -/
theorem complexity_truthTableTest_rankTestMod_le {p : ℕ} [Fact p.Prime] (n a : ℕ) :
    complexity interpretation (single (truthTableTest (rankTestMod p n a))) ≤
      342 * p ^ 3 * 8 ^ n :=
  (synthesis_truthTableTest_rankTestMod (p := p) n a).complexity_le

/-- **Constructivity in `P/poly`**: `truthTableLanguage (rankPropertyMod p) ∈ PPoly` for every
prime `p`. -/
theorem truthTableLanguage_rankPropertyMod_mem_PPoly (p : ℕ) [Fact p.Prime] :
    truthTableLanguage (rankPropertyMod p) ∈ PPoly :=
  truthTableLanguage_mem_PPoly_of_synthesis _ (cost := fun N => 342 * p ^ 3 * N ^ 3)
    ((PolynomiallyBounded.const (342 * p ^ 3)).mul (PolynomiallyBounded.id.pow 3)) fun n => by
      rw [rankPropertyMod_apply]
      exact (synthesis_truthTableTest_rankTestMod (p := p) n
        ((n + 1) / 2 - Nat.sqrt (n + 1) / 10)).mono Set.Subset.rfl Set.Subset.rfl
        (le_of_eq (by rw [← pow_mul, mul_comm n 3, pow_mul]; norm_num))

/-- **`rankPropertyMod p` is `P/poly`-natural for every prime `p`.** -/
theorem isNatural_PPoly_rankPropertyMod (p : ℕ) [Fact p.Prime] :
    IsNatural PPoly (rankPropertyMod p) :=
  ⟨rankPropertyMod p, fun _ => le_rfl, isLarge_rankPropertyMod p,
    truthTableLanguage_rankPropertyMod_mem_PPoly p⟩

/-- **All-prime natural property useful against `AC⁰[p]`**: `rankPropertyMod p` is `P/poly`-natural
and useful against `AC0Mod p` for every prime `p` [Razborov1987] [Smolensky1987]
[RazborovRudich1997] [CarmosinoImpagliazzoKabanetsKolokolova2016]. -/
theorem isNatural_PPoly_and_isUseful_AC0Mod_rankPropertyMod (p : ℕ) [Fact p.Prime] :
    IsNatural PPoly (rankPropertyMod p) ∧ IsUseful (AC0Mod p) (rankPropertyMod p) :=
  ⟨isNatural_PPoly_rankPropertyMod p, isUseful_AC0Mod_rankPropertyMod p⟩

end ZModConstructivity

end Cslib.Circuits.Boolean.Smolensky
