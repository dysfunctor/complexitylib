/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrapNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.LargePrecisionNoise
public import CslibFrontier.Crypto.Computational.RLWE.TFHE.VerticalPacking
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Init
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Crypto.Computational.RLWE.TFHE.SubGaussian
import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Noise
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.SubGaussian
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Probabilistic Decoding-Error Games and Sub-Gaussian Tails for TFHE Vertical Packing

Companion to `CslibFrontier.Crypto.Computational.RLWE.TFHE.VerticalPacking`,
`CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrapNoise`, and
`CslibFrontier.Crypto.Computational.RLWE.TFHE.LargePrecisionNoise`, defining probabilistic
decoding-error games, union bounds, independent sub-Gaussian key-tail specializations, and exact
`= 1` half-modulus shift sharpness for encrypted-selector vertical packing (`verticalPack`,
following [ChillottiGamaGeorgievaIzabachene2017], ePrint 2017/430, §3.1, Algorithm 5, PDF p. 16)
and vertically packed without-padding programmable bootstrapping (`wopPBSVertical`, following
[BergeratBoudiBourgerieChillottiLigierOrfilaTap2023], ePrint 2022/704, §4.2.1, Algorithm 3,
PDF p. 72; background: [ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013],
[Hoeffding1963], [Vershynin2018]):

1. **Encrypted-selector vertical packing** (`verticalPackDecodeErrorGame`,
   `succProbability_verticalPackDecodeErrorGame_le`,
   `succProbability_verticalPackDecodeErrorGame_le_of_subgaussian`,
   `succProbability_verticalPackDecodeErrorGame_halfModulus_eq_one`): samples `s_in`, `S`, one
   shared `cbk ← circuitBootKeyLaw`, and `k_hi + k_lo` independent LWE selector ciphertexts
   encrypting `bitsLo : BitString k_lo` and `bitsHi : BitString k_hi`, evaluates
   `circuitBootstrap` and `verticalPack` over `2 ^ k_hi` packed trivial leaves, and checks
   `ZMod.modulusSwitch p_out` against `outMsg`. The union bound amortizes the shared `cbk` once
   across all `k_hi + k_lo` selectors and collapses to `0` (dropping all key, selector, and modulus
   tails) whenever `(k_hi = 0 ∧ k_lo = 0) ∨ p_out = 1`. Shifting any single selector
   `lvl₀ : Fin (k_hi + k_lo)` by `q / 2` forces failure probability `1`.
2. **Vertically packed WoP-PBS** (`wopPBSVerticalDecodeErrorGame`,
   `succProbability_wopPBSVerticalDecodeErrorGame_le`,
   `succProbability_wopPBSVerticalDecodeErrorGame_le_of_subgaussian`,
   `succProbability_wopPBSVerticalDecodeErrorGame_shift_eq_one`): reuses `wopPBSEvalKeyLaw`,
   `toOuterMeasure_wopPBSEvalKeyLaw_bind_le`, `toOuterMeasure_wopPBSEvalKeyLaw_shift_false_zero`,
   and `wopPBSVertical`. The
   seven-tail union bound collapses to `0` (dropping all seven tails) whenever
   `(k_hi = 0 ∧ k_lo = 0) ∨ p_out = 1`, and for `1 ≤ k_hi + k_lo` and `Odd q` a `q / 2` input shift
   flips the most significant bit of `m` and forces failure probability `1`.

## Scope

* **Boundary regimes and essential instances**: all six main theorems derive `NeZero d` from
  `hlo : 2 ^ k_lo ≤ d` and keep essential `[NeZero p_out]` (at `p_out = 0`, `ZMod.modulusSwitch 0`
  is identically `0` while `ZMod 0 = ℤ` is nontrivial). The four `_le` and `_le_of_subgaussian`
  theorems keep `[NeZero q]` (required by the game definitions where `hq_odd` is guarded), whereas
  both `_eq_one` theorems derive `NeZero q` from unguarded `hq_odd : Odd q`. In both `_le` and
  `_le_of_subgaussian` theorems, the upper bound is `0` whenever
  `¬ ((k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1)`, dropping all key, selector, input, and modulus tails
  (at `p_out = 1`, `ZMod 1` is a `Subsingleton`, so even `htable` and `hdec` are dropped; for
  `wopPBSVertical`, `hdec` also drops `wopPBSNoiseBound` and `B_ks` at `k_hi = k_lo = 0`).
* **Zero-proxy convention**: the sub-Gaussian specializations impose no positivity premise on
  `(σ_bk, σ_pm, σ_pb, σ_ks : ℝ≥0)`; at `σ = 0`, Lean's division gives `-t ^ 2 / 0 = 0`, reducing
  each per-coordinate tail to the trivial bound `2 * exp 0 = 2`.
* **Relation to sibling modules and differences from literature**: all bounds lift the
  deterministic worst-case guarantees of `verticalPack_correct` and `wopPBSVertical_decode_correct`
  with independent randomness conditional on `(s_in, S)`. Unlike
  `CslibFrontier.Crypto.Computational.RLWE.TFHE.CircuitBootstrapNoise` (flat `2 ^ k`-leaf
  `cmuxTree`) and `CslibFrontier.Crypto.Computational.RLWE.TFHE.LargePrecisionNoise` (flat
  `2 ^ p`-leaf `wopPBS`), both games here use `2 ^ k_hi` packed degree-`d` trivial leaves for
  `2 ^ (k_hi + k_lo)` entries. Variance-based noise bounds, computational hardness assumptions,
  circular security, and runtime certificates are outside scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.verticalPackDecodeErrorGame`: encrypted-selector vertical-packing
  decoding-error game sharing one `CircuitBootKey` across all `k_hi + k_lo` selectors.
* `Cslib.Crypto.RLWE.TFHE.wopPBSVerticalDecodeErrorGame`: probabilistic decoding-error game for
  `wopPBSVertical` over arbitrary lookup tables `table : Fin (2 ^ (k_hi + k_lo)) → ZMod q`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.succProbability_verticalPackDecodeErrorGame_le`: amortized shared-key
  union bound on `verticalPackDecodeErrorGame`, equal to `0` at `k_hi = k_lo = 0` or `p_out = 1`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_verticalPackDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian key-tail specialization of
  `succProbability_verticalPackDecodeErrorGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_verticalPackDecodeErrorGame_halfModulus_eq_one`: exact
  `= 1` failure of `verticalPackDecodeErrorGame` when any single selector
  `lvl₀ : Fin (k_hi + k_lo)` is shifted by `q / 2`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_wopPBSVerticalDecodeErrorGame_le`: seven-tail union bound
  on `wopPBSVerticalDecodeErrorGame`, equal to `0` at `k_hi = k_lo = 0` or `p_out = 1`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_wopPBSVerticalDecodeErrorGame_le_of_subgaussian`:
  independent sub-Gaussian key-tail specialization of
  `succProbability_wopPBSVerticalDecodeErrorGame_le`.
* `Cslib.Crypto.RLWE.TFHE.succProbability_wopPBSVerticalDecodeErrorGame_shift_eq_one`: exact `= 1`
  failure of `wopPBSVerticalDecodeErrorGame` for `1 ≤ k_hi + k_lo` under an odd-`q` half-modulus
  shift `q / 2`.

## References

Background references only; game formulations follow the constructions in
[ChillottiGamaGeorgievaIzabachene2017] and [BergeratBoudiBourgerieChillottiLigierOrfilaTap2023].

* [Loris Bergerat, Anas Boudi, Quentin Bourgerie, Ilaria Chillotti, Damien Ligier, Jean-Baptiste
  Orfila, and Samuel Tap, *Parameter Optimization & Larger Precision for (T)FHE*, Journal of
  Cryptology, vol. 36, 2023, Article 28; Cryptology ePrint Archive, Report
  2022/704][BergeratBoudiBourgerieChillottiLigierOrfilaTap2023].
* [Ilaria Chillotti, Nicolas Gama, Mariya Georgieva, and Malika Izabachène, *Faster Fully
  Homomorphic Encryption: Bootstrapping in Less Than 0.1 Seconds*, Advances in Cryptology --
  ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3--33, Springer,
  2016][ChillottiGamaGeorgievaIzabachene2016].
* [Ilaria Chillotti, Nicolas Gama, Mariya Georgieva, and Malika Izabachène, *Faster Packed
  Homomorphic Operations and Efficient Circuit Bootstrapping for TFHE*, Advances in Cryptology --
  ASIACRYPT 2017, Lecture Notes in Computer Science, vol. 10624, pp. 377--408, Springer, 2017;
  https://eprint.iacr.org/2017/430][ChillottiGamaGeorgievaIzabachene2017].
* [Craig Gentry, Amit Sahai, and Brent Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*, Advances in Cryptology -- CRYPTO
  2013, Lecture Notes in Computer Science, vol. 8042, pp. 75--92, Springer,
  2013][GentrySahaiWaters2013].
* [Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of
  the American Statistical Association, vol. 58, no. 301, pp. 13--30, 1963][Hoeffding1963].
* [Roman Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics, vol. 47, Cambridge
  University Press, 2018][Vershynin2018].
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open ProbabilityTheory
open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKSAndTFHE Cslib.Probability
open scoped NNReal ENNReal

/-! ### 1. Shared Helpers -/

private theorem toOuterMeasure_bind5_pure_false_le_zero
    {α₁ α₂ α₃ α₄ α₅ : Type} (p₁ : PMF α₁) (p₂ : α₁ → PMF α₂) (p₃ : α₁ → α₂ → PMF α₃)
    (p₄ : α₁ → α₂ → α₃ → PMF α₄) (p₅ : α₁ → α₂ → α₃ → α₄ → PMF α₅)
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → Bool)
    (hf : ∀ x₁ x₂ x₃ x₄ x₅, f x₁ x₂ x₃ x₄ x₅ = false) :
    (p₁.bind fun x₁ => (p₂ x₁).bind fun x₂ => (p₃ x₁ x₂).bind fun x₃ =>
      (p₄ x₁ x₂ x₃).bind fun x₄ => (p₅ x₁ x₂ x₃ x₄).bind fun x₅ =>
        PMF.pure (f x₁ x₂ x₃ x₄ x₅)).toOuterMeasure {true} ≤ 0 :=
  PMF.toOuterMeasure_bind_le _ _ _ fun x₁ =>
    PMF.toOuterMeasure_bind_le _ _ _ fun x₂ =>
      PMF.toOuterMeasure_bind_le _ _ _ fun x₃ =>
        PMF.toOuterMeasure_bind_le _ _ _ fun x₄ =>
          PMF.toOuterMeasure_bind_le _ _ _ fun x₅ => by
            simp only [hf x₁ x₂ x₃ x₄ x₅, PMF.toOuterMeasure_pure_apply, Set.mem_singleton_iff,
              Bool.false_eq_true, ↓reduceIte, le_rfl]

private theorem succProbability_bind5_le_of_cases
    {α₁ α₂ α₃ α₄ α₅ : Type} {k_hi k_lo p_out : ℕ} {bound : ℝ≥0}
    (p₁ : PMF α₁) (p₂ : α₁ → PMF α₂) (p₃ : α₁ → α₂ → PMF α₃)
    (p₄ : α₁ → α₂ → α₃ → PMF α₄) (p₅ : α₁ → α₂ → α₃ → α₄ → PMF α₅)
    (got : α₁ → α₂ → α₃ → α₄ → α₅ → ZMod p_out) (outMsg : ZMod p_out)
    (hactive : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 →
      (p₁.bind fun x₁ => (p₂ x₁).bind fun x₂ => (p₃ x₁ x₂).bind fun x₃ =>
        (p₄ x₁ x₂ x₃).bind fun x₄ => (p₅ x₁ x₂ x₃ x₄).bind fun x₅ =>
          PMF.pure (decide (got x₁ x₂ x₃ x₄ x₅ ≠ outMsg))).toOuterMeasure {true} ≤ bound)
    (hzero : p_out ≠ 1 → k_hi = 0 → k_lo = 0 →
      (p₁.bind fun x₁ => (p₂ x₁).bind fun x₂ => (p₃ x₁ x₂).bind fun x₃ =>
        (p₄ x₁ x₂ x₃).bind fun x₄ => (p₅ x₁ x₂ x₃ x₄).bind fun x₅ =>
          PMF.pure (decide (got x₁ x₂ x₃ x₄ x₅ ≠ outMsg))).toOuterMeasure {true} ≤ 0) :
    Game.succProbability (p₁.bind fun x₁ => (p₂ x₁).bind fun x₂ => (p₃ x₁ x₂).bind fun x₃ =>
      (p₄ x₁ x₂ x₃).bind fun x₄ => (p₅ x₁ x₂ x₃ x₄).bind fun x₅ =>
        PMF.pure (decide (got x₁ x₂ x₃ x₄ x₅ ≠ outMsg))) ≤
      if (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 then bound else 0 := by
  by_cases hp1 : p_out = 1
  · subst hp1
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    exact Game.succProbability_le_of_toOuterMeasure_true_le <|
      toOuterMeasure_bind5_pure_false_le_zero _ _ _ _ _ _ fun _ _ _ _ _ =>
        decide_eq_false (not_not.mpr (Subsingleton.elim (α := ZMod 1) _ outMsg))
  by_cases hk : k_hi ≠ 0 ∨ k_lo ≠ 0
  · rw [ite_eq_left ⟨hk, hp1⟩]
    exact Game.succProbability_le_of_toOuterMeasure_true_le (hactive ⟨hk, hp1⟩)
  · obtain ⟨rfl, rfl⟩ : k_hi = 0 ∧ k_lo = 0 := (not_or.mp hk).imp not_not.mp not_not.mp
    simp only [ne_eq, not_true_eq_false, or_self, false_and, ↓reduceIte]
    exact Game.succProbability_le_of_toOuterMeasure_true_le (hzero hp1 rfl rfl)

private theorem margin_of_weight_le {d q W W' C : ℕ} (hW : W' ≤ W)
    (hm : d * C + q * (1 + W) < d * q) : d * C + q * (1 + W') < d * q :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left q (Nat.add_le_add_left hW 1)) _) hm

private theorem verticalPack_zero_decode_eq {d q ℓ_out p_out : ℕ} [NeZero d]
    [NeZero p_out] (b_out : ℕ) (hlo : 2 ^ 0 ≤ d) (S : Negacyclic ℤ d)
    (bitsLo : BitString 0) (bitsHi : BitString 0)
    (selsLo : Fin 0 → RGSWCiphertext d q ℓ_out) (selsHi : Fin 0 → RGSWCiphertext d q ℓ_out)
    (table : Fin (2 ^ (0 + 0)) → ZMod q) (outMsg : ZMod p_out)
    (htable : table ((finProdFinEquiv
      (BitString.equivFin 0 bitsHi, BitString.equivFin 0 bitsLo)).cast (pow_add 2 0 0).symm) =
      ((outMsg.val * (q / p_out) : ℕ) : ZMod q))
    (hdec : 2 * (p_out - 1) * (q % p_out) < q) :
    ZMod.modulusSwitch p_out
      ((verticalPack b_out ℓ_out 0 0 selsLo selsHi table).phase (castPoly S).coeffs) = outMsg := by
  obtain ⟨e_out, hout_ph, hout_bd⟩ := verticalPack_correct b_out ℓ_out 0 0 0 hlo
    (fun h => by simp at h) (castPoly S) bitsLo bitsHi selsLo selsHi
    Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun r => r.elim0) (fun r => r.elim0)
    (fun r => r.elim0) (fun r => r.elim0) (fun r => r.elim0) (fun r => r.elim0) table
  rw [hout_ph, htable, Nat.cast_mul, ← Int.cast_natCast outMsg.val,
    ← Int.cast_natCast (q / p_out), ← Int.cast_mul, ← Int.cast_add, mul_comm (outMsg.val : ℤ)]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hout_bd (by
    simpa only [verticalPackNoiseBound, Nat.add_zero, zero_mul, mul_zero, zero_add] using hdec)

private theorem selBit_update {k_hi k_lo : ℕ} (bitsLo : BitString k_lo) (bitsHi : BitString k_hi)
    (lvl₀ lvl : Fin (k_hi + k_lo)) :
    (if h : lvl.val < k_lo then
        if lvl.val = lvl₀.val then !bitsLo ⟨lvl.val, h⟩ else bitsLo ⟨lvl.val, h⟩
      else if k_lo + (lvl.val - k_lo) = lvl₀.val then !bitsHi ⟨lvl.val - k_lo, by omega⟩
      else bitsHi ⟨lvl.val - k_lo, by omega⟩) =
    if lvl = lvl₀ then
      !(if h : lvl.val < k_lo then bitsLo ⟨lvl.val, h⟩ else bitsHi ⟨lvl.val - k_lo, by omega⟩)
    else (if h : lvl.val < k_lo then bitsLo ⟨lvl.val, h⟩
      else bitsHi ⟨lvl.val - k_lo, by omega⟩) := by
  rcases lt_or_ge lvl.val k_lo with h | h
  · simp only [h, ↓reduceDIte, Fin.ext_iff]
  · simp only [not_lt.mpr h, ↓reduceDIte, Nat.add_sub_of_le h, Fin.ext_iff]

private theorem verticalPack_halfModulus_sel_spec {n d q k_hi k_lo : ℕ}
    (W : ℕ) (B_in : Fin (k_hi + k_lo) → ℕ) (s_in : Fin n → Bool) (hW : BitString.weight s_in ≤ W)
    (a_sel : Fin (k_hi + k_lo) → Fin n → ZMod q) (e_sel : Fin (k_hi + k_lo) → ℤ)
    (bitsLo : BitString k_lo) (bitsHi : BitString k_hi)
    (lvl₀ : Fin (k_hi + k_lo)) (e₀ : ℤ)
    (he₀_bd : |e₀| ≤ (B_in lvl₀ : ℤ)) (he₀_eq : e_sel lvl₀ = e₀ + ((q / 2 : ℕ) : ℤ))
    (hrest : ∀ lvl ≠ lvl₀, |e_sel lvl| ≤ (B_in lvl : ℤ))
    (hmargin₀ : d * (4 * (B_in lvl₀ + 2) + q % 4) + q * (1 + W) < d * q)
    (hmargin_other : ∀ lvl ≠ lvl₀, d * (4 * B_in lvl + q % 4) + q * (1 + W) < d * q) :
    let bitsLo' : BitString k_lo := fun r => if r.val = lvl₀.val then !bitsLo r else bitsLo r
    let bitsHi' : BitString k_hi :=
      fun r => if k_lo + r.val = lvl₀.val then !bitsHi r else bitsHi r
    let B_eff (lvl : Fin (k_hi + k_lo)) : ℕ := if lvl = lvl₀ then B_in lvl + 2 else B_in lvl
    let sels (lvl : Fin (k_hi + k_lo)) : LWECiphertext n q :=
      lweEncrypt (binarySecret q s_in) (a_sel lvl)
        ((if (if h : lvl.val < k_lo then bitsLo ⟨lvl.val, h⟩
            else bitsHi ⟨lvl.val - k_lo, by omega⟩)
          then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + (e_sel lvl : ZMod q))
    ∀ lvl : Fin (k_hi + k_lo), ∃ v : ℤ,
      (sels lvl).phase (binarySecret q s_in) =
        (if (if h : lvl.val < k_lo then bitsLo' ⟨lvl.val, h⟩
            else bitsHi' ⟨lvl.val - k_lo, by omega⟩)
          then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + (v : ZMod q) ∧
      |v| ≤ (B_eff lvl : ℤ) ∧
      d * (4 * B_eff lvl + q % 4) + q * (1 + BitString.weight s_in) < d * q := by
  intro bitsLo' bitsHi' B_eff sels lvl
  have hbit := selBit_update bitsLo bitsHi lvl₀ lvl
  by_cases hl : lvl = lvl₀
  · subst hl
    obtain ⟨v', hv'_eq, hv'_bd⟩ := quarterModulus_add_halfModulus_eq q
      (if h : lvl.val < k_lo then bitsLo ⟨lvl.val, h⟩ else bitsHi ⟨lvl.val - k_lo, by omega⟩) e₀
    have hv := hv'_bd.trans (add_le_add he₀_bd le_rfl)
    refine ⟨v', ?_, by simpa only [B_eff, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat] using hv,
      margin_of_weight_le hW (by simpa only [B_eff, ↓reduceIte] using hmargin₀)⟩
    dsimp only [sels, bitsLo', bitsHi']
    rw [phase_lweEncrypt, he₀_eq, hbit, ite_eq_left rfl, hv'_eq]
  · exact ⟨e_sel lvl, by simp only [sels, phase_lweEncrypt, bitsLo', bitsHi', hbit, hl, ↓reduceIte],
      by simpa only [B_eff, hl, ↓reduceIte] using hrest lvl hl,
      margin_of_weight_le hW (by simpa only [B_eff, hl, ↓reduceIte] using hmargin_other lvl hl)⟩

private theorem verticalPack_boot_decode_eq {n d q ℓ_br ℓ_pf k_hi k_lo p_out : ℕ}
    [NeZero p_out]
    (b_br b_pf b_out ℓ_out B_S B_br B_pf : ℕ) (B_eff : Fin (k_hi + k_lo) → ℕ)
    (hlo : 2 ^ k_lo ≤ d) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d) (hS : ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf)
    (e_br0 e_br1 : Fin n → Fin ℓ_br → Negacyclic ℤ d)
    (em0 em1 : Fin d → Fin ℓ_pf → Negacyclic ℤ d) (eb0 eb1 : Fin ℓ_pf → Negacyclic ℤ d)
    (hcbk : IsCircuitBootKey b_br b_pf s_in (castPoly S) cbk e_br0 e_br1 em0 em1 eb0 eb1)
    (he_br0 : ∀ i j r, |(e_br0 i j).coeffs r| ≤ B_br)
    (he_br1 : ∀ i j r, |(e_br1 i j).coeffs r| ≤ B_br)
    (hem0 : ∀ i j r, |(em0 i j).coeffs r| ≤ B_pf) (heb0 : ∀ j r, |(eb0 j).coeffs r| ≤ B_pf)
    (hem1 : ∀ i j r, |(em1 i j).coeffs r| ≤ B_pf) (heb1 : ∀ j r, |(eb1 j).coeffs r| ≤ B_pf)
    (sels : Fin (k_hi + k_lo) → LWECiphertext n q)
    (bitsLo' : BitString k_lo) (bitsHi' : BitString k_hi)
    (hsel : ∀ lvl : Fin (k_hi + k_lo), ∃ v : ℤ,
      (sels lvl).phase (binarySecret q s_in) =
        (if (if h : lvl.val < k_lo then bitsLo' ⟨lvl.val, h⟩
            else bitsHi' ⟨lvl.val - k_lo, by omega⟩)
          then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + (v : ZMod q) ∧
      |v| ≤ (B_eff lvl : ℤ) ∧
      d * (4 * B_eff lvl + q % 4) + q * (1 + BitString.weight s_in) < d * q)
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q) (outMsg' : ZMod p_out)
    (htable : table ((finProdFinEquiv
      (BitString.equivFin k_hi bitsHi', BitString.equivFin k_lo bitsLo')).cast
      (pow_add 2 k_hi k_lo).symm) = ((outMsg'.val * (q / p_out) : ℕ) : ZMod q))
    (hdec : 2 * p_out * verticalPackNoiseBound k_hi k_lo d b_out ℓ_out
      (circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) +
      2 * (p_out - 1) * (q % p_out) < q) :
    let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
    ZMod.modulusSwitch p_out
      ((verticalPack (d := d) b_out ℓ_out k_hi k_lo
        (fun r => circuitBootstrap b_br b_pf b_out ℓ_out cbk (sels ⟨r.val, by omega⟩))
        (fun r => circuitBootstrap b_br b_pf b_out ℓ_out cbk (sels ⟨k_lo + r.val, by omega⟩))
        table).phase (castPoly S).coeffs) = outMsg' := by
  let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
  have hboot (lvl : Fin (k_hi + k_lo)) :=
    let ⟨v, hv_ph, hv_bd, hm⟩ := hsel lvl
    isRGSW_circuitBootstrap b_br b_pf b_out ℓ_out B_S B_br B_pf (B_eff lvl) hq_odd hq_br hq_pf
      s_in S hS cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk he_br0 he_br1 hem0 heb0 hem1 heb1
      (sels lvl) _ v hv_ph hv_bd hm
  choose e₀ e₁ hrgsw he₀ he₁ using hboot
  have hlo_bit (r : Fin k_lo) :
      (if h : r.val < k_lo then bitsLo' ⟨r.val, h⟩
        else bitsHi' ⟨r.val - k_lo, by omega⟩) = bitsLo' r := by
    simp only [r.isLt, ↓reduceDIte, Fin.eta]
  have hhi_bit (r : Fin k_hi) :
      (if h : k_lo + r.val < k_lo then bitsLo' ⟨k_lo + r.val, h⟩
        else bitsHi' ⟨k_lo + r.val - k_lo, by omega⟩) = bitsHi' r := by
    have hnot : ¬ k_lo + r.val < k_lo := by omega
    simp only [hnot, ↓reduceDIte]
    exact congrArg bitsHi' (Fin.ext (Nat.add_sub_cancel_left k_lo r.val))
  obtain ⟨e_out, hout_ph, hout_bd⟩ := verticalPack_correct b_out ℓ_out k_hi k_lo _ hlo
    (fun _ => ⟨hq_odd.pos, hq_out⟩) (castPoly S) bitsLo' bitsHi' _ _
    (fun r => e₀ ⟨r.val, by omega⟩) (fun r => e₁ ⟨r.val, by omega⟩)
    (fun r => e₀ ⟨k_lo + r.val, by omega⟩) (fun r => e₁ ⟨k_lo + r.val, by omega⟩)
    (fun r => by simpa only [hlo_bit r] using hrgsw ⟨r.val, by omega⟩)
    (fun r => by simpa only [hhi_bit r] using hrgsw ⟨k_lo + r.val, by omega⟩)
    (fun r => he₀ ⟨r.val, by omega⟩) (fun r => he₁ ⟨r.val, by omega⟩)
    (fun r => he₀ ⟨k_lo + r.val, by omega⟩) (fun r => he₁ ⟨k_lo + r.val, by omega⟩) table
  dsimp only
  rw [hout_ph, htable, Nat.cast_mul, ← Int.cast_natCast outMsg'.val, ← Int.cast_natCast (q / p_out),
    ← Int.cast_mul, ← Int.cast_add, mul_comm (outMsg'.val : ℤ)]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hout_bd hdec

/-! ### 2. Encrypted-Selector Vertical-Packing Decoding-Error Game -/

private noncomputable def verticalPackBody {n d ℓ_br ℓ_pf k_hi k_lo p_out : ℕ} [NeZero d]
    (q : ℕ) (b_br b_pf b_out ℓ_out : ℕ)
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q)
    (bitsLo : BitString k_lo) (bitsHi : BitString k_hi) (outMsg : ZMod p_out)
    (s_in : Fin n → Bool) (S : Negacyclic ℤ d)
    (a_sel : Fin (k_hi + k_lo) → Fin n → ZMod q) (e_sel : Fin (k_hi + k_lo) → ℤ)
    (cbk : CircuitBootKey n d q ℓ_br ℓ_pf) : Bool :=
  let bits : BitString (k_hi + k_lo) := fun lvl =>
    if h : lvl.val < k_lo then bitsLo ⟨lvl.val, h⟩ else bitsHi ⟨lvl.val - k_lo, by omega⟩
  let sels (lvl : Fin (k_hi + k_lo)) : LWECiphertext n q :=
    lweEncrypt (binarySecret q s_in) (a_sel lvl)
      ((if bits lvl then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) +
        (e_sel lvl : ZMod q))
  let rgsw (lvl : Fin (k_hi + k_lo)) : RGSWCiphertext d q ℓ_out :=
    circuitBootstrap b_br b_pf b_out ℓ_out cbk (sels lvl)
  let res := verticalPack b_out ℓ_out k_hi k_lo
    (fun r => rgsw ⟨r.val, by omega⟩) (fun r => rgsw ⟨k_lo + r.val, by omega⟩) table
  decide (ZMod.modulusSwitch p_out (res.phase (castPoly S).coeffs) ≠ outMsg)

/-- Encrypted-selector vertical-packing decoding-error game: samples binary LWE secret `s_in`,
integer RLWE secret `S`, `k_hi + k_lo` independent uniform LWE masks and selector input errors,
and one shared `CircuitBootKey` from `circuitBootKeyLaw`; bootstraps all selectors, evaluates
`verticalPack` over `2 ^ k_hi` packed trivial leaves, and reports whether `ZMod.modulusSwitch p_out`
differs from `outMsg`. -/
@[expose] noncomputable def verticalPackDecodeErrorGame
    {n d ℓ_br ℓ_pf k_hi k_lo p_out : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (b_br b_pf b_out ℓ_out : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (inErrLaws : Fin (k_hi + k_lo) → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q)
    (bitsLo : BitString k_lo) (bitsHi : BitString k_hi) (outMsg : ZMod p_out) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_sel ← PMF.uniformOfFintype (Fin (k_hi + k_lo) → Fin n → ZMod q)
  let e_sel ← PMF.piFin inErrLaws
  let cbk ← circuitBootKeyLaw b_br b_pf (castPoly S) s_in bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
  let bits : BitString (k_hi + k_lo) := fun lvl =>
    if h : lvl.val < k_lo then bitsLo ⟨lvl.val, h⟩ else bitsHi ⟨lvl.val - k_lo, by omega⟩
  let sels (lvl : Fin (k_hi + k_lo)) : LWECiphertext n q :=
    lweEncrypt (binarySecret q s_in) (a_sel lvl)
      ((if bits lvl then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) +
        (e_sel lvl : ZMod q))
  let rgsw (lvl : Fin (k_hi + k_lo)) : RGSWCiphertext d q ℓ_out :=
    circuitBootstrap b_br b_pf b_out ℓ_out cbk (sels lvl)
  let res := verticalPack b_out ℓ_out k_hi k_lo
    (fun r => rgsw ⟨r.val, by omega⟩) (fun r => rgsw ⟨k_lo + r.val, by omega⟩) table
  pure (decide (ZMod.modulusSwitch p_out (res.phase (castPoly S).coeffs) ≠ outMsg))

/-- Amortized shared-key union bound on `verticalPackDecodeErrorGame`: pays the secret and shared
`CircuitBootKey` tails once across all `k_hi + k_lo` selectors, derives `NeZero d` from `hlo`, and
collapses to `0` (dropping all key, selector, and modulus tails) whenever
`¬ ((k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1)`. -/
theorem succProbability_verticalPackDecodeErrorGame_le
    {n d q ℓ_br ℓ_pf k_hi k_lo p_out : ℕ} [NeZero q] [NeZero p_out]
    (b_br b_pf b_out ℓ_out W B_S : ℕ) (B_in : Fin (k_hi + k_lo) → ℕ) (B_br B_pf : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (inErrLaws : Fin (k_hi + k_lo) → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q)
    (bitsLo : BitString k_lo) (bitsHi : BitString k_hi) (outMsg : ZMod p_out)
    (hlo : 2 ^ k_lo ≤ d)
    (hq_odd : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → Odd q)
    (hq_br : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → q ≤ 2 ^ (ℓ_br * b_br))
    (hq_pf : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → q ≤ 2 ^ (ℓ_out * b_out))
    (hmargin : p_out ≠ 1 → ∀ lvl : Fin (k_hi + k_lo),
      d * (4 * B_in lvl + q % 4) + q * (1 + W) < d * q)
    (htable : p_out ≠ 1 → table ((finProdFinEquiv
      (BitString.equivFin k_hi bitsHi, BitString.equivFin k_lo bitsLo)).cast
      (pow_add 2 k_hi k_lo).symm) = ((outMsg.val * (q / p_out) : ℕ) : ZMod q))
    (hdec : p_out ≠ 1 → 2 * p_out * verticalPackNoiseBound k_hi k_lo d b_out ℓ_out
      (circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) +
      2 * (p_out - 1) * (q % p_out) < q)
    (δ_sIn δ_S : ℝ≥0) (δ_in : Fin (k_hi + k_lo) → ℝ≥0) (δ_bk δ_pm δ_pb : ℝ≥0)
    (hsIn : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 →
      sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 →
      sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : p_out ≠ 1 → ∀ lvl : Fin (k_hi + k_lo),
      (inErrLaws lvl).toOuterMeasure {e | ¬ |e| ≤ (B_in lvl : ℤ)} ≤ δ_in lvl)
    (hbk : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb) :
    let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
    (verticalPackDecodeErrorGame (d := d) q b_br b_pf b_out ℓ_out sInLaw sRLWELaw inErrLaws
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw table bitsLo bitsHi outMsg).succProbability ≤
      if (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 then
        δ_sIn + δ_S + δ_bk + δ_pm + δ_pb + ∑ lvl : Fin (k_hi + k_lo), δ_in lvl
      else 0 := by
  let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
  simp only [verticalPackDecodeErrorGame, pmf_norm]
  refine succProbability_bind5_le_of_cases (k_hi := k_hi) (k_lo := k_lo) _ _ _ _ _ _ outMsg
    (fun hact => ?_) (fun hp1 hk_hi hk_lo => ?_)
  · have hp1 : p_out ≠ 1 := hact.2
    have hin_all : (PMF.piFin inErrLaws).toOuterMeasure {e | ∃ lvl, ¬ |e lvl| ≤ (B_in lvl : ℤ)} ≤
        ((∑ lvl : Fin (k_hi + k_lo), δ_in lvl : ℝ≥0) : ℝ≥0∞) :=
      (PMF.toOuterMeasure_piFin_exists_le inErrLaws fun lvl =>
        {e | ¬ |e| ≤ (B_in lvl : ℤ)}).trans <| by
          push_cast
          exact Finset.sum_le_sum fun lvl _ => hin hp1 lvl
    suffices h : (PMF.toOuterMeasure
        (verticalPackDecodeErrorGame (d := d) q b_br b_pf b_out ℓ_out sInLaw sRLWELaw inErrLaws
          bkErrLaw pfksMaskErrLaw pfksBodyErrLaw table bitsLo bitsHi outMsg) {true}).toNNReal ≤
        δ_sIn + δ_S + δ_bk + δ_pm + δ_pb + ∑ lvl : Fin (k_hi + k_lo), δ_in lvl by
      simpa only [verticalPackDecodeErrorGame, pmf_norm] using
        (ENNReal.coe_toNNReal (Probability.PMF.toOuterMeasure_ne_top _ _)).symm.trans_le
          (ENNReal.coe_le_coe.mpr h)
    refine (toOuterMeasure_circuitBoot_bind_le b_br b_pf B_S B_br B_pf sInLaw sRLWELaw
      (PMF.piFin inErrLaws) bkErrLaw pfksMaskErrLaw pfksBodyErrLaw _
      {e | ∃ lvl, ¬ |e lvl| ≤ (B_in lvl : ℤ)} δ_sIn δ_S (∑ lvl, δ_in lvl) δ_bk δ_pm δ_pb 0 {true}
      (fun s_in S (a_sel : Fin (k_hi + k_lo) → Fin n → ZMod q) e_sel cbk =>
        pure (verticalPackBody q b_br b_pf b_out ℓ_out table bitsLo bitsHi outMsg
          s_in S a_sel e_sel cbk))
      (hsIn hact) (hS hact) hin_all (hbk hact) (hpm hact) (hpb hact)
      fun s_in S a_sel e_sel cbk hs_in hS' he_sel
        ⟨e_br0, e_br1, em0, em1, eb0, eb1, hcbk, he_br0, he_br1, hem0, heb0, hem1, heb1⟩ => ?_)
      |>.trans_eq (by ring)
    have hok := verticalPack_boot_decode_eq b_br b_pf b_out ℓ_out B_S B_br B_pf B_in hlo
      (hq_odd hact) (hq_br hact) (hq_pf hact) (hq_out hact) s_in S hS' cbk e_br0 e_br1 em0 em1
      eb0 eb1 hcbk he_br0 he_br1 hem0 heb0 hem1 heb1
      (fun lvl => lweEncrypt (binarySecret q s_in) (a_sel lvl)
        ((if (if h : lvl.val < k_lo then bitsLo ⟨lvl.val, h⟩
            else bitsHi ⟨lvl.val - k_lo, by omega⟩)
          then ((q / 4 : ℕ) : ZMod q) else -((q / 4 : ℕ) : ZMod q)) + (e_sel lvl : ZMod q)))
      bitsLo bitsHi
      (fun lvl => ⟨e_sel lvl, phase_lweEncrypt _ _ _, not_not.mp (not_exists.mp he_sel lvl),
        margin_of_weight_le (not_not.mp hs_in) (hmargin hp1 lvl)⟩)
      table outMsg (htable hp1) (hdec hp1)
    dsimp only [verticalPackBody]
    rw [show (pure (decide _) : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply]
    simp only [Set.mem_singleton_iff, decide_eq_true_eq, hok, ne_eq, not_true_eq_false, ↓reduceIte]
    exact zero_le
  · subst hk_hi hk_lo
    exact toOuterMeasure_bind5_pure_false_le_zero _ _ _ _ _ _ fun _ S _ _ _ => by
      rw [verticalPack_zero_decode_eq b_out hlo S bitsLo bitsHi _ _ table outMsg (htable hp1)
        (by simpa only [verticalPackNoiseBound, Nat.add_zero, zero_mul, mul_zero,
          zero_add] using hdec hp1)]
      simp

/-- Independent sub-Gaussian key-tail specialization of
`succProbability_verticalPackDecodeErrorGame_le` for `bk`, `pfksMask`, and `pfksBody` coefficient
laws with variance proxies `(σ_bk ^ 2, σ_pm ^ 2, σ_pb ^ 2)` (with no positivity assumption on the
proxies). -/
theorem succProbability_verticalPackDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_pf k_hi k_lo p_out : ℕ} [NeZero q] [NeZero p_out]
    {Ω_bk Ω_pm Ω_pb : Type*}
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    (b_br b_pf b_out ℓ_out W B_S : ℕ) (B_in : Fin (k_hi + k_lo) → ℕ) (B_br B_pf : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (inErrLaws : Fin (k_hi + k_lo) → PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (hsub_bk : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q)
    (bitsLo : BitString k_lo) (bitsHi : BitString k_hi) (outMsg : ZMod p_out)
    (hlo : 2 ^ k_lo ≤ d)
    (hq_odd : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → Odd q)
    (hq_br : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → q ≤ 2 ^ (ℓ_br * b_br))
    (hq_pf : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → q ≤ 2 ^ (ℓ_out * b_out))
    (hmargin : p_out ≠ 1 → ∀ lvl : Fin (k_hi + k_lo),
      d * (4 * B_in lvl + q % 4) + q * (1 + W) < d * q)
    (htable : p_out ≠ 1 → table ((finProdFinEquiv
      (BitString.equivFin k_hi bitsHi, BitString.equivFin k_lo bitsLo)).cast
      (pow_add 2 k_hi k_lo).symm) = ((outMsg.val * (q / p_out) : ℕ) : ZMod q))
    (hdec : p_out ≠ 1 → 2 * p_out * verticalPackNoiseBound k_hi k_lo d b_out ℓ_out
      (circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) +
      2 * (p_out - 1) * (q % p_out) < q)
    (δ_sIn δ_S : ℝ≥0) (δ_in : Fin (k_hi + k_lo) → ℝ≥0)
    (hsIn : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 →
      sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 →
      sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : p_out ≠ 1 → ∀ lvl : Fin (k_hi + k_lo),
      (inErrLaws lvl).toOuterMeasure {e | ¬ |e| ≤ (B_in lvl : ℤ)} ≤ δ_in lvl) :
    let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
    (verticalPackDecodeErrorGame (d := d) q b_br b_pf b_out ℓ_out sInLaw sRLWELaw inErrLaws
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb) table bitsLo bitsHi outMsg).succProbability ≤
      if (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 then
        δ_sIn + δ_S +
          Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
            (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
          Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
            (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
          Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
            (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
          ∑ lvl : Fin (k_hi + k_lo), δ_in lvl
      else 0 :=
  succProbability_verticalPackDecodeErrorGame_le b_br b_pf b_out ℓ_out W B_S B_in B_br B_pf
    sInLaw sRLWELaw inErrLaws _ _ _ table bitsLo bitsHi outMsg hlo hq_odd hq_br hq_pf hq_out
    hmargin htable hdec δ_sIn δ_S δ_in _ _ _ hsIn hS hin
    (fun h => bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_br (hsub_bk h))
    (fun h => pfksErrLaw_tail_subgaussian_le val_pm μ_pm σ_pm B_pf (hsub_pm h))
    (fun h => pfksErrLaw_tail_subgaussian_le val_pb μ_pb σ_pb B_pf (hsub_pb h))

/-- Exact `= 1` failure of `verticalPackDecodeErrorGame` under a single-selector half-modulus
shift: when selector `lvl₀ : Fin (k_hi + k_lo)` has input error `err₀.map (· + q / 2)` (flipping
either a low blind-rotation selector bit or a high CMux-tree selector bit), all remaining
selectors stay within `B_in`, and the flipped LUT index encodes `outMsg' ≠ outMsg`, the decoding
error game fails with probability `1`. -/
theorem succProbability_verticalPackDecodeErrorGame_halfModulus_eq_one
    {n d q ℓ_br ℓ_pf k_hi k_lo p_out : ℕ} [NeZero p_out]
    (b_br b_pf b_out ℓ_out W B_S : ℕ) (B_in : Fin (k_hi + k_lo) → ℕ) (B_br B_pf : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d))
    (inErrLaws : Fin (k_hi + k_lo) → PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q)
    (bitsLo : BitString k_lo) (bitsHi : BitString k_hi) (outMsg outMsg' : ZMod p_out)
    (lvl₀ : Fin (k_hi + k_lo)) (err₀ : PMF ℤ)
    (hlvl₀ : inErrLaws lvl₀ = err₀.map (· + ((q / 2 : ℕ) : ℤ)))
    (hlo : 2 ^ k_lo ≤ d) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out))
    (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (herr₀_supp : ∀ e ∈ err₀.support, |e| ≤ (B_in lvl₀ : ℤ))
    (hother_supp : ∀ lvl ≠ lvl₀, ∀ e ∈ (inErrLaws lvl).support, |e| ≤ (B_in lvl : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hmargin₀ : d * (4 * (B_in lvl₀ + 2) + q % 4) + q * (1 + W) < d * q)
    (hmargin_other : ∀ lvl ≠ lvl₀, d * (4 * B_in lvl + q % 4) + q * (1 + W) < d * q)
    (hne : outMsg' ≠ outMsg)
    (htable_alt : table ((finProdFinEquiv
      (BitString.equivFin k_hi fun r => if k_lo + r.val = lvl₀.val then !bitsHi r else bitsHi r,
       BitString.equivFin k_lo fun r => if r.val = lvl₀.val then !bitsLo r else bitsLo r)).cast
      (pow_add 2 k_hi k_lo).symm) = ((outMsg'.val * (q / p_out) : ℕ) : ZMod q))
    (hdec : 2 * p_out * verticalPackNoiseBound k_hi k_lo d b_out ℓ_out
      (circuitBootNoiseBound n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf) +
      2 * (p_out - 1) * (q % p_out) < q) :
    let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
    let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
    (verticalPackDecodeErrorGame (d := d) q b_br b_pf b_out ℓ_out sInLaw sRLWELaw inErrLaws
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw table bitsLo bitsHi outMsg).succProbability = 1 := by
  let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
  let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
  let bitsLo' : BitString k_lo := fun r => if r.val = lvl₀.val then !bitsLo r else bitsLo r
  let bitsHi' : BitString k_hi :=
    fun r => if k_lo + r.val = lvl₀.val then !bitsHi r else bitsHi r
  let goodSel (e : Fin (k_hi + k_lo) → ℤ) : Prop :=
    (∃ e₀, |e₀| ≤ (B_in lvl₀ : ℤ) ∧ e lvl₀ = e₀ + ((q / 2 : ℕ) : ℤ)) ∧
      ∀ lvl ≠ lvl₀, |e lvl| ≤ (B_in lvl : ℤ)
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  suffices h : (PMF.toOuterMeasure
      (verticalPackDecodeErrorGame (d := d) q b_br b_pf b_out ℓ_out sInLaw sRLWELaw inErrLaws
        bkErrLaw pfksMaskErrLaw pfksBodyErrLaw table bitsLo bitsHi outMsg) {false}).toNNReal ≤
      0 + 0 + 0 + 0 + 0 + 0 + 0 from
    (ENNReal.coe_toNNReal (Probability.PMF.toOuterMeasure_ne_top _ _)).symm.trans_le
      ((ENNReal.coe_le_coe.mpr h).trans_eq (by simp only [add_zero, ENNReal.coe_zero]))
  refine toOuterMeasure_circuitBoot_bind_le b_br b_pf B_S B_br B_pf sInLaw sRLWELaw
    (PMF.piFin inErrLaws) bkErrLaw pfksMaskErrLaw pfksBodyErrLaw
    {s | ¬ BitString.weight s ≤ W} {e | ¬ goodSel e} 0 0 0 0 0 0 0 {false}
    (fun s_in S (a_sel : Fin (k_hi + k_lo) → Fin n → ZMod q) e_sel cbk =>
      pure (verticalPackBody q b_br b_pf b_out ℓ_out table bitsLo bitsHi outMsg
        s_in S a_sel e_sel cbk))
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hsIn_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hS_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp fun e he => by
      have hmem := (PMF.mem_support_piFin_iff inErrLaws e).mp he
      refine ⟨?_, fun lvl hne' => hother_supp lvl hne' _ (hmem lvl)⟩
      obtain ⟨e₀, he₀, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp (hlvl₀ ▸ hmem lvl₀)
      exact ⟨e₀, herr₀_supp e₀ he₀, heq.symm⟩)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hbk_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hpm_supp)
    (ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp hpb_supp)
    fun s_in S a_sel e_sel cbk hs_in hS' he_sel
      ⟨e_br0, e_br1, em0, em1, eb0, eb1, hcbk, he_br0, he_br1, hem0, heb0, hem1, heb1⟩ => ?_
  have hW : BitString.weight s_in ≤ W := not_not.mp hs_in
  obtain ⟨⟨e₀, he₀_bd, he₀_eq⟩, hrest⟩ := not_not.mp he_sel
  have hok := verticalPack_boot_decode_eq b_br b_pf b_out ℓ_out B_S B_br B_pf
    (fun lvl => if lvl = lvl₀ then B_in lvl + 2 else B_in lvl) hlo hq_odd hq_br hq_pf hq_out
    s_in S hS' cbk e_br0 e_br1 em0 em1 eb0 eb1 hcbk he_br0 he_br1 hem0 heb0 hem1 heb1 _
    bitsLo' bitsHi'
    (verticalPack_halfModulus_sel_spec W B_in s_in hW a_sel e_sel bitsLo bitsHi lvl₀ e₀ he₀_bd
      he₀_eq hrest hmargin₀ hmargin_other)
    table outMsg' htable_alt hdec
  dsimp only [verticalPackBody]
  rw [show (pure (decide _) : PMF Bool) = PMF.pure _ from rfl, PMF.toOuterMeasure_pure_apply]
  simp only [Set.mem_singleton_iff, decide_eq_false_iff_not, not_not, hok, hne, ↓reduceIte]
  exact zero_le

/-! ### 3. Vertically Packed WoP-PBS Decoding-Error Game -/

/-- Probabilistic decoding-error game for `wopPBSVertical`: samples binary LWE secret `s_in`,
integer RLWE secret `S`, uniform LWE mask `a_in`, input error `e_in`, and evaluation keys
`ek ← wopPBSEvalKeyLaw`; encrypts `m.val * (q / 2 ^ (k_hi + k_lo)) + e_in`, runs
`wopPBSVertical`, and reports whether `ZMod.modulusSwitch p_out` fails to recover `outMsg`. -/
@[expose] noncomputable def wopPBSVerticalDecodeErrorGame
    {n d ℓ_br ℓ_pf ℓ_ks k_hi k_lo p_out : ℕ} [NeZero d]
    (q : ℕ) [NeZero q] (b_br b_pf b_out ℓ_out b_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q) (m : Fin (2 ^ (k_hi + k_lo)))
    (outMsg : ZMod p_out) : Game := do
  let s_in ← sInLaw
  let S ← sRLWELaw
  let a_in ← PMF.uniformOfFintype (Fin n → ZMod q)
  let e_in ← inErrLaw
  let ek ← wopPBSEvalKeyLaw b_br b_pf b_ks (castPoly S) s_in bkErrLaw pfksMaskErrLaw
    pfksBodyErrLaw kskErrLaw
  let ct := lweEncrypt (binarySecret q s_in) a_in
    (((m.val * (q / 2 ^ (k_hi + k_lo)) : ℕ) : ZMod q) + (e_in : ZMod q))
  let ct_out := wopPBSVertical k_hi k_lo b_br b_pf b_out ℓ_out b_ks ek.1 ek.2 table ct
  pure (decide (ZMod.modulusSwitch p_out (ct_out.phase (binarySecret q s_in)) ≠ outMsg))

/-- Seven-tail union bound on `wopPBSVerticalDecodeErrorGame`: reuses
`toOuterMeasure_wopPBSEvalKeyLaw_bind_le` and `wopPBSVertical_decode_correct`, derives `NeZero d`
from `hlo`, and collapses to `0` (dropping all seven tails and key/modulus premises) whenever
`¬ ((k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1)`. -/
theorem succProbability_wopPBSVerticalDecodeErrorGame_le
    {n d q ℓ_br ℓ_pf ℓ_ks k_hi k_lo p_out : ℕ} [NeZero q] [NeZero p_out]
    (b_br b_pf b_out ℓ_out b_ks W B_S B_in B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hlo : 2 ^ k_lo ≤ d)
    (hq_odd : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → Odd q)
    (hq_br : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → q ≤ 2 ^ (ℓ_br * b_br))
    (hq_pf : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → q ≤ 2 ^ (ℓ_out * b_out))
    (hq_ks : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hmargin_ex : p_out ≠ 1 → ∀ j : Fin (k_hi + k_lo),
      d * (4 * extractBitShiftBound (k_hi + k_lo) q B_in
        (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) j + q % 4) +
        q * (1 + W) < d * q)
    (hmargin_cb : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 →
      d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
        q * (1 + W) < d * q)
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q) (m : Fin (2 ^ (k_hi + k_lo))) (outMsg : ZMod p_out)
    (htable : p_out ≠ 1 → table m = ((outMsg.val * (q / p_out) : ℕ) : ZMod q))
    (hdec : p_out ≠ 1 → 2 * p_out * (if k_hi ≠ 0 ∨ k_lo ≠ 0 then
        wopPBSNoiseBound (k_hi + k_lo) n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out
          b_ks ℓ_ks B_ks
      else 0) + 2 * (p_out - 1) * (q % p_out) < q)
    (δ_sIn δ_S δ_in δ_bk δ_pm δ_pb δ_ksk : ℝ≥0)
    (hsIn : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 →
      sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 →
      sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 →
      inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in)
    (hbk : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → bkErrLaw.toOuterMeasure
      {err | ¬ ∀ i j r,
        |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br} ≤ δ_bk)
    (hpm : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → pfksMaskErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pm)
    (hpb : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → pfksBodyErrLaw.toOuterMeasure
      {err | ¬ ((∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧
        ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)} ≤ δ_pb)
    (hks : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 →
      kskErrLaw.toOuterMeasure {err | ¬ ∀ j r, |err j r| ≤ (B_ks : ℤ)} ≤ δ_ksk) :
    let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
    (wopPBSVerticalDecodeErrorGame (d := d) q b_br b_pf b_out ℓ_out b_ks sInLaw sRLWELaw inErrLaw
      bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw table m outMsg).succProbability ≤
      if (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 then
        δ_sIn + δ_S + δ_in + δ_bk + δ_pm + δ_pb + δ_ksk
      else 0 := by
  let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
  simp only [wopPBSVerticalDecodeErrorGame, pmf_norm]
  refine succProbability_bind5_le_of_cases (k_hi := k_hi) (k_lo := k_lo) _ _ _ _ _ _ outMsg
    (fun hact => ?_) (fun hp1 hk_hi hk_lo => ?_)
  · have hp1 : p_out ≠ 1 := hact.2
    exact toOuterMeasure_wopPBSEvalKeyLaw_bind_le b_br b_pf b_ks B_S B_br B_pf B_ks sInLaw
      sRLWELaw inErrLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw _ _ δ_sIn δ_S δ_in δ_bk
      δ_pm δ_pb δ_ksk {true}
      (fun s_in S a_in e_in cbk ksk => decide (ZMod.modulusSwitch p_out
        ((wopPBSVertical k_hi k_lo b_br b_pf b_out ℓ_out b_ks cbk ksk table
          (lweEncrypt (binarySecret q s_in) a_in
            (((m.val * (q / 2 ^ (k_hi + k_lo)) : ℕ) : ZMod q) + (e_in : ZMod q)))).phase
          (binarySecret q s_in)) ≠ outMsg))
      (hsIn hact) (hS hact) (hin hact) (hbk hact) (hpm hact) (hpb hact)
      (hks hact) fun s_in S a_in e_in cbk ksk hs_in hS' he_in
        ⟨e_br0, e_br1, em0, em1, eb0, eb1, hcbk, he_br0, he_br1, hem0, heb0, hem1, heb1⟩
        ⟨e_ksk, hksk, he_ksk⟩ => by
      simpa only [Set.mem_singleton_iff, decide_eq_true_eq, not_not] using
        wopPBSVertical_decode_correct k_hi k_lo b_br b_pf b_out ℓ_out b_ks B_S B_br B_pf B_ks B_in
          hlo (fun _ => hq_odd hact) (fun _ => hq_br hact) (fun _ => hq_pf hact)
          (fun _ => hq_out hact) (fun _ => hq_ks hact) s_in S (fun _ => hS') cbk
          e_br0 e_br1 em0 em1 eb0 eb1 (fun _ => hcbk) (fun _ => he_br0) (fun _ => he_br1)
          (fun _ => hem0) (fun _ => heb0) (fun _ => hem1) (fun _ => heb1) ksk e_ksk
          (fun _ => hksk) (fun _ => he_ksk)
          (fun j => margin_of_weight_le (not_not.mp hs_in) (hmargin_ex hp1 j))
          (fun _ => margin_of_weight_le (not_not.mp hs_in) (hmargin_cb hact))
          table m outMsg (htable hp1) (by simpa only [hact.1, ↓reduceIte] using hdec hp1) _ e_in
          (fun _ => phase_lweEncrypt _ _ _) (fun _ => not_not.mp he_in)
  · subst hk_hi hk_lo
    exact toOuterMeasure_bind5_pure_false_le_zero _ _ _ _ _ _ fun s_in S a_in e_in ek => by
      have hsw := wopPBSVertical_decode_correct 0 0 b_br b_pf b_out ℓ_out b_ks B_S B_br
        B_pf 0 B_in hlo (fun h => by simp at h) (fun h => by simp at h)
        (fun h => by simp at h) (fun h => by simp at h) (fun h => by simp at h)
        s_in S (fun h => by simp at h) ek.1 0 0 0 0 0 0
        (fun h => by simp at h) (fun h => by simp at h) (fun h => by simp at h)
        (fun h => by simp at h) (fun h => by simp at h) (fun h => by simp at h)
        (fun h => by simp at h) ek.2 0 (fun h => by simp at h) (fun h => by simp at h)
        (fun j => j.elim0) (fun h => by simp at h) table m outMsg (htable hp1)
        (by simpa only [ne_eq, not_true_eq_false, or_self, ↓reduceIte, wopPBSNoiseBound,
          Nat.add_zero, mul_zero, zero_mul, add_zero, zero_add] using hdec hp1)
        (lweEncrypt (binarySecret q s_in) a_in
          (((m.val * (q / 2 ^ (0 + 0)) : ℕ) : ZMod q) + (e_in : ZMod q)))
        e_in (fun h => by simp at h) (fun h => by simp at h)
      simp only [hsw, ne_eq, not_true_eq_false, decide_false]

/-- Independent sub-Gaussian key-tail specialization of
`succProbability_wopPBSVerticalDecodeErrorGame_le` for `bk`, `pfksMask`, `pfksBody`, and `ksk`
coefficient laws with variance proxies `(σ_bk ^ 2, σ_pm ^ 2, σ_pb ^ 2, σ_ks ^ 2)` (with no
positivity assumption on the proxies). -/
theorem succProbability_wopPBSVerticalDecodeErrorGame_le_of_subgaussian
    {n d q ℓ_br ℓ_pf ℓ_ks k_hi k_lo p_out : ℕ} [NeZero q] [NeZero p_out]
    {Ω_bk Ω_pm Ω_pb Ω_ks : Type*}
    [Fintype Ω_bk] [MeasurableSpace Ω_bk] [MeasurableSingletonClass Ω_bk]
    [Finite Ω_pm] [MeasurableSpace Ω_pm] [MeasurableSingletonClass Ω_pm]
    [Finite Ω_pb] [MeasurableSpace Ω_pb] [MeasurableSingletonClass Ω_pb]
    [Finite Ω_ks] [MeasurableSpace Ω_ks] [MeasurableSingletonClass Ω_ks]
    (b_br b_pf b_out ℓ_out b_ks W B_S B_in B_br B_pf B_ks : ℕ)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (inErrLaw : PMF ℤ)
    (val_bk : Ω_bk → ℤ) (μ_bk : Fin n → RGSWCoeffIdx d ℓ_br → PMF Ω_bk) (σ_bk : ℝ≥0)
    (val_pm : Ω_pm → ℤ) (μ_pm : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pm) (σ_pm : ℝ≥0)
    (val_pb : Ω_pb → ℤ) (μ_pb : Fin (d + 1) × Fin ℓ_pf × Fin d → PMF Ω_pb) (σ_pb : ℝ≥0)
    (val_ks : Ω_ks → ℤ) (μ_ks : Fin d × Fin ℓ_ks → PMF Ω_ks) (σ_ks : ℝ≥0)
    (hsub_bk : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → ∀ i idx,
      HasSubgaussianMGF (fun x => (val_bk x : ℝ)) (σ_bk ^ 2) (μ_bk i idx).toMeasure)
    (hsub_pm : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pm x : ℝ)) (σ_pm ^ 2) (μ_pm idx).toMeasure)
    (hsub_pb : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → ∀ idx,
      HasSubgaussianMGF (fun x => (val_pb x : ℝ)) (σ_pb ^ 2) (μ_pb idx).toMeasure)
    (hsub_ks : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → ∀ jr,
      HasSubgaussianMGF (fun x => (val_ks x : ℝ)) (σ_ks ^ 2) (μ_ks jr).toMeasure)
    (hlo : 2 ^ k_lo ≤ d)
    (hq_odd : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → Odd q)
    (hq_br : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → q ≤ 2 ^ (ℓ_br * b_br))
    (hq_pf : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → q ≤ 2 ^ (ℓ_out * b_out))
    (hq_ks : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 → q ≤ 2 ^ (ℓ_ks * b_ks))
    (hmargin_ex : p_out ≠ 1 → ∀ j : Fin (k_hi + k_lo),
      d * (4 * extractBitShiftBound (k_hi + k_lo) q B_in
        (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) j + q % 4) +
        q * (1 + W) < d * q)
    (hmargin_cb : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 →
      d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
        q * (1 + W) < d * q)
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q) (m : Fin (2 ^ (k_hi + k_lo))) (outMsg : ZMod p_out)
    (htable : p_out ≠ 1 → table m = ((outMsg.val * (q / p_out) : ℕ) : ZMod q))
    (hdec : p_out ≠ 1 → 2 * p_out * (if k_hi ≠ 0 ∨ k_lo ≠ 0 then
        wopPBSNoiseBound (k_hi + k_lo) n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf b_out ℓ_out
          b_ks ℓ_ks B_ks
      else 0) + 2 * (p_out - 1) * (q % p_out) < q)
    (δ_sIn δ_S δ_in : ℝ≥0)
    (hsIn : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 →
      sInLaw.toOuterMeasure {s | ¬ BitString.weight s ≤ W} ≤ δ_sIn)
    (hS : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 →
      sRLWELaw.toOuterMeasure {S | ¬ ∀ r, |S.coeffs r| ≤ (B_S : ℤ)} ≤ δ_S)
    (hin : (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 →
      inErrLaw.toOuterMeasure {e | ¬ |e| ≤ (B_in : ℤ)} ≤ δ_in) :
    let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
    (wopPBSVerticalDecodeErrorGame (d := d) q b_br b_pf b_out ℓ_out b_ks sInLaw sRLWELaw inErrLaw
      (bkErrLawOfCoeff val_bk μ_bk) (pfksErrLawOfCoeff val_pm μ_pm)
      (pfksErrLawOfCoeff val_pb μ_pb)
      ((PMF.pi μ_ks).map fun ω j r => val_ks (ω (j, r))) table m outMsg).succProbability ≤
      if (k_hi ≠ 0 ∨ k_lo ≠ 0) ∧ p_out ≠ 1 then
        δ_sIn + δ_S + δ_in +
          Real.toNNReal ((2 * n * ℓ_br * d : ℝ) *
            (2 * Real.exp (-((B_br + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_bk : ℝ) ^ 2)))) +
          Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
            (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pm : ℝ) ^ 2)))) +
          Real.toNNReal (((d + 1) * ℓ_pf * d : ℝ) *
            (2 * Real.exp (-((B_pf + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_pb : ℝ) ^ 2)))) +
          Real.toNNReal ((d * ℓ_ks : ℝ) *
            (2 * Real.exp (-((B_ks + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ_ks : ℝ) ^ 2))))
      else 0 :=
  succProbability_wopPBSVerticalDecodeErrorGame_le b_br b_pf b_out ℓ_out b_ks W B_S B_in B_br B_pf
    B_ks sInLaw sRLWELaw inErrLaw _ _ _ _ hlo hq_odd hq_br hq_pf hq_out hq_ks hmargin_ex hmargin_cb
    table m outMsg htable hdec δ_sIn δ_S δ_in _ _ _ _ hsIn hS hin
    (fun h => bkErrLawOfCoeff_tail_subgaussian_le val_bk μ_bk σ_bk B_br (hsub_bk h))
    (fun h => pfksErrLaw_tail_subgaussian_le val_pm μ_pm σ_pm B_pf (hsub_pm h))
    (fun h => pfksErrLaw_tail_subgaussian_le val_pb μ_pb σ_pb B_pf (hsub_pb h))
    (fun h => kskErrLaw_tail_subgaussian_le val_ks μ_ks σ_ks B_ks (hsub_ks h))

/-- Exact `= 1` failure of `wopPBSVerticalDecodeErrorGame` under an odd-`q` half-modulus input
shift: for `1 ≤ k_hi + k_lo`, shifting any `B_in`-supported input error law by `q / 2` flips the
most significant bit of `m` to `m' = ⟨(m.val + 2 ^ (k_hi + k_lo - 1)) % 2 ^ (k_hi + k_lo), _⟩` via
`toOuterMeasure_wopPBSEvalKeyLaw_shift_false_zero`, forcing failure probability `1` whenever
`table m'` encodes `outMsg' ≠ outMsg`. -/
theorem succProbability_wopPBSVerticalDecodeErrorGame_shift_eq_one
    {n d q ℓ_br ℓ_pf ℓ_ks k_hi k_lo p_out : ℕ} [NeZero p_out]
    (b_br b_pf b_out ℓ_out b_ks W B_S B_in B_br B_pf B_ks : ℕ) (hp : 1 ≤ k_hi + k_lo)
    (sInLaw : PMF (Fin n → Bool)) (sRLWELaw : PMF (Negacyclic ℤ d)) (errLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin n → Fin ℓ_br → Negacyclic ℤ d) × (Fin n → Fin ℓ_br → Negacyclic ℤ d)))
    (pfksMaskErrLaw pfksBodyErrLaw :
      PMF ((Fin d → Fin ℓ_pf → Negacyclic ℤ d) × (Fin ℓ_pf → Negacyclic ℤ d)))
    (kskErrLaw : PMF (Fin d → Fin ℓ_ks → ℤ))
    (hlo : 2 ^ k_lo ≤ d) (hq_odd : Odd q)
    (hq_br : q ≤ 2 ^ (ℓ_br * b_br)) (hq_pf : q ≤ 2 ^ (ℓ_pf * b_pf))
    (hq_out : q ≤ 2 ^ (ℓ_out * b_out)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (hsIn_supp : ∀ s ∈ sInLaw.support, BitString.weight s ≤ W)
    (hS_supp : ∀ S ∈ sRLWELaw.support, ∀ r, |S.coeffs r| ≤ (B_S : ℤ))
    (herr_supp : ∀ e ∈ errLaw.support, |e| ≤ (B_in : ℤ))
    (hbk_supp : ∀ err ∈ bkErrLaw.support,
      ∀ i j r, |(err.1 i j).coeffs r| ≤ B_br ∧ |(err.2 i j).coeffs r| ≤ B_br)
    (hpm_supp : ∀ err ∈ pfksMaskErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hpb_supp : ∀ err ∈ pfksBodyErrLaw.support,
      (∀ i j r, |(err.1 i j).coeffs r| ≤ B_pf) ∧ ∀ j r, |(err.2 j).coeffs r| ≤ B_pf)
    (hks_supp : ∀ err ∈ kskErrLaw.support, ∀ j r, |err j r| ≤ (B_ks : ℤ))
    (hmargin_ex : ∀ j : Fin (k_hi + k_lo),
      d * (4 * extractBitShiftBound (k_hi + k_lo) q (B_in + (q % 2 ^ (k_hi + k_lo) + 1) / 2)
        (pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks) j + q % 4) +
        q * (1 + W) < d * q)
    (hmargin_cb : d * (4 * pbsNoiseBound n d b_br ℓ_br B_br b_ks ℓ_ks B_ks + q % 4) +
      q * (1 + W) < d * q)
    (table : Fin (2 ^ (k_hi + k_lo)) → ZMod q) (m : Fin (2 ^ (k_hi + k_lo)))
    (outMsg outMsg' : ZMod p_out) (hne : outMsg' ≠ outMsg)
    (htable' : table ⟨(m.val + 2 ^ (k_hi + k_lo - 1)) % 2 ^ (k_hi + k_lo),
      Nat.mod_lt _ (by positivity)⟩ = ((outMsg'.val * (q / p_out) : ℕ) : ZMod q))
    (hdec : 2 * p_out * wopPBSNoiseBound (k_hi + k_lo) n d b_br ℓ_br B_br B_S b_pf ℓ_pf B_pf
      b_out ℓ_out b_ks ℓ_ks B_ks + 2 * (p_out - 1) * (q % p_out) < q) :
    let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
    let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
    (wopPBSVerticalDecodeErrorGame (d := d) q b_br b_pf b_out ℓ_out b_ks sInLaw sRLWELaw
      (errLaw.map (· + ((q / 2 : ℕ) : ℤ))) bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw
      table m outMsg).succProbability = 1 := by
  let _ : NeZero d := ⟨(Nat.lt_of_lt_of_le (Nat.two_pow_pos k_lo) hlo).ne'⟩
  let _ : NeZero q := ⟨hq_odd.pos.ne'⟩
  refine Game.succProbability_eq_one_of_toOuterMeasure_false_zero ?_
  simp only [wopPBSVerticalDecodeErrorGame, pmf_norm]
  exact toOuterMeasure_wopPBSEvalKeyLaw_shift_false_zero b_br b_pf b_ks W B_S B_in B_br B_pf B_ks
    hp sInLaw sRLWELaw errLaw bkErrLaw pfksMaskErrLaw pfksBodyErrLaw kskErrLaw
    hsIn_supp hS_supp herr_supp hbk_supp hpm_supp hpb_supp hks_supp m outMsg outMsg' hne
    (fun s_in cbk ksk ct =>
      ZMod.modulusSwitch p_out
        ((wopPBSVertical k_hi k_lo b_br b_pf b_out ℓ_out b_ks cbk ksk table ct).phase
          (binarySecret q s_in)))
    fun s_in S cbk ksk e_br0 e_br1 em0 em1 eb0 eb1 e_ksk ct e' hW hS' hcbk he_br0 he_br1
      hem0 heb0 hem1 heb1 hksk he_ksk hph he' =>
    wopPBSVertical_decode_correct k_hi k_lo b_br b_pf b_out ℓ_out b_ks B_S B_br B_pf B_ks
      (B_in + (q % 2 ^ (k_hi + k_lo) + 1) / 2) hlo (fun _ => hq_odd) (fun _ => hq_br)
      (fun _ => hq_pf) (fun _ => hq_out) (fun _ => hq_ks) s_in S (fun _ => hS') cbk
      e_br0 e_br1 em0 em1 eb0 eb1 (fun _ => hcbk) (fun _ => he_br0) (fun _ => he_br1)
      (fun _ => hem0) (fun _ => heb0) (fun _ => hem1) (fun _ => heb1) ksk e_ksk
      (fun _ => hksk) (fun _ => he_ksk)
      (fun j => margin_of_weight_le hW (hmargin_ex j))
      (fun _ => margin_of_weight_le hW hmargin_cb)
      table ⟨(m.val + 2 ^ (k_hi + k_lo - 1)) % 2 ^ (k_hi + k_lo), Nat.mod_lt _ (by positivity)⟩
      outMsg' htable' hdec ct e' (fun _ => hph) (fun _ => he')

/-! ### 4. Concrete Non-Degenerate and Boundary Witnesses (`k_hi = k_lo = 2`, `p_out = 7`) -/

private def witBit (b : Bool) : ℤ := if b then 1 else -1

private theorem witBit_abs (b : Bool) : |witBit b| ≤ (1 : ℤ) := by
  cases b <;> decide

private def witTable : Fin (2 ^ (2 + 2)) → ZMod 4294967295 := fun idx =>
  if idx.val = 13 then ((3 * (4294967295 / 7) : ℕ) : ZMod 4294967295)
  else if idx.val = 12 then ((2 * (4294967295 / 7) : ℕ) : ZMod 4294967295)
  else if idx.val = 5 then ((1 * (4294967295 / 7) : ℕ) : ZMod 4294967295)
  else 0

private noncomputable def witLweSecret : PMF (Fin 2 → Bool) :=
  (PMF.uniformOfFintype Bool).map fun b => if b then ![true, false] else ![false, true]

private noncomputable def witRlweSecret : PMF (Negacyclic ℤ 4) :=
  (PMF.pi fun _ : Fin 4 => PMF.uniformOfFintype Bool).map fun ω =>
    Negacyclic.ofCoeffs fun r => witBit (ω r)

private noncomputable def witErr : PMF ℤ :=
  (PMF.uniformOfFintype Bool).map witBit

private noncomputable def witBK :=
  bkErrLawOfCoeff (n := 2) (d := 4) (ℓ := 16) witBit (fun _ _ => PMF.uniformOfFintype Bool)

private noncomputable def witPFKS :=
  pfksErrLawOfCoeff (n := 4) (d := 4) (ℓ := 16) witBit (fun _ => PMF.uniformOfFintype Bool)

private noncomputable def witKSK : PMF (Fin 4 → Fin 16 → ℤ) :=
  (PMF.pi fun _ : Fin 4 × Fin 16 => PMF.uniformOfFintype Bool).map fun ω j r => witBit (ω (j, r))

private theorem witTail_lt_one (c : ℝ) (hc : c ≤ 1920) :
    c * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) < 1 := by
  have h1 : c * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) =
      c / Real.exp 2178 := by
    norm_num [Real.exp_neg]
    ring
  rw [h1, div_lt_one (Real.exp_pos 2178)]
  exact (lt_of_le_of_lt hc (by norm_num : (1920 : ℝ) < 2178 + 1)).trans
    (Real.add_one_lt_exp (by norm_num))

private theorem witWeight_supp : ∀ s ∈ witLweSecret.support, BitString.weight s ≤ 1 := by
  intro _ hx
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  cases b <;> decide

private theorem witRlwe_supp : ∀ S ∈ witRlweSecret.support, ∀ r, |S.coeffs r| ≤ (1 : ℤ) := by
  intro _ hx _
  obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  exact witBit_abs _

private theorem witErr_supp : ∀ e ∈ witErr.support, |e| ≤ (1 : ℤ) := by
  intro _ hx
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  exact witBit_abs b

-- Witness 1 (Game 1, `< 1` via sub-Gaussian): `k_hi = 2, k_lo = 2, d = 4`
-- (`2 ^ (k_hi + k_lo) = 16 > 8 = 2 * d`), `n = 2`, `p_out = 7`, odd `q = 2 ^ 32 - 1`
-- (`q % 7 = 3 ≠ 0`, `q % 4 = 3 ≠ 0`), non-negacyclic `witTable`, `bitsLo = ![true, false]`,
-- `bitsHi = ![true, true]` (index `13`, `outMsg = 3`), sub-Gaussian key errors (`σ = 1, B = 65`).
private example :
    2 * 4 < 2 ^ (2 + 2) ∧ 4294967295 % 7 ≠ 0 ∧
      witTable ⟨5, by decide⟩ ≠ -witTable ⟨13, by decide⟩ ∧
      (verticalPackDecodeErrorGame (d := 4) (k_hi := 2) (k_lo := 2) (p_out := 7) 4294967295
        2 2 2 16 witLweSecret witRlweSecret (fun _ => witErr) witBK witPFKS witPFKS
        witTable ![true, false] ![true, true] (3 : ZMod 7)).succProbability < 1 := by
  have hle := succProbability_verticalPackDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 4) (q := 4294967295) (ℓ_br := 16) (ℓ_pf := 16) (k_hi := 2) (k_lo := 2)
    (p_out := 7) 2 2 2 16 1 1 (fun _ => 1) 65 65 witLweSecret witRlweSecret (fun _ => witErr)
    witBit (fun _ _ => PMF.uniformOfFintype Bool) 1
    witBit (fun _ => PMF.uniformOfFintype Bool) 1
    witBit (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    witTable ![true, false] ![true, true] (3 : ZMod 7) (by decide)
    (fun _ => ⟨2147483647, by decide⟩) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ _ => by decide) (fun _ => by decide) (fun _ => by decide)
    0 0 (fun _ => 0)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witWeight_supp)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witRlwe_supp)
    (fun _ _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witErr_supp)
  have hact : (2 ≠ 0 ∨ 2 ≠ 0) ∧ 7 ≠ 1 := by decide
  rw [ite_eq_left hact] at hle
  simp only [Finset.sum_const_zero, zero_add, add_zero] at hle
  refine ⟨by decide, by decide, by decide, hle.trans_lt ?_⟩
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  have hcomb : (2 * 2 * 16 * 4 : ℝ) *
      (2 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) +
      ((4 + 1) * 16 * 4 : ℝ) *
        (2 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) +
      ((4 + 1) * 16 * 4 : ℝ) *
        (2 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) =
      1792 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) := by
    ring
  exact hcomb ▸ witTail_lt_one 1792 (by norm_num)

-- Witness 2 (Game 1, `= 1` low-selector half-modulus shift): shifts selector `lvl₀ = 0` (the
-- blind-rotation arm) by `q / 2`, flipping `bitsLo = ![true, false]` to `![false, false]`
-- (index `13 → 12`, `outMsg = 3 → outMsg' = 2 ≠ 3` in `ZMod 7`), forcing probability `1`.
private example :
    (verticalPackDecodeErrorGame (d := 4) (k_hi := 2) (k_lo := 2) (p_out := 7) 4294967295
      2 2 2 16 witLweSecret witRlweSecret
      (fun lvl => if lvl = 0 then witErr.map (· + ((4294967295 / 2 : ℕ) : ℤ)) else witErr)
      witBK witPFKS witPFKS witTable ![true, false] ![true, true]
      (3 : ZMod 7)).succProbability = 1 :=
  succProbability_verticalPackDecodeErrorGame_halfModulus_eq_one
    (n := 2) (d := 4) (q := 4294967295) (ℓ_br := 16) (ℓ_pf := 16) (k_hi := 2) (k_lo := 2)
    (p_out := 7) 2 2 2 16 1 1 (fun _ => 1) 1 1 witLweSecret witRlweSecret _
    witBK witPFKS witPFKS witTable ![true, false] ![true, true] (3 : ZMod 7) (2 : ZMod 7) 0 witErr
    (by simp) (by decide) ⟨2147483647, by decide⟩ (by norm_num) (by norm_num) (by norm_num)
    witWeight_supp witRlwe_supp witErr_supp
    (fun lvl hne e he => by
      simp only [hne, ↓reduceIte] at he
      exact witErr_supp e he)
    (fun _ hx _ _ _ => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact ⟨witBit_abs _, witBit_abs _⟩)
    (fun _ hx => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact ⟨fun _ _ _ => witBit_abs _, fun _ _ => witBit_abs _⟩)
    (fun _ hx => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact ⟨fun _ _ _ => witBit_abs _, fun _ _ => witBit_abs _⟩)
    (by decide) (fun _ _ => by decide) (by decide) (by decide) (by decide)

-- Witness 3 (Game 2, `< 1` via sub-Gaussian): vertically packed WoP-PBS at `k_hi = 2, k_lo = 2`,
-- `d = 4`, `n = 2`, `p_out = 7`, odd `q = 2 ^ 32 - 1`, `witTable`, `m = ⟨13, _⟩`, `outMsg = 3`,
-- sub-Gaussian `(bk, pfksMask, pfksBody, ksk)` with `σ = 1, B = 65` (tail `1920 / exp 2178 < 1`).
private example :
    (wopPBSVerticalDecodeErrorGame (d := 4) (k_hi := 2) (k_lo := 2) (p_out := 7) 4294967295
      2 2 2 16 2 witLweSecret witRlweSecret witErr witBK witPFKS witPFKS witKSK
      witTable ⟨13, by decide⟩ (3 : ZMod 7)).succProbability < 1 := by
  have hle := succProbability_wopPBSVerticalDecodeErrorGame_le_of_subgaussian
    (n := 2) (d := 4) (q := 4294967295) (ℓ_br := 16) (ℓ_pf := 16) (ℓ_ks := 16)
    (k_hi := 2) (k_lo := 2) (p_out := 7) 2 2 2 16 2 1 1 1 65 65 65
    witLweSecret witRlweSecret witErr
    witBit (fun _ _ => PMF.uniformOfFintype Bool) 1
    witBit (fun _ => PMF.uniformOfFintype Bool) 1
    witBit (fun _ => PMF.uniformOfFintype Bool) 1
    witBit (fun _ => PMF.uniformOfFintype Bool) 1
    (fun _ _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (fun _ _ => Probability.PMF.hasSubgaussianMGF_fairBoolCoin)
    (by decide) (fun _ => ⟨2147483647, by decide⟩) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ j => by fin_cases j <;> decide)
    (fun _ => by decide)
    witTable ⟨13, by decide⟩ (3 : ZMod 7) (fun _ => by decide) (fun _ => by decide) 0 0 0
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witWeight_supp)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witRlwe_supp)
    (fun _ => ThresholdFHE.toOuterMeasure_bad_le_zero_of_supp witErr_supp)
  have hact : (2 ≠ 0 ∨ 2 ≠ 0) ∧ 7 ≠ 1 := by decide
  rw [ite_eq_left hact] at hle
  simp only [zero_add] at hle
  refine hle.trans_lt ?_
  rw [← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_add, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity)]
  have hcomb : (2 * 2 * 16 * 4 : ℝ) *
      (2 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) +
      ((4 + 1) * 16 * 4 : ℝ) *
        (2 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) +
      ((4 + 1) * 16 * 4 : ℝ) *
        (2 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) +
      (4 * 16 : ℝ) *
        (2 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2))) =
      1920 * Real.exp (-((65 + 1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) := by
    ring
  exact hcomb ▸ witTail_lt_one 1920 le_rfl

-- Witness 4 (Game 2, `= 1` MSB half-modulus shift): shifts the input error law of
-- `wopPBSVerticalDecodeErrorGame` by `q / 2`, flipping MSB `m = 13` (`outMsg = 3`) to `m' = 5`
-- (`outMsg' = 1 ≠ 3` in `ZMod 7`), exercising the high CMux-tree arm and forcing probability `1`.
private example :
    (wopPBSVerticalDecodeErrorGame (d := 4) (k_hi := 2) (k_lo := 2) (p_out := 7) 4294967295
      2 2 2 16 2 witLweSecret witRlweSecret
      (witErr.map (· + ((4294967295 / 2 : ℕ) : ℤ))) witBK witPFKS witPFKS witKSK
      witTable ⟨13, by decide⟩ (3 : ZMod 7)).succProbability = 1 :=
  succProbability_wopPBSVerticalDecodeErrorGame_shift_eq_one
    (n := 2) (d := 4) (q := 4294967295) (ℓ_br := 16) (ℓ_pf := 16) (ℓ_ks := 16)
    (k_hi := 2) (k_lo := 2) (p_out := 7) 2 2 2 16 2 1 1 1 1 1 1 (by decide)
    witLweSecret witRlweSecret witErr witBK witPFKS witPFKS witKSK (by decide)
    ⟨2147483647, by decide⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    witWeight_supp witRlwe_supp witErr_supp
    (fun _ hx _ _ _ => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact ⟨witBit_abs _, witBit_abs _⟩)
    (fun _ hx => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact ⟨fun _ _ _ => witBit_abs _, fun _ _ => witBit_abs _⟩)
    (fun _ hx => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact ⟨fun _ _ _ => witBit_abs _, fun _ _ => witBit_abs _⟩)
    (fun _ hx _ _ => by
      obtain ⟨ω, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact witBit_abs _)
    (by decide) (by decide) witTable ⟨13, by decide⟩ (3 : ZMod 7) (1 : ZMod 7) (by decide)
    (by decide) (by decide)

-- Witness 5 (`k_hi = k_lo = 0` and `p_out = 1` boundary tightening): drops arbitrary `δ = 100`
-- tails and all key/modulus/margin hypotheses for both games, obtaining exact bound `0`.
private example (sInLaw : PMF (Fin 2 → Bool)) (sRLWELaw : PMF (Negacyclic ℤ 4))
    (inErrLaw : PMF ℤ)
    (bkErrLaw : PMF ((Fin 2 → Fin 1 → Negacyclic ℤ 4) × (Fin 2 → Fin 1 → Negacyclic ℤ 4)))
    (pfksErrLaw : PMF ((Fin 4 → Fin 1 → Negacyclic ℤ 4) × (Fin 1 → Negacyclic ℤ 4)))
    (kskErrLaw : PMF (Fin 4 → Fin 1 → ℤ))
    (table2 : Fin (2 ^ (1 + 1)) → ZMod 10) :
    (verticalPackDecodeErrorGame (d := 4) (k_hi := 0) (k_lo := 0) (p_out := 3) 10
      0 0 0 0 sInLaw sRLWELaw Fin.elim0 bkErrLaw pfksErrLaw pfksErrLaw
      (fun _ => ((2 * (10 / 3) : ℕ) : ZMod 10)) Fin.elim0 Fin.elim0 (2 : ZMod 3)).succProbability
        ≤ 0 ∧
    (wopPBSVerticalDecodeErrorGame (d := 4) (k_hi := 0) (k_lo := 0) (p_out := 3) 10
      0 0 0 0 2 sInLaw sRLWELaw inErrLaw bkErrLaw pfksErrLaw pfksErrLaw kskErrLaw
      (fun _ => ((2 * (10 / 3) : ℕ) : ZMod 10)) 0 (2 : ZMod 3)).succProbability ≤ 0 ∧
    (verticalPackDecodeErrorGame (d := 4) (k_hi := 1) (k_lo := 1) (p_out := 1) 10
      0 0 0 0 sInLaw sRLWELaw (fun _ => inErrLaw) bkErrLaw pfksErrLaw pfksErrLaw
      table2 (fun _ => true) (fun _ => false) (0 : ZMod 1)).succProbability ≤ 0 ∧
    (wopPBSVerticalDecodeErrorGame (d := 4) (k_hi := 1) (k_lo := 1) (p_out := 1) 10
      0 0 0 0 0 sInLaw sRLWELaw inErrLaw bkErrLaw pfksErrLaw pfksErrLaw kskErrLaw
      table2 0 (0 : ZMod 1)).succProbability ≤ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [ne_eq, not_true_eq_false, or_self, false_and, ↓reduceIte] using
      succProbability_verticalPackDecodeErrorGame_le (d := 4) (k_hi := 0) (k_lo := 0) (p_out := 3)
        (q := 10) 0 0 0 0 0 0 Fin.elim0 0 0 sInLaw sRLWELaw Fin.elim0 bkErrLaw pfksErrLaw
        pfksErrLaw (fun _ => ((2 * (10 / 3) : ℕ) : ZMod 10)) Fin.elim0 Fin.elim0 (2 : ZMod 3)
        (by decide) (fun h => by simp at h) (fun h => by simp at h) (fun h => by simp at h)
        (fun h => by simp at h) (fun _ lvl => lvl.elim0) (fun _ => rfl) (fun _ => by decide)
        100 100 Fin.elim0 100 100 100 (fun h => by simp at h) (fun h => by simp at h)
        (fun _ lvl => lvl.elim0) (fun h => by simp at h) (fun h => by simp at h)
        (fun h => by simp at h)
  · simpa only [ne_eq, not_true_eq_false, or_self, false_and, ↓reduceIte] using
      succProbability_wopPBSVerticalDecodeErrorGame_le (d := 4) (k_hi := 0) (k_lo := 0) (p_out := 3)
        (q := 10) 0 0 0 0 2 0 0 0 0 0 1000 sInLaw sRLWELaw inErrLaw bkErrLaw pfksErrLaw pfksErrLaw
        kskErrLaw (by decide) (fun h => by simp at h) (fun h => by simp at h)
        (fun h => by simp at h) (fun h => by simp at h) (fun h => by simp at h)
        (fun _ j => j.elim0) (fun h => by simp at h)
        (fun _ => ((2 * (10 / 3) : ℕ) : ZMod 10)) 0 (2 : ZMod 3) (fun _ => rfl) (fun _ => by decide)
        100 100 100 100 100 100 100 (fun h => by simp at h) (fun h => by simp at h)
        (fun h => by simp at h) (fun h => by simp at h) (fun h => by simp at h)
        (fun h => by simp at h) (fun h => by simp at h)
  · simpa only [ne_eq, not_true_eq_false, and_false, ↓reduceIte] using
      succProbability_verticalPackDecodeErrorGame_le (d := 4) (k_hi := 1) (k_lo := 1) (p_out := 1)
        (q := 10) 0 0 0 0 0 0 (fun _ => 0) 0 0 sInLaw sRLWELaw (fun _ => inErrLaw) bkErrLaw
        pfksErrLaw pfksErrLaw table2 (fun _ => true) (fun _ => false) (0 : ZMod 1)
        (by decide) (fun h => (h.2 rfl).elim) (fun h => (h.2 rfl).elim) (fun h => (h.2 rfl).elim)
        (fun h => (h.2 rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
        (fun h => (h rfl).elim) 100 100 (fun _ => 100) 100 100 100 (fun h => (h.2 rfl).elim)
        (fun h => (h.2 rfl).elim) (fun h => (h rfl).elim) (fun h => (h.2 rfl).elim)
        (fun h => (h.2 rfl).elim) (fun h => (h.2 rfl).elim)
  · simpa only [ne_eq, not_true_eq_false, and_false, ↓reduceIte] using
      succProbability_wopPBSVerticalDecodeErrorGame_le (d := 4) (k_hi := 1) (k_lo := 1) (p_out := 1)
        (q := 10) 0 0 0 0 0 0 0 0 0 0 0 sInLaw sRLWELaw inErrLaw bkErrLaw pfksErrLaw pfksErrLaw
        kskErrLaw (by decide) (fun h => (h.2 rfl).elim) (fun h => (h.2 rfl).elim)
        (fun h => (h.2 rfl).elim) (fun h => (h.2 rfl).elim) (fun h => (h.2 rfl).elim)
        (fun h => (h rfl).elim) (fun h => (h.2 rfl).elim) table2 0 (0 : ZMod 1)
        (fun h => (h rfl).elim) (fun h => (h rfl).elim) 100 100 100 100 100 100 100
        (fun h => (h.2 rfl).elim) (fun h => (h.2 rfl).elim) (fun h => (h.2 rfl).elim)
        (fun h => (h.2 rfl).elim) (fun h => (h.2 rfl).elim) (fun h => (h.2 rfl).elim)
        (fun h => (h.2 rfl).elim)

end Cslib.Crypto.RLWE.TFHE
