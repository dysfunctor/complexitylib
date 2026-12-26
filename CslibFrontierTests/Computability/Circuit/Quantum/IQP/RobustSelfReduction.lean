/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.IQP.RobustSelfReduction

/-!
# Tests for Berlekamp–Welch High-Noise Self-Reduction and Additive-to-Multiplicative Reduction

Strict `module` client using ordinary `import` (no `import all`, no `native_decide`, no `sorry`).
Exercises:
1. Concrete `3 × 3` matrix over `ZMod 17` (`permanent = 7`) recovered under full-radius `e = 6`
   adversarial line corruption (`37.5%` error rate along the 16 nonzero line points) via
   `bwLineRecover_eq_some_of_hasLineDegree` and `permanent_hasLineDegree`, plus high-noise `2 / 3`
   permanent self-reduction (`berlekampWelch_permanent_selfReduction_two_thirds`), `k`-trial
   simultaneous-failure / list-containment bounds (`bwLineRecover_repeat_fail_prob_le`), and two
   negative witnesses demonstrating two-sided wrong-value output (a single-line `s = 10` corruption
   on `mat3` returning `some (mat3.permanent + 1)`, and a `ZMod 17 × ZMod 17`, `d = 0`,
   `δ = 117 / 289 < 1 / 2` oracle whose wrong value `some 1` beats the true value `some 0` by a
   strict majority `≥ 208 / 289 > 1 / 2`).
2. Concrete `3`-spin quadratic + cubic Ising hypergraph (`m₂ = 1, m₃ = 1`, degree `5`) over
   `ZMod 17` with non-zero local, quadratic, and cubic weights (`isingPartition = 15`), zero
   coupling value (`2 ^ 3 = 8`), and full-radius `e = 5` exact recovery under adversarial
   corruption.
3. Concrete anti-concentration additive-to-multiplicative witnesses on `Fin 4`, `Empty` (boundary),
   a perturbed `BitString 2` PMF pair with positive statistical distance `1 / 16`, and a
   non-power-of-two `Fin 3` PMF ensemble.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Quantum.IQP.RobustSelfReduction

open Cslib Cslib.Quantum.IQP Finset Matrix
open scoped BigOperators Cslib.Probability.PMF

/-! ### 1. Concrete `3 × 3` permanent Berlekamp–Welch recovery over `ZMod 17` -/

instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Concrete `3 × 3` matrix over `ZMod 17`: `[[1, 2, 0], [0, 3, 1], [2, 0, 1]]`, with
`permanent = 1·3·1 + 2·1·2 = 7`. -/
def mat3 : Matrix (Fin 3) (Fin 3) (ZMod 17) :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 1 => 3
    | 1, 2 => 1
    | 2, 0 => 2
    | 2, 2 => 1
    | _, _ => 0

/-- Direction matrix `R = I` for the affine line `mat3 + t • 1`. -/
def dir3 : Matrix (Fin 3) (Fin 3) (ZMod 17) := 1

theorem witness_mat3_permanent : mat3.permanent = (7 : ZMod 17) := by
  decide

/-- Adversarial oracle corrupting `6` distinct nonzero points (`t ∈ {1..6}`) of the line
`mat3 + t • dir3`, saturating the full Berlekamp–Welch decoding radius `bwRadius 16 3 = 6`. -/
def advOracle3 (M : Matrix (Fin 3) (Fin 3) (ZMod 17)) : ZMod 17 :=
  if ∃ t : ZMod 17, 1 ≤ t.val ∧ t.val ≤ 6 ∧ M = mat3 + t • dir3 then
    M.permanent + 1
  else
    M.permanent

theorem witness_bwRadius_17_3 : bwRadius (17 - 1) 3 = 6 := by
  decide

/-- Exact worst-case recovery of `mat3.permanent = 7` over `ZMod 17` despite `6` adversarial
corruptions (`37.5%` error rate along the 16-point line). -/
theorem witness_mat3_berlekampWelch_exact_recovery :
    bwLineRecover 3 advOracle3 mat3 dir3 = some (7 : ZMod 17) := by
  rw [← witness_mat3_permanent]
  refine bwLineRecover_eq_some_of_hasLineDegree (permanent_hasLineDegree (ZMod 17) 3) (e := 6)
    (by decide) ?_
  have hsub : Finset.univ.filter (fun t : {t : ZMod 17 // t ≠ 0} =>
        (mat3 + t.val • dir3).permanent ≠ advOracle3 (mat3 + t.val • dir3)) ⊆
      Finset.univ.filter (fun t : {t : ZMod 17 // t ≠ 0} =>
        1 ≤ t.val.val ∧ t.val.val ≤ 6) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    unfold advOracle3 at ht
    by_contra hnot
    have hno : ¬∃ s : ZMod 17, 1 ≤ s.val ∧ s.val ≤ 6 ∧
        mat3 + t.val • dir3 = mat3 + s • dir3 := by
      rintro ⟨s, hs1, hs6, hEq⟩
      have h00 := congrFun (congrFun hEq 0) 0
      simp only [Matrix.add_apply, Matrix.smul_apply, dir3, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] at h00
      have hts : t.val = s := add_left_cancel h00
      exact hnot ⟨hts ▸ hs1, hts ▸ hs6⟩
    rw [ite_eq_right hno] at ht
    exact ht rfl
  calc hammingDist
        (fun t : {t : ZMod 17 // t ≠ 0} => (mat3 + t.val • dir3).permanent)
        (fun t => advOracle3 (mat3 + t.val • dir3))
      ≤ (Finset.univ.filter fun t : {t : ZMod 17 // t ≠ 0} =>
          1 ≤ t.val.val ∧ t.val.val ≤ 6).card := Finset.card_le_card hsub
    _ = 6 := by decide

/-- Concrete high-noise regime witness for `berlekampWelch_permanent_selfReduction_two_thirds` at
`n = 3, p = 17` (accepting error rate `δ ≤ 13 / 96 ≈ 13.5%`, vs. Lipton's `1 / 9 ≈ 11.1%`). -/
theorem witness_mat3_selfReduction_two_thirds
    (oracle : Matrix (Fin 3) (Fin 3) (ZMod 17) → ZMod 17)
    (hδ : (Finset.dens {M : Matrix (Fin 3) (Fin 3) (ZMod 17) | oracle M ≠ M.permanent} : ℝ) ≤
      (13 / 96 : ℝ)) :
    (2 / 3 : ℝ) ≤ (Finset.dens {R : Matrix (Fin 3) (Fin 3) (ZMod 17) |
      bwLineRecover 3 oracle mat3 R = some (7 : ZMod 17)} : ℝ) := by
  rw [← witness_mat3_permanent]
  refine berlekampWelch_permanent_selfReduction_two_thirds (p := 17) (n := 3) (by omega) oracle
    ?_ mat3
  linarith

/-- Concrete `k`-trial repetition bound for an oracle with `δ ≤ 13 / 96` on `3 × 3` matrices over
`ZMod 17`: `3` independent lines fail simultaneously with probability at most `(1 / 3) ^ 3`. -/
theorem witness_mat3_repeat_three_trials
    (oracle : Matrix (Fin 3) (Fin 3) (ZMod 17) → ZMod 17)
    (hδ : (Finset.dens {M : Matrix (Fin 3) (Fin 3) (ZMod 17) | oracle M ≠ M.permanent} : ℝ) ≤
      (13 / 96 : ℝ)) :
    (Finset.dens {Rs : Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod 17) |
      ∀ i : Fin 3, bwLineRecover 3 oracle mat3 (Rs i) ≠ some (7 : ZMod 17)} : ℝ) ≤
      (1 / 27 : ℝ) := by
  rw [← witness_mat3_permanent]
  have hrep := bwLineRecover_repeat_fail_prob_le (permanent_hasLineDegree (ZMod 17) 3)
    (by rw [ZMod.card]; omega) oracle mat3 3
  rw [ZMod.card] at hrep
  have hbase : 2 * (Finset.dens {M : Matrix (Fin 3) (Fin 3) (ZMod 17) |
      oracle M ≠ M.permanent} : ℝ) / (1 - (3 : ℝ) / ((17 : ℝ) - 1)) ≤ 1 / 3 := by
    have hden : (0 : ℝ) < 1 - (3 : ℝ) / ((17 : ℝ) - 1) := by norm_num
    rw [div_le_iff₀ hden]
    linarith
  have hpow : (2 * (Finset.dens {M : Matrix (Fin 3) (Fin 3) (ZMod 17) |
      oracle M ≠ M.permanent} : ℝ) / (1 - (3 : ℝ) / ((17 : ℝ) - 1))) ^ 3 ≤ (1 / 3 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hbase 3
  linarith [hrep, hpow]

/-- Adversarial oracle corrupting `10` nonzero points (`t ∈ {1..10}`) of `mat3 + t • dir3` to
`M.permanent + 1`, leaving only `6 = bwRadius 16 3` disagreements with the shifted degree-`3`
polynomial `t ↦ (mat3 + t • dir3).permanent + 1`. -/
def twoSidedAdvOracle3 (M : Matrix (Fin 3) (Fin 3) (ZMod 17)) : ZMod 17 :=
  if ∃ t : ZMod 17, 1 ≤ t.val ∧ t.val ≤ 10 ∧ M = mat3 + t • dir3 then
    M.permanent + 1
  else
    M.permanent

/-- **Negative single-line two-sided error witness:** corrupting `10` nonzero points along
`mat3 + t • dir3` causes `bwLineRecover` to return `some (mat3.permanent + 1)` (`some 8 ≠ some 7`)
rather than `none`. -/
theorem witness_mat3_twoSided_wrong_output :
    bwLineRecover 3 twoSidedAdvOracle3 mat3 dir3 = some (mat3.permanent + 1) ∧
      mat3.permanent + 1 ≠ mat3.permanent := by
  refine ⟨?_, by rw [witness_mat3_permanent]; decide⟩
  obtain ⟨p, hp_deg, hp_eval⟩ := permanent_hasLineDegree (ZMod 17) 3 mat3 dir3
  let q : Polynomial (ZMod 17) := p + Polynomial.C 1
  have hq_deg : q.degree < ((3 + 1 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_add_le p (Polynomial.C 1)).trans_lt
      (max_lt hp_deg (Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega))))
  have hq_eval : ∀ t : ZMod 17, q.eval t = (mat3 + t • dir3).permanent + 1 := fun t => by
    simp only [q, Polynomial.eval_add, Polynomial.eval_C, hp_eval]
  refine bwLineRecover_eq_some_of_hammingDist_le (P := fun M => M.permanent + 1)
    (A := mat3) (R := dir3) (p := q) hq_deg hq_eval (e := 6) (by rw [ZMod.card]) ?_
  have hsub : Finset.univ.filter (fun t : {t : ZMod 17 // t ≠ 0} =>
        (mat3 + t.val • dir3).permanent + 1 ≠ twoSidedAdvOracle3 (mat3 + t.val • dir3)) ⊆
      Finset.univ.filter (fun t : {t : ZMod 17 // t ≠ 0} => 11 ≤ t.val.val) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    by_contra hlt
    have ht1 : 1 ≤ t.val.val := Nat.pos_of_ne_zero fun h0 => t.property (by
      simpa only [ZMod.val_eq_zero] using h0)
    have hcond : ∃ s : ZMod 17, 1 ≤ s.val ∧ s.val ≤ 10 ∧
        mat3 + t.val • dir3 = mat3 + s • dir3 := ⟨t.val, ht1, by omega, rfl⟩
    unfold twoSidedAdvOracle3 at ht
    rw [ite_eq_left hcond] at ht
    exact ht rfl
  calc hammingDist
        (fun t : {t : ZMod 17 // t ≠ 0} => (mat3 + t.val • dir3).permanent + 1)
        (fun t => twoSidedAdvOracle3 (mat3 + t.val • dir3))
      ≤ (Finset.univ.filter fun t : {t : ZMod 17 // t ≠ 0} => 11 ≤ t.val.val).card :=
        Finset.card_le_card hsub
    _ = 6 := by decide

/-- Selector for `13` of the `18` lines through `(0, 0)` in `ZMod 17 × ZMod 17`. -/
abbrev twoSidedBadLine (v : ZMod 17 × ZMod 17) : Prop :=
  v.1 ≠ 0 ∧ (v.2 * v.1⁻¹).val < 13

/-- Adversarial oracle on `ZMod 17 × ZMod 17` for the constant-zero polynomial (`d = 0`): on each
of `13` lines through `(0, 0)`, it corrupts `9` of the `16` nonzero points to `1`, giving uniform
error rate `δ = 117 / 289 ∈ (1 / 4, 1 / 2)`. -/
def twoSidedZeroOracle (v : ZMod 17 × ZMod 17) : ZMod 17 :=
  if twoSidedBadLine v ∧ v.1.val ≤ 9 then 1 else 0

private theorem card_slope_filter (p : ZMod 17 → Prop) [DecidablePred p] :
    (Finset.univ.filter fun v : ZMod 17 × ZMod 17 =>
        twoSidedBadLine v ∧ p v.1).card =
      (Finset.univ.filter fun x : ZMod 17 => x ≠ 0 ∧ p x).card * 13 := by
  let sx := Finset.univ.filter fun x : ZMod 17 => x ≠ 0 ∧ p x
  let ss := Finset.univ.filter fun s : ZMod 17 => s.val < 13
  have h13 : ss.card = 13 := by decide
  have himg : (sx ×ˢ ss).image (fun q : ZMod 17 × ZMod 17 => (q.1, q.2 * q.1)) =
      Finset.univ.filter fun v : ZMod 17 × ZMod 17 => twoSidedBadLine v ∧ p v.1 := by
    ext ⟨x, y⟩
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      sx, ss]
    simp only [twoSidedBadLine]
    constructor
    · rintro ⟨⟨a, s⟩, ⟨⟨ha0, hap⟩, hs⟩, hEq⟩
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      refine ⟨⟨ha0, ?_⟩, hap⟩
      rwa [mul_assoc, mul_inv_cancel₀ ha0, mul_one]
    · rintro ⟨⟨hx0, hs⟩, hxp⟩
      exact ⟨(x, y * x⁻¹), ⟨⟨hx0, hxp⟩, hs⟩, Prod.ext rfl (by
        rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one])⟩
  have hinj : Set.InjOn (fun q : ZMod 17 × ZMod 17 => (q.1, q.2 * q.1)) ↑(sx ×ˢ ss) := by
    rintro ⟨x₁, s₁⟩ h₁ ⟨x₂, s₂⟩ h₂ hEq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      sx] at h₁
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, hy⟩
    exact Prod.ext rfl (mul_right_cancel₀ h₁.1.1 hy)
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product, h13]

/-- **Negative threshold witness (`d = 0`, `δ = 117 / 289 < 1 / 2`):** even though
`δ = 117 / 289 < (1 - 0 / 16) / 2` (so `bwLineRecover_prob_pos` guarantees strictly positive
probability of returning `some 0`), the decoder returns the wrong value `some 1` on at least
`208 / 289 > 1 / 2` of all directions, leaving the true value `some 0` at `≤ 81 / 289 < 1 / 2`.
Thus `δ < (1 - d / N) / 2` gives list-containment under repetition, not strict-majority recovery. -/
theorem witness_zmod17_twoSided_majority_wrong :
    let P : ZMod 17 × ZMod 17 → ZMod 17 := fun _ => 0
    (Finset.dens {M : ZMod 17 × ZMod 17 | twoSidedZeroOracle M ≠ P M} : ℝ) = (117 / 289 : ℝ) ∧
      (Finset.dens {M : ZMod 17 × ZMod 17 | twoSidedZeroOracle M ≠ P M} : ℝ) <
        (1 - (0 : ℝ) / ((17 : ℝ) - 1)) / 2 ∧
      (0 : ℝ) < (Finset.dens {R : ZMod 17 × ZMod 17 |
        bwLineRecover 0 twoSidedZeroOracle (0 : ZMod 17 × ZMod 17) R = some 0} : ℝ) ∧
      (208 / 289 : ℝ) ≤ (Finset.dens {R : ZMod 17 × ZMod 17 |
        bwLineRecover 0 twoSidedZeroOracle (0 : ZMod 17 × ZMod 17) R = some 1} : ℝ) ∧
      (Finset.dens {R : ZMod 17 × ZMod 17 |
        bwLineRecover 0 twoSidedZeroOracle (0 : ZMod 17 × ZMod 17) R = some 0} : ℝ) ≤
        (81 / 289 : ℝ) := by
  classical
  intro P
  have hP0 : HasLineDegree P 0 := fun _ _ => ⟨0, by simp, fun _ => by simp [P]⟩
  have herr_set : (Finset.univ.filter fun M : ZMod 17 × ZMod 17 => twoSidedZeroOracle M ≠ P M) =
      Finset.univ.filter fun M : ZMod 17 × ZMod 17 => twoSidedBadLine M ∧ M.1.val ≤ 9 := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
    unfold twoSidedZeroOracle
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => by decide⟩
    · exact ⟨fun hne => absurd rfl hne, fun hc => absurd hc h⟩
  have herr_card : (Finset.univ.filter fun M : ZMod 17 × ZMod 17 =>
      twoSidedZeroOracle M ≠ P M).card = 117 := by
    rw [herr_set, card_slope_filter (fun x => x.val ≤ 9),
      (by decide : (Finset.univ.filter fun x : ZMod 17 => x ≠ 0 ∧ x.val ≤ 9).card = 9)]
  have hdens_err : (Finset.dens {M : ZMod 17 × ZMod 17 | twoSidedZeroOracle M ≠ P M} : ℝ) =
      (117 / 289 : ℝ) := by
    rw [Finset.nnratCast_dens, herr_card]; norm_num
  have hlt_half : (Finset.dens {M : ZMod 17 × ZMod 17 | twoSidedZeroOracle M ≠ P M} : ℝ) <
      (1 - (0 : ℝ) / ((17 : ℝ) - 1)) / 2 := by
    rw [hdens_err]; norm_num
  have hpos : (0 : ℝ) < (Finset.dens {R : ZMod 17 × ZMod 17 |
      bwLineRecover 0 twoSidedZeroOracle (0 : ZMod 17 × ZMod 17) R = some 0} : ℝ) := by
    have hδ : (Finset.dens {M : ZMod 17 × ZMod 17 | twoSidedZeroOracle M ≠ P M} : ℝ) <
        (1 - ((0 : ℕ) : ℝ) / ((Fintype.card (ZMod 17) : ℝ) - 1)) / 2 := by
      rw [ZMod.card, Nat.cast_zero]; exact hlt_half
    exact bwLineRecover_prob_pos hP0 (by rw [ZMod.card]; omega) hδ 0
  have hsub1 : (Finset.univ.filter fun R : ZMod 17 × ZMod 17 => twoSidedBadLine R) ⊆
      Finset.univ.filter fun R : ZMod 17 × ZMod 17 =>
        bwLineRecover 0 twoSidedZeroOracle (0 : ZMod 17 × ZMod 17) R = some 1 := by
    intro R hR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
    refine bwLineRecover_eq_some_of_hammingDist_le (P := fun _ => (1 : ZMod 17))
      (Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega)))
      (fun _ => Polynomial.eval_C) (e := 7) (by rw [ZMod.card]; omega) ?_
    have hcard_le : (Finset.univ.filter (fun t : {t : ZMod 17 // t ≠ 0} =>
          (1 : ZMod 17) ≠ twoSidedZeroOracle (0 + t.val • R))).card ≤
        (Finset.univ.filter (fun u : ZMod 17 => u ≠ 0 ∧ ¬ u.val ≤ 9)).card := by
      refine Finset.card_le_card_of_injOn (fun t : {t : ZMod 17 // t ≠ 0} => t.val * R.1)
        (fun t ht => ?_) (fun t₁ _ t₂ _ heq => Subtype.ext (mul_right_cancel₀ hR.1 heq))
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have hprod_ne : t.val * R.1 ≠ 0 := mul_ne_zero t.property hR.1
      have hslope : (t.val * R.2) * (t.val * R.1)⁻¹ = R.2 * R.1⁻¹ := by
        rw [mul_inv, mul_comm (t.val⁻¹), ← mul_assoc, mul_assoc t.val R.2 R.1⁻¹,
          mul_comm t.val (R.2 * R.1⁻¹), mul_assoc, mul_inv_cancel₀ t.property, mul_one]
      refine ⟨hprod_ne, fun hle => ?_⟩
      have hcond : twoSidedBadLine (0 + t.val • R) ∧ (0 + t.val • R).1.val ≤ 9 := by
        simp only [zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, twoSidedBadLine]
        exact ⟨⟨hprod_ne, hslope.symm ▸ hR.2⟩, hle⟩
      unfold twoSidedZeroOracle at ht
      rw [ite_eq_left hcond] at ht
      exact ht rfl
    exact hcard_le.trans_eq (by decide)
  have hbad_card : (Finset.univ.filter fun R : ZMod 17 × ZMod 17 =>
      twoSidedBadLine R).card = 208 := by
    simpa only [and_true] using
      (card_slope_filter (fun _ => True)).trans (by
        rw [(by decide : (Finset.univ.filter fun x : ZMod 17 => x ≠ 0 ∧ True).card = 16)])
  have hwrong : (208 / 289 : ℝ) ≤ (Finset.dens {R : ZMod 17 × ZMod 17 |
      bwLineRecover 0 twoSidedZeroOracle (0 : ZMod 17 × ZMod 17) R = some 1} : ℝ) := by
    have hdens_bad : (Finset.dens {R : ZMod 17 × ZMod 17 | twoSidedBadLine R} : ℝ) =
        (208 / 289 : ℝ) := by
      rw [Finset.nnratCast_dens, hbad_card]; norm_num
    rw [← hdens_bad]
    exact NNRat.cast_le.2 (Finset.dens_le_dens hsub1)
  have htrue_le : (Finset.dens {R : ZMod 17 × ZMod 17 |
      bwLineRecover 0 twoSidedZeroOracle (0 : ZMod 17 × ZMod 17) R = some 0} : ℝ) ≤
      (81 / 289 : ℝ) := by
    have hdisj : Disjoint
        (Finset.univ.filter fun R : ZMod 17 × ZMod 17 =>
          bwLineRecover 0 twoSidedZeroOracle (0 : ZMod 17 × ZMod 17) R = some 0)
        (Finset.univ.filter fun R : ZMod 17 × ZMod 17 =>
          bwLineRecover 0 twoSidedZeroOracle (0 : ZMod 17 × ZMod 17) R = some 1) := by
      rw [Finset.disjoint_left]
      intro R h0 h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
      exact (by decide : (0 : ZMod 17) ≠ 1) (Option.some.inj (h0.symm.trans h1))
    have hcard : (Finset.univ.filter fun R : ZMod 17 × ZMod 17 =>
          bwLineRecover 0 twoSidedZeroOracle (0 : ZMod 17 × ZMod 17) R = some 0).card +
        (Finset.univ.filter fun R : ZMod 17 × ZMod 17 =>
          bwLineRecover 0 twoSidedZeroOracle (0 : ZMod 17 × ZMod 17) R = some 1).card ≤
        Fintype.card (ZMod 17 × ZMod 17) :=
      (Finset.card_union_of_disjoint hdisj).symm ▸ Finset.card_le_univ _
    have hsum : (Finset.dens {R : ZMod 17 × ZMod 17 |
          bwLineRecover 0 twoSidedZeroOracle (0 : ZMod 17 × ZMod 17) R = some 0} : ℝ) +
        (Finset.dens {R : ZMod 17 × ZMod 17 |
          bwLineRecover 0 twoSidedZeroOracle (0 : ZMod 17 × ZMod 17) R = some 1} : ℝ) ≤ 1 := by
      rw [Finset.nnratCast_dens, Finset.nnratCast_dens, ← add_div,
        div_le_one (by norm_num : (0 : ℝ) < Fintype.card (ZMod 17 × ZMod 17))]
      exact_mod_cast hcard
    linarith
  exact ⟨hdens_err, hlt_half, hpos, hwrong, htrue_le⟩

/-! ### 2. Concrete quadratic + cubic Ising partition function recovery over `ZMod 17` -/

/-- Concrete quadratic + cubic Ising hypergraph on `3` spins (`m₂ = 1`, `m₃ = 1`, degree `5`). -/
def isingGraph3 : IsingHypergraph 3 1 1 where
  edges := fun _ => ⟨0, 1⟩
  triples := fun _ => ⟨0, 1, 2⟩

/-- Concrete non-zero Ising couplings over `ZMod 17` (`field = 1`, `edge = 1`, `triple = 1`, so
`isingPartition = 32 ≡ 15 (mod 17)`). -/
def isingC3 : IsingCouplings (ZMod 17) 3 1 1 where
  field := fun _ => 1
  edge := fun _ => 1
  triple := fun _ => 1

/-- Concrete all-ones Ising coupling direction vector over `ZMod 17`. -/
def isingDir3 : IsingCouplings (ZMod 17) 3 1 1 where
  field := fun _ => 1
  edge := fun _ => 1
  triple := fun _ => 1

/-- Adversarial Ising oracle corrupting `5` nonzero points (`bwRadius 16 5 = 5`). -/
def advIsingOracle3 (c : IsingCouplings (ZMod 17) 3 1 1) : ZMod 17 :=
  if ∃ t : ZMod 17, 1 ≤ t.val ∧ t.val ≤ 5 ∧ c = isingC3 + t • isingDir3 then
    isingPartition isingGraph3 c + 1
  else
    isingPartition isingGraph3 c

theorem witness_ising3_zero_coupling :
    isingPartition isingGraph3 (0 : IsingCouplings (ZMod 17) 3 1 1) = (8 : ZMod 17) := by
  rw [isingPartition_zero]
  decide

theorem witness_ising3_nonzero_cubic_and_exact_recovery :
    isingC3 ≠ 0 ∧
    isingC3.triple 0 ≠ 0 ∧
    isingPartition isingGraph3 isingC3 = (15 : ZMod 17) ∧
    bwLineRecover (3 + 1 + 1) advIsingOracle3 isingC3 isingDir3 = some (15 : ZMod 17) := by
  have hval : isingPartition isingGraph3 isingC3 = (15 : ZMod 17) := by decide
  have htriple : isingC3.triple 0 ≠ 0 := by decide
  have hne0 : isingC3 ≠ 0 := fun h => htriple (congrFun (congrArg IsingCouplings.triple h) 0)
  refine ⟨hne0, htriple, hval, ?_⟩
  rw [← hval]
  refine bwLineRecover_eq_some_of_hasLineDegree (isingPartition_hasLineDegree (ZMod 17) isingGraph3)
    (e := 5) (by decide) ?_
  have hsub : Finset.univ.filter (fun t : {t : ZMod 17 // t ≠ 0} =>
        isingPartition isingGraph3 (isingC3 + t.val • isingDir3) ≠
          advIsingOracle3 (isingC3 + t.val • isingDir3)) ⊆
      Finset.univ.filter (fun t : {t : ZMod 17 // t ≠ 0} =>
        1 ≤ t.val.val ∧ t.val.val ≤ 5) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    unfold advIsingOracle3 at ht
    by_contra hnot
    have hno : ¬∃ s : ZMod 17, 1 ≤ s.val ∧ s.val ≤ 5 ∧
        isingC3 + t.val • isingDir3 = isingC3 + s • isingDir3 := by
      rintro ⟨s, hs1, hs5, hEq⟩
      have hf := congrFun (congrArg IsingCouplings.field hEq) 0
      simp only [IsingCouplings.add_field, IsingCouplings.smul_field, Pi.add_apply, Pi.smul_apply,
        isingDir3, smul_eq_mul, mul_one] at hf
      have hts : t.val = s := add_left_cancel hf
      exact hnot ⟨hts ▸ hs1, hts ▸ hs5⟩
    rw [ite_eq_right hno] at ht
    exact ht rfl
  calc hammingDist
        (fun t : {t : ZMod 17 // t ≠ 0} =>
          isingPartition isingGraph3 (isingC3 + t.val • isingDir3))
        (fun t => advIsingOracle3 (isingC3 + t.val • isingDir3))
      ≤ (Finset.univ.filter fun t : {t : ZMod 17 // t ≠ 0} =>
          1 ≤ t.val.val ∧ t.val.val ≤ 5).card := Finset.card_le_card hsub
    _ = 5 := by decide

/-! ### 3. Concrete anti-concentration additive-to-multiplicative witnesses -/

/-- Concrete `Fin 4` ensemble witness: `p` takes values `(1, 1, 1, 0)` (density `3 / 4 ≥ 1`)
and `q` has average additive error `1 / 16` (`|q - p|` is `(1/8, 1/8, 0, 0)`), so with `μ = 1 / 2`
we recover multiplicative accuracy on a set of density at least `5 / 8`. -/
theorem witness_fin4_additive_to_mult :
    let p : Fin 4 → ℝ := fun i => if i.val < 3 then 1 else 0
    let q : Fin 4 → ℝ := fun i => if i.val < 2 then 9 / 8 else p i
    (5 / 8 : ℝ) ≤ (Finset.dens {i : Fin 4 | |q i - p i| < (1 / 2 : ℝ) * p i} : ℝ) := by
  intro p q
  have hanti : (3 / 4 : ℝ) ≤ (Finset.dens {i : Fin 4 | (1 : ℝ) * 1 ≤ p i} : ℝ) := by
    have hset : ({i : Fin 4 | (1 : ℝ) * 1 ≤ p i} : Finset (Fin 4)) = {0, 1, 2} := by
      ext i
      fin_cases i <;> simp [p]
    rw [hset, Finset.nnratCast_dens]
    norm_num
  have hadd : 𝔼 i : Fin 4, |q i - p i| ≤ (1 / 16 : ℝ) * 1 := by
    rw [Fintype.expect_eq_sum_div_card, Fin.sum_univ_four]
    simp [p, q]
    norm_num
  have h := anticoncentration_additive_to_mult_approx (p := p) (q := q)
    (α := 1) (β := 3 / 4) (scale := 1) (η := 1 / 16) (μ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) hanti hadd
  linarith

/-- Boundary witness: `anticoncentration_additive_to_mult_approx` holds cleanly on `Empty`. -/
theorem witness_empty_additive_to_mult :
    (-1 : ℝ) ≤ (Finset.dens {_ω : Empty | |(0 : ℝ) - 0| < (1 / 2 : ℝ) * 0} : ℝ) := by
  have h := anticoncentration_additive_to_mult_approx (Ω := Empty)
    (p := fun _ => (0 : ℝ)) (q := fun _ => (0 : ℝ))
    (α := 1) (β := 0) (scale := 1) (η := 1 / 2) (μ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by simp)
  linarith

/-- Uniform PMF on a nonempty finite type `ι`, built directly with `PMF.ofFintype`. -/
noncomputable def uniformPMF (ι : Type*) [Fintype ι] [Nonempty ι] : PMF ι :=
  PMF.ofFintype (fun _ : ι => ((Fintype.card ι : ENNReal))⁻¹)
    (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)])

private theorem bitString2_sum_eq {α : Type*} [AddCommMonoid α] (f : BitString 2 → α) :
    ∑ x : BitString 2, f x =
      f (fun _ => false) + f (fun i => i.val == 1) +
        f (fun i => i.val == 0) + f (fun _ => true) := by
  have huniv : (Finset.univ : Finset (BitString 2)) =
      {fun _ => false, fun i => i.val == 1, fun i => i.val == 0, fun _ => true} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases h0 : x 0 <;> cases h1 : x 1
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

/-- Non-uniform `BitString 2` PMF with weights `(5/16, 3/16, 1/4, 1/4)`, at statistical distance
`1 / 16` from `uniformPMF (BitString 2)`. -/
noncomputable def perturbedBitString2PMF : PMF (BitString 2) :=
  PMF.ofFintype
    (fun x : BitString 2 =>
      ENNReal.ofReal (if x 0 = false ∧ x 1 = false then 5 / 16
        else if x 0 = false ∧ x 1 = true then 3 / 16
        else 1 / 4))
    (by
      rw [bitString2_sum_eq]
      simp only [Fin.isValue, beq_iff_eq, and_self, and_true, ↓reduceIte]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)

/-- Concrete perturbed `PMF` witness on `BitString 2` (`|BitString 2| = 4`, statistical distance
`ε = 1 / 16 > 0`, `α = 1`, `β = 1`, `μ = 1 / 2`): yields multiplicative approximation on a set of
density at least `1 - (2 * (1 / 16)) / ((1 / 2) * 1) = 3 / 4`. -/
theorem witness_pmf_bitstring2_perturbed :
    let P : Unit → PMF (BitString 2) := fun _ => uniformPMF (BitString 2)
    let Q : Unit → PMF (BitString 2) := fun _ => perturbedBitString2PMF
    (3 / 4 : ℝ) ≤ (Finset.dens {pair : Unit × BitString 2 |
      |(Q pair.1 pair.2).toReal - (P pair.1 pair.2).toReal| <
        (1 / 2 : ℝ) * (P pair.1 pair.2).toReal} : ℝ) := by
  intro P Q
  have hanti : (1 : ℝ) ≤ (Finset.dens {pair : Unit × BitString 2 |
      (1 : ℝ) / (Fintype.card (BitString 2) : ℝ) ≤ (P pair.1 pair.2).toReal} : ℝ) := by
    have hset : ({pair : Unit × BitString 2 |
        (1 : ℝ) / (Fintype.card (BitString 2) : ℝ) ≤ (P pair.1 pair.2).toReal} :
        Finset (Unit × BitString 2)) = Finset.univ := by
      ext ⟨u, x⟩
      simp [P, uniformPMF, one_div]
    rw [hset, Finset.dens_univ, NNRat.cast_one]
  have hdist : 𝔼 ω : Unit, dist (Q ω) (P ω) ≤ (1 / 16 : ℝ) := by
    rw [Fintype.expect_unique]
    change dist perturbedBitString2PMF (uniformPMF (BitString 2)) ≤ (1 / 16 : ℝ)
    rw [Cslib.Probability.PMF.dist_eq, bitString2_sum_eq]
    simp only [perturbedBitString2PMF, uniformPMF, PMF.ofFintype_apply, Cslib.BitString.card,
      Fin.isValue, beq_iff_eq, and_self, and_true, ↓reduceIte,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 5 / 16),
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    norm_num
  have h := pmf_anticoncentration_dist_to_mult_approx (P := P) (Q := Q)
    (α := 1) (β := 1) (ε := 1 / 16) (μ := 1 / 2)
    (by norm_num) (by norm_num) hanti hdist
  linarith

/-- Concrete non-power-of-two `PMF` witness on `Fin 3` (`|Fin 3| = 3`), exercising the general
`[Fintype ι] [Nonempty ι]` statement of `pmf_anticoncentration_dist_to_mult_approx`. -/
theorem witness_pmf_fin3_uniform :
    let P : Unit → PMF (Fin 3) := fun _ => uniformPMF (Fin 3)
    (1 : ℝ) ≤ (Finset.dens {pair : Unit × Fin 3 |
      |(P pair.1 pair.2).toReal - (P pair.1 pair.2).toReal| <
        (1 / 2 : ℝ) * (P pair.1 pair.2).toReal} : ℝ) := by
  intro P
  have hanti : (1 : ℝ) ≤ (Finset.dens {pair : Unit × Fin 3 |
      (1 : ℝ) / (Fintype.card (Fin 3) : ℝ) ≤ (P pair.1 pair.2).toReal} : ℝ) := by
    have hset : ({pair : Unit × Fin 3 |
        (1 : ℝ) / (Fintype.card (Fin 3) : ℝ) ≤ (P pair.1 pair.2).toReal} :
        Finset (Unit × Fin 3)) = Finset.univ := by
      ext ⟨u, x⟩
      simp [P, uniformPMF, one_div]
    rw [hset, Finset.dens_univ, NNRat.cast_one]
  have hdist : 𝔼 ω : Unit, dist (P ω) (P ω) ≤ (0 : ℝ) := by
    simp
  have h := pmf_anticoncentration_dist_to_mult_approx (P := P) (Q := P)
    (α := 1) (β := 1) (ε := 0) (μ := 1 / 2)
    (by norm_num) (by norm_num) hanti hdist
  linarith

end CslibFrontierTests.Computability.Circuit.Quantum.IQP.RobustSelfReduction
