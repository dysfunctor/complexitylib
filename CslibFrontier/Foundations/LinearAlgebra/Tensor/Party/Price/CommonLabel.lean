/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Copying

/-!
# Copying a common label with a diagonal

The common-label construction of [OpenAI2026EuclideanSpectrum] uses the supplied diagonal
to impose one integer equation. A single sum of local integral weights then selects the new
copy and the residual common label. Its leading coefficient exceeds the largest possible
negative contribution of the residual labels.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Copying a common label
  ][OpenAI2026EuclideanSpectrum]
-/

public section

namespace Cslib.PartyTensor

open Finset

variable {K I J Y : Type} [Field K] [Infinite K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [PseudoMetricSpace Y] {q : ℕ}

/-- Copy a common `q`-valued label to one new leg, retaining an independent common label at
the original legs. At the `J` legs the two registers are `H,V`, at the distinguished original
leg they are `h,v`, and at the new leg the copy is `g`. The required input diagonal has size
linear in `q`, including in positive characteristic. -/
theorem PricedSpace.price_copyCommonLabel_le (P : PricedSpace K Y) (z : I → Y)
    (t : PartyTensor K I) (π : J ⊕ Bool → I)
    (H V : ∀ j, t.Index (π (.inl j)) → Fin q)
    (h v : t.Index (π (.inr false)) → Fin q) (g : t.Index (π (.inr true)) → Fin q)
    (hcommon : ∀ x, t.entry x ≠ 0 → ∀ j, H j (x (π (.inl j))) = h (x (π (.inr false))))
    (keep : (∀ i, t.Index i) → Prop)
    (hkeep : ∀ x, keep x ↔ g (x (π (.inr true))) = h (x (π (.inr false))) ∧
      ∀ j, V j (x (π (.inl j))) = v (x (π (.inr false))))
    [DecidablePred keep] (hne : ∃ x, t.entry x ≠ 0 ∧ keep x) :
    P.price z (t.withEntry fun x => if keep x then t.entry x else 0) ≤
      P.price z (t * push π (unit K (J ⊕ Bool) (2 * (Fintype.card J + 1) * (q - 1) + 1))) := by
  classical
  let r := Fintype.card J
  let k := q - 1
  let w : ∀ j, t.Index (π j) → ℕ
    | .inl j, x => k - V j x
    | .inr false, x => k - h x + r * v x
    | .inr true, x => g x
  let m := (r + 1) * k
  let N := 2 * (r + 1) * k + 1
  have hbound (a : Fin q) : (a : ℕ) ≤ k := Nat.le_sub_one_of_lt a.isLt
  have hN (x : ∀ j, t.Index (π j)) : ∑ j, w j (x j) < N := by
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, w]
    have hb : ∑ j, (k - (V j (x (.inl j)) : ℕ)) ≤ r * k :=
      (sum_le_sum fun _ _ => Nat.sub_le ..).trans_eq (by simp [r])
    have hv := Nat.mul_le_mul_left r (hbound (v (x (.inr false))))
    have hg := hbound (g (x (.inr true)))
    unfold N
    rw [Nat.mul_assoc 2, Nat.succ_mul r]
    omega
  let E (x : ∀ i, t.Index i) := ∑ j, w j (x (π j)) = m
  let a (x : ∀ i, t.Index i) : ℤ := h (x (π (.inr false)))
  let b (x : ∀ i, t.Index i) : ℤ := v (x (π (.inr false)))
  let c (x : ∀ i, t.Index i) : ℤ := g (x (π (.inr true)))
  let u (x : ∀ i, t.Index i) (j : J) : ℤ := V j (x (π (.inl j)))
  have eqn (x) : E x ↔ c x = a x + ∑ j, u x j - r * b x := by
    unfold E
    rw [← Nat.cast_inj (R := ℤ)]
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, w, Nat.cast_add, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_sub (hbound _), sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, m, Nat.cast_one]
    dsimp [c, a, b, u, r]
    constructor <;> intro he <;> linarith
  have labels (x) : keep x ↔ c x = a x ∧ ∀ j, u x j = b x := by
    simp only [hkeep, c, a, b, u, Nat.cast_inj, Fin.val_inj]
  let T := t.withEntry fun x => if E x then t.entry x else 0
  have retained (x) (hk : keep x) : T.entry x = t.entry x := by
    obtain ⟨hc, hu⟩ := (labels x).mp hk
    have he : E x := (eqn x).mpr (by simp [hc, hu, r])
    simp [T, he]
  -- Off the copying face the integer square is at least one. Its coefficient covers
  -- the entire negative term r * b², even when all the residual labels are zero.
  let M : ℤ := r * (q : ℤ) ^ 2 + 1
  let W : ∀ j, t.Index (π j) → ℤ
    | .inl j, x => (V j x : ℤ) ^ 2 - 2 * M * (H j x : ℤ) * V j x
    | .inr false, x => M * (-(h x : ℤ) ^ 2 + 2 * r * (h x : ℤ) * v x) - r * (v x : ℤ) ^ 2
    | .inr true, x => M * (g x : ℤ) ^ 2
  let score (x : ∀ i, t.Index i) := ∑ j, W j (x (π j))
  have face (x : ∀ i, t.Index i) (hx : T.entry x ≠ 0) : 0 ≤ score x ∧ (score x = 0 ↔ keep x) := by
    have ⟨he, hn⟩ : E x ∧ t.entry x ≠ 0 := by simpa [T] using hx
    have hs : score x = M * (c x - a x) ^ 2 + (∑ j, u x j ^ 2) - r * b x ^ 2 := by
      simp only [score, W, Fintype.sum_sum_type, Fintype.sum_bool, hcommon x hn,
        sum_sub_distrib, ← mul_sum]
      change (∑ j, u x j ^ 2) - 2 * M * a x * (∑ j, u x j) +
        (M * c x ^ 2 + (M * (-(a x) ^ 2 + 2 * r * a x * b x) - r * b x ^ 2)) = _
      linear_combination -2 * M * a x * ((eqn x).mp he).symm
    rw [labels]
    by_cases hc : c x = a x
    · have hu : ∑ j, u x j = r * b x := by linarith [(eqn x).mp he]
      have variance : score x = ∑ j, (u x j - b x) ^ 2 := by
        rw [hs, hc, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
        simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hu, sum_const,
          card_univ, nsmul_eq_mul, ← show r = Fintype.card J from rfl]
        ring
      rw [variance]
      refine ⟨sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
      simp [sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), sub_eq_zero, hc]
    · have large : 1 ≤ (c x - a x) ^ 2 := by
        have := sq_pos_of_ne_zero (sub_ne_zero.mpr hc)
        omega
      have hb : b x ≤ q := Nat.cast_le.mpr (v (x (π (.inr false)))).isLt.le
      have small : (r : ℤ) * b x ^ 2 < M := by
        refine lt_add_of_le_of_pos (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ ?_ hb _) (by positivity)) zero_lt_one
        unfold b
        positivity
      have pos : 0 < score x := by
        rw [hs, sub_pos]
        have hM : 0 ≤ M := by positivity
        exact small.trans_le ((le_mul_of_one_le_right hM large).trans
          (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)))
      exact ⟨pos.le, iff_of_false pos.ne' (fun h => hc h.1)⟩
  obtain ⟨x₀, hx₀, hk₀⟩ := hne
  have hT : T.entry x₀ ≠ 0 := (retained x₀ hk₀).trans_ne hx₀
  have hp := P.price_zeroFace_le_of_legs z T π W (fun x hx => (face x hx).1)
    ⟨x₀, hT, (face x₀ hT).2.mpr hk₀⟩
  refine le_trans (le_of_eq ?_) (hp.trans (P.price_le_of_le z
    (sumWeightSlice_le_mul_push t π w (Fin.valEmbedding.trans (Infinite.natEmbedding K)) m hN) hT))
  refine congrArg (fun e => P.price z (t.withEntry e)) (funext fun x => ?_)
  change (if keep x then t.entry x else 0) = if score x = 0 then T.entry x else 0
  by_cases hx : T.entry x = 0
  · simp only [hx, ite_self, ite_eq_right_iff]
    exact fun h => (retained x h).symm.trans hx
  · exact (if_ctx_congr (face x hx).2 (retained x) (fun _ => rfl)).symm

end Cslib.PartyTensor
