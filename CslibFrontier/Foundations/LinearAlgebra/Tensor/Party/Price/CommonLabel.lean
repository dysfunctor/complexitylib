/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Placed
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Copying

/-!
# Copying a common label with a diagonal

A tensor whose legs share a common `q`-valued label can copy that label to one new leg
while keeping an independent common label at the original legs. Following the common-label
construction of [OpenAI2026EuclideanSpectrum], a diagonal of size linear in `q` imposes one
integer equation on the labels. A single sum of local integral weights then selects the
new copy and the residual common label. Its leading coefficient exceeds the largest possible
negative contribution of the residual labels, so no lower-order face survives. The size of
the diagonal does not depend on the characteristic of the field.

## Main results

* `Cslib.PartyTensor.PricedSpace.price_copyCommonLabel_le`: copying a common label costs at
  most the price of the tensor times a diagonal of size `2 * (r + 1) * (q - 1) + 1` on the
  `r + 2` legs involved.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Copying a common label
  ][OpenAI2026EuclideanSpectrum]
-/

public section

namespace Cslib.PartyTensor

open Finset

/-- On the plane `c = a + ∑ j, u j - r * b`, with `r` the number of residual labels, the
score `M * (c - a) ^ 2 + ∑ j, u j ^ 2 - r * b ^ 2` is nonnegative and vanishes exactly at
`c = a` and `u = b`. Off `c = a` the square is at least one, and `M` exceeds the largest
negative term. On `c = a` the score is the variance of the `u j` about `b`. -/
private theorem score_nonneg_and_eq_zero_iff {J : Type*} [Fintype J] {q : ℕ} (a b c M : ℤ)
    (u : J → ℤ) (hb₀ : 0 ≤ b) (hb : b ≤ q) (hM : Fintype.card J * (q : ℤ) ^ 2 < M)
    (he : c = a + ∑ j, u j - Fintype.card J * b) :
    0 ≤ M * (c - a) ^ 2 + ∑ j, u j ^ 2 - Fintype.card J * b ^ 2 ∧
      (M * (c - a) ^ 2 + ∑ j, u j ^ 2 - Fintype.card J * b ^ 2 = 0 ↔
        c = a ∧ ∀ j, u j = b) := by
  by_cases hc : c = a
  · have hu : ∑ j, u j = Fintype.card J * b := by linarith
    have variance : M * (c - a) ^ 2 + ∑ j, u j ^ 2 - Fintype.card J * b ^ 2 =
        ∑ j, (u j - b) ^ 2 := by
      simp only [hc, sub_self, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
        hu, sum_const, card_univ, nsmul_eq_mul]
      ring
    rw [variance]
    refine ⟨sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
    simp [sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), sub_eq_zero, hc]
  · have large : 1 ≤ (c - a) ^ 2 := by
      have := sq_pos_of_ne_zero (sub_ne_zero.mpr hc)
      omega
    have small : Fintype.card J * b ^ 2 < M :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb₀ hb 2) (by positivity)).trans_lt hM
    have hsq : 0 ≤ ∑ j, u j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have pos : 0 < M * (c - a) ^ 2 + ∑ j, u j ^ 2 - Fintype.card J * b ^ 2 := by
      have hM₀ : 0 ≤ M := (by positivity : (0 : ℤ) ≤ Fintype.card J * (q : ℤ) ^ 2).trans hM.le
      nlinarith
    exact ⟨pos.le, iff_of_false pos.ne' fun h => hc h.1⟩

variable {K Y : Type*} {I J : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] {q : ℕ}

/-- A diagonal of size `2 * (r + 1) * (q - 1) + 1` on the `r + 2` legs `π` imposes the integer
equation `g = h + ∑ j, V j - r * v` on `q`-valued labels, where `r` is the number of `J` legs.
After shifting, both sides are sums of local labels below the diagonal size. -/
private theorem labelEquation_le_mul_push [Infinite K] (t : PartyTensor K I) (π : J ⊕ Bool → I)
    (V : ∀ j, t.Index (π (.inl j)) → Fin q) (h v : t.Index (π (.inr false)) → Fin q)
    (g : t.Index (π (.inr true)) → Fin q) :
    t.withEntry (fun x => if (g (x (π (.inr true))) : ℤ) = h (x (π (.inr false))) +
        ∑ j, (V j (x (π (.inl j))) : ℤ) - Fintype.card J * v (x (π (.inr false)))
      then t.entry x else 0) ≤
      t * push π (unit K (J ⊕ Bool) (2 * (Fintype.card J + 1) * (q - 1) + 1)) := by
  let r := Fintype.card J
  let k := q - 1
  let w : ∀ j, t.Index (π j) → ℕ
    | .inl j, x => k - V j x
    | .inr false, x => k - h x + r * v x
    | .inr true, x => g x
  have hbound (a : Fin q) : (a : ℕ) ≤ k := Nat.le_sub_one_of_lt a.isLt
  have hN (x : ∀ j, t.Index (π j)) : ∑ j, w j (x j) < 2 * (r + 1) * k + 1 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, w]
    have hb : ∑ j, (k - (V j (x (.inl j)) : ℕ)) ≤ r * k :=
      (sum_le_sum fun _ _ => Nat.sub_le ..).trans_eq (by simp [r])
    have hv := Nat.mul_le_mul_left r (hbound (v (x (.inr false))))
    have hg := hbound (g (x (.inr true)))
    rw [Nat.mul_assoc 2, Nat.succ_mul r]
    omega
  have eqn (x : ∀ i, t.Index i) : ∑ j, w j (x (π j)) = (r + 1) * k ↔
      (g (x (π (.inr true))) : ℤ) = h (x (π (.inr false))) +
        ∑ j, (V j (x (π (.inl j))) : ℤ) - r * v (x (π (.inr false))) := by
    rw [← Nat.cast_inj (R := ℤ)]
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, w, Nat.cast_add, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_sub (hbound _), sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_one]
    constructor <;> intro he <;> linarith
  simpa only [eqn] using sumWeightSlice_le_mul_push t π w
    (Fin.valEmbedding.trans (Infinite.natEmbedding K)) ((r + 1) * k) hN

/-- A tensor with no nonzero entry has price `0`. This is at most the price of any tensor,
since a nonzero tensor has spectral value at least one. -/
private theorem PricedSpace.price_le_of_entry_eq_zero [Nonempty I] [PseudoMetricSpace Y]
    (P : PricedSpace K Y) (z : I → Y) {s t : PartyTensor K I} (hs : ∀ x, s.entry x = 0) :
    P.price z s ≤ P.price z t := by
  rw [PricedSpace.price, (P.point z).toUpperFunctional.eq_zero hs, Real.log_zero, mul_zero]
  refine mul_nonneg (P.scale_nonneg z) ?_
  by_cases ht : ∃ y, t.entry y ≠ 0
  · exact Real.log_nonneg ((P.point z).toUpperFunctional.one_le ht.choose_spec)
  · push Not at ht
    rw [(P.point z).toUpperFunctional.eq_zero ht, Real.log_zero]

/-- Copy a common `q`-valued label to one new leg, retaining an independent common label at
the original legs. At the `J` legs the two registers are `H,V`, at the distinguished original
leg they are `h,v`, and at the new leg the copy is `g`. The required input diagonal has size
linear in `q`, including in positive characteristic. The retained face is any predicate `keep`
equivalent to `g = h ∧ ∀ j, V j = v`, so that callers may state it in their own form. -/
theorem PricedSpace.price_copyCommonLabel_le [Infinite K] [PseudoMetricSpace Y]
    (P : PricedSpace K Y) (z : I → Y) (t : PartyTensor K I) (π : J ⊕ Bool → I)
    (H V : ∀ j, t.Index (π (.inl j)) → Fin q)
    (h v : t.Index (π (.inr false)) → Fin q) (g : t.Index (π (.inr true)) → Fin q)
    (hcommon : ∀ x, t.entry x ≠ 0 → ∀ j, H j (x (π (.inl j))) = h (x (π (.inr false))))
    (keep : (∀ i, t.Index i) → Prop)
    (hkeep : ∀ x, keep x ↔ g (x (π (.inr true))) = h (x (π (.inr false))) ∧
      ∀ j, V j (x (π (.inl j))) = v (x (π (.inr false))))
    [DecidablePred keep] :
    P.price z (t.withEntry fun x => if keep x then t.entry x else 0) ≤
      P.price z (t * push π (unit K (J ⊕ Bool) (2 * (Fintype.card J + 1) * (q - 1) + 1))) := by
  classical
  by_cases hne : ∃ x, t.entry x ≠ 0 ∧ keep x
  swap
  · have : Nonempty I := ⟨π (.inr true)⟩
    refine P.price_le_of_entry_eq_zero z fun x => ?_
    rw [withEntry_entry]
    split_ifs with hk
    exacts [not_not.mp fun hx => hne ⟨x, hx, hk⟩, rfl]
  let r : ℤ := Fintype.card J
  let a (x : ∀ i, t.Index i) : ℤ := h (x (π (.inr false)))
  let b (x : ∀ i, t.Index i) : ℤ := v (x (π (.inr false)))
  let c (x : ∀ i, t.Index i) : ℤ := g (x (π (.inr true)))
  let u (x : ∀ i, t.Index i) (j : J) : ℤ := V j (x (π (.inl j)))
  let E (x : ∀ i, t.Index i) := c x = a x + ∑ j, u x j - r * b x
  have labels (x) : keep x ↔ c x = a x ∧ ∀ j, u x j = b x := by
    simp only [hkeep, c, a, b, u, Nat.cast_inj, Fin.val_inj]
  let T := t.withEntry fun x => if E x then t.entry x else 0
  have retained (x) (hk : keep x) : T.entry x = t.entry x := by
    obtain ⟨hc, hu⟩ := (labels x).mp hk
    have he : E x := by simp [E, hc, hu, r]
    simp [T, he]
  -- The weights are centred at `H = h`, so on the support their sum is the score of
  -- `score_nonneg_and_eq_zero_iff` with `M = r * q ^ 2 + 1`.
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
      linear_combination -2 * M * a x * he.symm
    rw [hs, labels]
    exact score_nonneg_and_eq_zero_iff (q := q) _ _ _ _ _ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (v (x (π (.inr false)))).isLt.le) (lt_add_one _) he
  obtain ⟨x₀, hx₀, hk₀⟩ := hne
  have hT : T.entry x₀ ≠ 0 := (retained x₀ hk₀).trans_ne hx₀
  have hp := P.price_zeroFace_le_of_legs z T π W (fun x hx => (face x hx).1)
    ⟨x₀, hT, (face x₀ hT).2.mpr hk₀⟩
  refine (le_of_eq ?_).trans (hp.trans (P.price_le_of_le z
    (labelEquation_le_mul_push t π V h v g) hT))
  refine congrArg (fun e => P.price z (t.withEntry e)) (funext fun x => ?_)
  change (if keep x then t.entry x else 0) = if score x = 0 then T.entry x else 0
  by_cases hx : T.entry x = 0
  · simp only [hx, ite_self, ite_eq_right_iff]
    exact fun h => (retained x h).symm.trans hx
  · exact (if_ctx_congr (face x hx).2 (retained x) (fun _ => rfl)).symm

end Cslib.PartyTensor
