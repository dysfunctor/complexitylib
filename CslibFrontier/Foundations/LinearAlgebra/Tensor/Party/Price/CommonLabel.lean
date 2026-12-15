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
to impose one integer equation. Two nonnegative sums of local integral weights on successive
supports then give the new copy and the residual common label.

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
  have hbound (a : Fin q) : (a : ℕ) ≤ k := by have := a.isLt; dsimp [k]; omega
  have hN (x : ∀ j, t.Index (π j)) : ∑ j, w j (x j) < N := by
    simp only [Fintype.sum_sum_type, Fintype.sum_bool, w]
    have hb : ∑ j, (k - (V j (x (.inl j)) : ℕ)) ≤ r * k :=
      (sum_le_sum fun _ _ => Nat.sub_le ..).trans_eq (by simp [r])
    have hv := Nat.mul_le_mul_left r (hbound (v (x (.inr false))))
    have hg := hbound (g (x (.inr true)))
    dsimp [N]
    nlinarith [Nat.sub_le k (h (x (.inr false)))]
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
  let w₁ : ∀ j, t.Index (π j) → ℤ
    | .inl j, x => -2 * (H j x : ℤ) * V j x
    | .inr false, x => -(h x : ℤ) ^ 2 + 2 * r * (h x : ℤ) * v x
    | .inr true, x => (g x : ℤ) ^ 2
  let w₂ : ∀ j, t.Index (π j) → ℤ
    | .inl j, x => (V j x : ℤ) ^ 2
    | .inr false, x => -(r : ℤ) * (v x : ℤ) ^ 2
    | .inr true, _ => 0
  let s₁ (x : ∀ i, t.Index i) := ∑ j, w₁ j (x (π j))
  let s₂ (x : ∀ i, t.Index i) := ∑ j, w₂ j (x (π j))
  have hs₁ (x) (hx : t.entry x ≠ 0) (he : E x) : s₁ x = (c x - a x) ^ 2 := by
    have hh := hcommon x hx
    simp only [s₁, Fintype.sum_sum_type, Fintype.sum_bool, w₁, hh, ← mul_sum]
    change -2 * a x * (∑ j, u x j) + (c x ^ 2 + (-(a x) ^ 2 + 2 * r * a x * b x)) = _
    linear_combination -2 * a x * (eqn x |>.mp he).symm
  have hs₂ (x) (he : E x) (hc : c x = a x) :
      s₂ x = ∑ j, (u x j - b x) ^ 2 := by
    have hh : ∑ j, u x j = r * b x := by linarith [(eqn x).mp he]
    simp only [s₂, Fintype.sum_sum_type, Fintype.sum_bool, w₂, zero_add]
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hh, sum_const,
      card_univ, nsmul_eq_mul]
    change (∑ j, u x j ^ 2) + -(r : ℤ) * b x ^ 2 = _
    simp only [← show r = Fintype.card J from rfl]
    ring
  let T := t.withEntry fun x => if E x then t.entry x else 0
  let U := T.withEntry fun x => if s₁ x = 0 then T.entry x else 0
  have hu (x) : U.entry x ≠ 0 ↔ t.entry x ≠ 0 ∧ E x ∧ c x = a x := by
    change (if s₁ x = 0 then (if E x then t.entry x else 0) else 0) ≠ 0 ↔ _
    by_cases hx : t.entry x = 0
    · simp [hx]
    by_cases he : E x
    · simp [hx, he, hs₁ x hx he, sub_eq_zero]
    · simp [he]
  have hk (x) (hkx : keep x) : E x ∧ c x = a x ∧ ∀ j, u x j = b x := by
    obtain ⟨hgh, hv⟩ := (hkeep x).1 hkx
    have hg' : c x = a x := by dsimp [c, a]; exact_mod_cast congrArg Fin.val hgh
    have hv' (j) : u x j = b x := by dsimp [u, b]; exact_mod_cast congrArg Fin.val (hv j)
    refine ⟨(eqn x).2 ?_, hg', hv'⟩
    simp [hv', hg', r]
  obtain ⟨x₀, hx₀, hk₀⟩ := hne
  obtain ⟨he₀, hc₀, hv₀⟩ := hk x₀ hk₀
  have ht₀ : T.entry x₀ ≠ 0 := by simpa [T, he₀] using hx₀
  have hu₀ := (hu x₀).2 ⟨hx₀, he₀, hc₀⟩
  have hp := P.price_zeroFace_le_of_legs z T π w₁ (fun x hx => ?_) ⟨x₀, ht₀, ?_⟩
  · have hp' := P.price_zeroFace_le_of_legs z U π w₂ (fun x hx => ?_) ⟨x₀, hu₀, ?_⟩
    · have hentry (x) : (if s₂ x = 0 then U.entry x else 0) = if keep x then t.entry x else 0 := by
        by_cases hux : U.entry x = 0
        · by_cases hkeepx : keep x
          · obtain ⟨he, hc, _⟩ := hk x hkeepx
            have hx : t.entry x = 0 := by
              by_contra hn
              exact (hu x).2 ⟨hn, he, hc⟩ hux
            simp [hux, hx]
          · simp [hux, hkeepx]
        obtain ⟨hx, he, hc⟩ := (hu x).1 hux
        have hs : s₂ x = 0 ↔ keep x := by
          rw [hs₂ x he hc, sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _, hkeep]
          simp only [mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero]
          constructor
          · intro hall
            exact ⟨Fin.ext (by dsimp [c, a] at hc; exact_mod_cast hc), fun j =>
              Fin.ext (by have hj := hall j; dsimp [u, b] at hj; exact_mod_cast hj)⟩
          · exact fun ⟨_, hall⟩ j => by dsimp [u, b]; exact_mod_cast congrArg Fin.val (hall j)
        simp [U, T, he, hs₁ x hx he, hc, hs]
      have hj : P.price z (U.withEntry fun x => if s₂ x = 0 then U.entry x else 0) =
          P.price z (t.withEntry fun x => if keep x then t.entry x else 0) :=
        congrArg (fun e => P.price z (t.withEntry e)) (funext hentry)
      exact hj.ge.trans (hp'.trans (hp.trans (P.price_le_of_le z
        (sumWeightSlice_le_mul_push t π w
          (Fin.valEmbedding.trans (Infinite.natEmbedding K)) m hN) ht₀)))
    · obtain ⟨_, he, hc⟩ := (hu x).1 hx
      change 0 ≤ s₂ x
      rw [hs₂ x he hc]
      exact sum_nonneg fun _ _ => sq_nonneg _
    · exact (hs₂ x₀ he₀ hc₀).trans (by simp [hv₀])
  · change (if E x then t.entry x else 0) ≠ 0 at hx
    split at hx
    · rename_i he
      change 0 ≤ s₁ x
      rw [hs₁ x hx he]
      exact sq_nonneg _
    · exact (hx rfl).elim
  · exact (hs₁ x₀ hx₀ he₀).trans (by rw [hc₀]; simp)

end Cslib.PartyTensor
