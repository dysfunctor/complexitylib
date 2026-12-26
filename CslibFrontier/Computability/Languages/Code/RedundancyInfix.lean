/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Redundancy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Data.List.WordsOfLength
import Mathlib.Data.Set.Finite.List

/-!
# Infix codes for the natural numbers have logarithmic redundancy

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §11, Theorem 11.5(3), p. 591] state,
citing Levenshtein, that for every injective, length-monotonic mapping `κ : ℕ₀ → X*` whose image
`K_κ` is a solid code, the redundancy satisfies `ϱ_κ(n) ≥ c₁ log_r n + c₂` for some constants
`c₁ > 0` and `c₂`, where `|X| = r > 1` (the redundancy `ϱ_κ` is `Cslib.Language.redundancy`).
After Theorem 11.5 the chapter remarks that this penalty is due to solid codes being infix codes,
not to overlap-freeness. Accordingly, this module proves the bound for every injective,
length-monotonic `κ` whose image is infix-free (`Cslib.Language.exists_mul_logb_add_le_redundancy`),
and derives the solid-code statement (`Cslib.Language.IsSolid.exists_mul_logb_add_le_redundancy`).

The chapter gives no proof; the following argument is original (Levenshtein's paper, [84] of the
chapter, was not consulted). By monotonicity `w = κ(0)` is a shortest word of `K_κ`; it is
nonempty, and, `K_κ` being infix-free, no other word of `K_κ` contains `w` as an infix. With
`m = |w|`, cut a word of length at least `m + 1` that avoids `w` into its first `m + 1` letters and
the rest: the first block is not `w a` for a fixed letter `a`, so there are at most
`p = r^(m+1) - 1` choices for it. Hence the number `S(L)` of words of length at most `L` avoiding
`w` satisfies `S(L + m + 1) ≤ S(m) + p S(L)`, and so `S(L) + S(m) ≤ 2 S(m) p^⌊L/(m+1)⌋`. The `n`
words `κ(1), …, κ(n)` avoid `w` and have length at most `|κ(n)|`, so
`log_r n ≤ log_r (2 S(m)) + |κ(n)| log_r p / (m + 1)`, and `log_r p < m + 1` gives the bound with
`c₁ = (m + 1) / log_r p - 1`.

The source assumes `r > 1`; the Lean statements need no assumption on the alphabet, since over an
alphabet with at most one letter no injective `κ` has an infix-free image.

## Main results

* `Cslib.Language.exists_mul_logb_add_le_redundancy`: `ϱ_κ(n) ≥ c₁ log_r n + c₂` for `n ≥ 1`
  when `κ` is injective and length-monotonic and `K_κ` is infix-free.
* `Cslib.Language.IsSolid.exists_mul_logb_add_le_redundancy`: Theorem 11.5(3).

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

variable {α : Type*} [Fintype α]

/-- The words of length at most `L` that do not contain `w` as an infix. -/
private def avoiders (w : List α) (L : ℕ) : Set (List α) :=
  {u | u.length ≤ L ∧ ¬w <:+: u}

omit [Fintype α] in
private theorem finite_avoiders [Finite α] (w : List α) (L : ℕ) : (avoiders w L).Finite :=
  (List.finite_length_le α L).subset fun _ h => h.1

omit [Fintype α] in
private theorem avoiders_mono (w : List α) {L L' : ℕ} (h : L ≤ L') :
    avoiders w L ⊆ avoiders w L' :=
  fun _ hu => ⟨hu.1.trans h, hu.2⟩

/-- At most `r^(m+1) - 1` words of length `m + 1` avoid a nonempty word `w` of length `m`. -/
private theorem ncard_block_le {w : List α} (hw : w ≠ []) :
    {b : List α | b.length = w.length + 1 ∧ ¬w <:+: b}.ncard ≤
      Fintype.card α ^ (w.length + 1) - 1 := by
  obtain ⟨a, -⟩ := List.exists_mem_of_ne_nil _ hw
  have hall := Cslib.ForMathlib.List.ncard_setOf_length_eq α (w.length + 1)
  have hsub : {b : List α | b.length = w.length + 1 ∧ ¬w <:+: b} ⊆
      {b : List α | b.length = w.length + 1} \ {w ++ [a]} := fun b ⟨hb, hwb⟩ =>
    ⟨hb, fun h => hwb (by rw [Set.mem_singleton_iff.1 h]; exact (List.prefix_append _ _).isInfix)⟩
  refine (Set.ncard_le_ncard hsub (List.finite_length_eq α _).sdiff).trans_eq ?_
  rw [Set.ncard_sdiff_singleton_of_mem (by simp), hall]

/-- The recurrence `S(L + m + 1) ≤ S(m) + (r^(m+1) - 1) S(L)`. -/
private theorem ncard_avoiders_add_le {w : List α} (hw : w ≠ []) (L : ℕ) :
    (avoiders w (L + (w.length + 1))).ncard ≤
      (avoiders w w.length).ncard +
        (Fintype.card α ^ (w.length + 1) - 1) * (avoiders w L).ncard := by
  set B := {b : List α | b.length = w.length + 1 ∧ ¬w <:+: b}
  have hsub : avoiders w (L + (w.length + 1)) ⊆ avoiders w w.length ∪
      (fun x : List α × List α => x.1 ++ x.2) '' (B ×ˢ avoiders w L) := by
    rintro u ⟨hu, hwu⟩
    by_cases hl : u.length ≤ w.length
    · exact Or.inl ⟨hl, hwu⟩
    refine Or.inr ⟨(u.take (w.length + 1), u.drop (w.length + 1)),
      ⟨⟨?_, ?_⟩, show _ ∧ ¬_ from ⟨?_, ?_⟩⟩, List.take_append_drop _ _⟩
    · simp only [List.length_take]
      omega
    · exact fun h => hwu (h.trans (List.take_prefix _ _).isInfix)
    · simp only [List.length_drop]
      omega
    · exact fun h => hwu (h.trans (List.drop_suffix _ _).isInfix)
  have hB : B.Finite := (List.finite_length_eq α (w.length + 1)).subset fun _ h => h.1
  have hfin : (B ×ˢ avoiders w L).Finite := hB.prod (finite_avoiders w L)
  calc (avoiders w (L + (w.length + 1))).ncard
      ≤ (avoiders w w.length ∪ (fun x : List α × List α => x.1 ++ x.2) ''
          (B ×ˢ avoiders w L)).ncard :=
        Set.ncard_le_ncard hsub ((finite_avoiders w _).union (hfin.image _))
    _ ≤ (avoiders w w.length).ncard + (B ×ˢ avoiders w L).ncard :=
        (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_image_le hfin) _)
    _ ≤ _ := by
        rw [Set.ncard_prod]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (ncard_block_le hw)) _

/-- `S(L) + S(m) ≤ 2 S(m) p^⌊L/(m+1)⌋` for `p = r^(m+1) - 1 ≥ 2`. -/
private theorem ncard_avoiders_le {w : List α} (hw : w ≠ [])
    (hp : 2 ≤ Fintype.card α ^ (w.length + 1) - 1) (L : ℕ) :
    (avoiders w L).ncard + (avoiders w w.length).ncard ≤
      2 * (avoiders w w.length).ncard *
        (Fintype.card α ^ (w.length + 1) - 1) ^ (L / (w.length + 1)) := by
  set A := (avoiders w w.length).ncard
  set p := Fintype.card α ^ (w.length + 1) - 1
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    by_cases hL : L ≤ w.length
    · have := Set.ncard_le_ncard (avoiders_mono w hL) (finite_avoiders w _)
      rw [Nat.div_eq_of_lt (by omega), pow_zero]
      omega
    obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le' (show w.length + 1 ≤ L by omega)
    have h1 := ncard_avoiders_add_le hw L'
    have h2 := ih L' (by omega)
    rw [Nat.add_div_right _ (by omega), pow_succ]
    calc (avoiders w (L' + (w.length + 1))).ncard + A
        ≤ p * ((avoiders w L').ncard + A) := by nlinarith
      _ ≤ p * (2 * A * p ^ (L' / (w.length + 1))) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring

/-- If `κ` is injective and length-monotonic with infix-free image, then `κ 0` is nonempty and
`p = r^(|κ 0| + 1) - 1 ≥ 2`. -/
private theorem ne_nil_and_two_le {κ : ℕ → List α} (hinj : Function.Injective κ)
    (hmono : Monotone fun i => (κ i).length) (hK : IsInfixFree (Set.range κ)) :
    κ 0 ≠ [] ∧ 2 ≤ Fintype.card α ∧ 2 ≤ Fintype.card α ^ ((κ 0).length + 1) - 1 := by
  have h01 : κ 0 ≠ κ 1 := fun h => absurd (hinj h) (by omega)
  have hne : κ 0 ≠ [] := fun h =>
    h01 (hK _ ⟨0, rfl⟩ _ ⟨1, rfl⟩ (by rw [h]; exact List.nil_infix))
  obtain ⟨a, -⟩ := List.exists_mem_of_ne_nil _ hne
  have h1 : 1 ≤ Fintype.card α := Fintype.card_pos_iff.2 ⟨a⟩
  have hr : 2 ≤ Fintype.card α := by
    by_contra h2
    have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have hle : (κ 0).length ≤ (κ 1).length := hmono (by omega)
    exact h01 (hK _ ⟨0, rfl⟩ _ ⟨1, rfl⟩ (List.prefix_iff_eq_take.2
      (List.ext_getElem (by simp; omega) fun _ _ _ => Subsingleton.elim _ _)).isInfix)
  have hm := List.length_pos_of_ne_nil hne
  have : 2 ^ 2 ≤ Fintype.card α ^ ((κ 0).length + 1) :=
    (Nat.pow_le_pow_left hr 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨hne, hr, by omega⟩

/-- The `n` words `κ 1, …, κ n` avoid `κ 0`, so `n ≤ 2 S(m) p^⌊|κ n|/(m+1)⌋`. -/
private theorem le_mul_pow {κ : ℕ → List α} (hinj : Function.Injective κ)
    (hmono : Monotone fun i => (κ i).length) (hK : IsInfixFree (Set.range κ)) (n : ℕ) :
    n ≤ 2 * (avoiders (κ 0) (κ 0).length).ncard *
      (Fintype.card α ^ ((κ 0).length + 1) - 1) ^ ((κ n).length / ((κ 0).length + 1)) := by
  classical
  obtain ⟨hne, -, hp⟩ := ne_nil_and_two_le hinj hmono hK
  have hsub : (((Finset.Icc 1 n).image κ : Finset (List α)) : Set (List α)) ⊆
      avoiders (κ 0) (κ n).length := by
    intro u hu
    simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc] at hu
    obtain ⟨i, ⟨hi1, hin⟩, rfl⟩ := hu
    exact ⟨hmono hin, fun h => absurd (hinj (hK _ ⟨0, rfl⟩ _ ⟨i, rfl⟩ h)) (by omega)⟩
  have hcard := Set.ncard_le_ncard hsub (finite_avoiders _ _)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, Nat.card_Icc,
    Nat.add_sub_cancel] at hcard
  exact (hcard.trans (Nat.le_add_right _ _)).trans (ncard_avoiders_le hne hp _)

/-- [JurgensenKonstantinidis1997, Theorem 11.5(3), p. 591], for infix codes: if `κ : ℕ → X*` is
injective and length-monotonic and its image `K_κ` is infix-free, then
`ϱ_κ(n) ≥ c₁ log_r n + c₂` for all `n ≥ 1`, for some constants `c₁ > 0` and `c₂`, where
`r = |X|`. The proof is original; one can take `c₁ = (m + 1) / log_r (r^(m+1) - 1) - 1` with
`m = |κ 0|`. -/
theorem exists_mul_logb_add_le_redundancy {κ : ℕ → List α} (hinj : Function.Injective κ)
    (hmono : Monotone fun i => (κ i).length) (hK : IsInfixFree (Set.range κ)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, 1 ≤ n →
      c₁ * Real.logb (Fintype.card α) n + c₂ ≤ (redundancy κ n : ℝ) := by
  obtain ⟨hne, hr, hp2⟩ := ne_nil_and_two_le hinj hmono hK
  have hN := le_mul_pow hinj hmono hK
  have hnat : ∀ n : ℕ, (Nat.log (Fintype.card α) n : ℝ) ≤ Real.logb (Fintype.card α) n :=
    fun n => Real.natLog_le_logb n _
  simp only [redundancy]
  set m := (κ 0).length
  set A := (avoiders (κ 0) m).ncard
  set p := Fintype.card α ^ (m + 1) - 1
  set b : ℝ := (Fintype.card α : ℝ)
  have hb : 1 < b := by simp only [b]; exact_mod_cast hr
  have hpr : (p : ℝ) < b ^ (m + 1) := by
    have : p < Fintype.card α ^ (m + 1) := by
      have := Nat.one_le_pow (m + 1) _ (by omega : 0 < Fintype.card α)
      omega
    simp only [b]
    exact_mod_cast this
  set lam := Real.logb b p
  have hlam0 : 0 < lam := Real.logb_pos hb (by exact_mod_cast (by omega : 1 < p))
  have hlam : lam < m + 1 := by
    have := Real.logb_lt_logb hb (by positivity) hpr
    rwa [Real.logb_pow, Real.logb_self_eq_one hb, mul_one, Nat.cast_add, Nat.cast_one] at this
  set c := Real.logb b (2 * A)
  refine ⟨(m + 1) / lam - 1, -((m + 1) * c / lam) - 1,
    by rw [sub_pos, lt_div_iff₀ hlam0]; linarith, fun n hn => ?_⟩
  have hA : 0 < 2 * A := Nat.pos_of_ne_zero fun h => by
    have := hN n
    rw [h, zero_mul] at this
    omega
  have hlog : Real.logb b n ≤ c + (((κ n).length / (m + 1) : ℕ) : ℝ) * lam := by
    have : (n : ℝ) ≤ ((2 * A : ℕ) : ℝ) * (p : ℝ) ^ ((κ n).length / (m + 1)) := by
      exact_mod_cast hN n
    calc Real.logb b n
        ≤ Real.logb b (((2 * A : ℕ) : ℝ) * (p : ℝ) ^ ((κ n).length / (m + 1))) :=
          Real.logb_le_logb_of_le hb (by exact_mod_cast hn) this
      _ = c + _ := by
          rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
          push_cast
          rfl
  have hdiv : (((κ n).length / (m + 1) : ℕ) : ℝ) ≤ ((κ n).length : ℝ) / (m + 1) := by
    have := Nat.cast_div_le (α := ℝ) (m := (κ n).length) (n := m + 1)
    push_cast at this
    exact this
  have key : ((m : ℝ) + 1) / lam * (Real.logb b n - c) ≤ (κ n).length := by
    have h1 := mul_le_mul_of_nonneg_right hdiv hlam0.le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ hlam0]
    nlinarith
  have e : ((m : ℝ) + 1) / lam * (Real.logb b n - c) =
      (m + 1) / lam * Real.logb b n - (m + 1) * c / lam := by ring
  have := hnat n
  push_cast
  linarith

/-- [JurgensenKonstantinidis1997, Theorem 11.5(3), p. 591]: if `κ : ℕ → X*` is injective and
length-monotonic and its image `K_κ` is a solid code, then `ϱ_κ(n) ≥ c₁ log_r n + c₂` for all
`n ≥ 1`, for some constants `c₁ > 0` and `c₂`, where `r = |X|`. -/
theorem IsSolid.exists_mul_logb_add_le_redundancy {κ : ℕ → List α}
    (hK : IsSolid (Set.range κ)) (hinj : Function.Injective κ)
    (hmono : Monotone fun i => (κ i).length) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ n : ℕ, 1 ≤ n →
      c₁ * Real.logb (Fintype.card α) n + c₂ ≤ (redundancy κ n : ℝ) :=
  Language.exists_mul_logb_add_le_redundancy hinj hmono hK.2.1

/- Non-vacuity of `IsSolid.exists_mul_logb_add_le_redundancy`: over `{0, 1, 2}`, the mapping
`i ↦ 0 1ⁱ 2` is injective and length-monotonic, and its image is an (infinite) solid code. -/
private example : let κ : ℕ → List (Fin 3) := fun i => 0 :: (List.replicate i 1 ++ [2])
    Function.Injective κ ∧ Monotone (fun i => (κ i).length) ∧ IsSolid (Set.range κ) := by
  intro κ
  have hc : ∀ i, (κ i).count 0 = 1 ∧ (κ i).count 2 = 1 := fun i => by
    simp [κ, List.count_replicate]
  have hrev : ∀ i, (κ i).reverse = 2 :: (List.replicate i 1 ++ [0]) := fun i => by
    simp [κ, List.reverse_replicate]
  refine ⟨fun i j h => by simpa [κ] using congrArg List.length h,
    fun i j h => by simpa [κ] using h, by simp [κ], ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ⟨s, t, h⟩
    obtain rfl : s = [] := by
      rcases s with _ | ⟨c, s⟩
      · rfl
      have hcj := (hc j).1
      have h0 : c = 0 := by simpa [κ] using congrArg List.head? h
      rw [← h] at hcj
      simp [h0, (hc i).1] at hcj
    obtain rfl : t = [] := by
      rcases t.eq_nil_or_concat with rfl | ⟨t, c, rfl⟩
      · rfl
      have hcj := (hc j).2
      have h2 : c = 2 := by simpa [hrev] using congrArg (fun l => l.reverse.head?) h
      rw [← h] at hcj
      simp [h2, (hc i).2] at hcj
    simpa using h
  · rintro u₁ u₂ u₃ h₁ h₂ - h ⟨j, hj⟩
    obtain ⟨i, hi⟩ := h
    obtain ⟨c, u₂, rfl⟩ := List.exists_cons_of_ne_nil h₂
    obtain ⟨d, u₁, rfl⟩ := List.exists_cons_of_ne_nil h₁
    have hc0 : c = 0 := by simpa [κ] using (congrArg List.head? hj).symm
    have hd0 : d = 0 := by simpa [κ] using (congrArg List.head? hi).symm
    have := (hc i).1
    rw [hi] at this
    simp [hc0, hd0] at this

end Cslib.Language
