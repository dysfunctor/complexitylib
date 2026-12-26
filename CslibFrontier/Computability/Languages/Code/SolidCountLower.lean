/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Solid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogEstimates
import CslibFrontier.Foundations.Data.List.WordsOfLength
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A lower bound on the size of solid codes of fixed word length

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §11, Theorem 11.4, p. 590] write
`μ_solid(n)` for the maximal number of code words of a solid code in `Xⁿ`, where `|X| = r > 1`,
and state, citing Levenshtein ([77], [84] of the chapter),
`(1 - 1/n)^(n-1) rⁿ / n ≥ μ_solid(n) ≳ rⁿ ln r / (n r^(r/(r-1)))`,
where `f ≳ g` means `liminf_{n → ∞} f(n) / g(n) ≥ 1` (p. 590). The upper bound is
`IsSolid.ncard_le_of_forall_length_eq`
(`CslibFrontier/Computability/Languages/Code/SolidCount.lean`). This module proves the lower
bound. The chapter gives no proof; the construction and the estimates below were written for
this formalization (neither [77] nor [84] was consulted).

## Construction

Fix a letter `z` and `k ∈ ℕ`. The language `zeroRunCode z k m` consists of the words `zᵏ c v c'`
with letters `c, c' ≠ z` and a word `v` of length `m` that has no infix `zᵏ` (so it is empty for
`k = 0`). All its words have length `m + k + 2`, and it is a solid code (`isSolid_zeroRunCode`):
the only occurrence of `zᵏ` in a code word is its prefix, and a code word ends with a letter
`≠ z`.

## Counting

Let `F m` be the number of words of length `m` without infix `zᵏ`. Appending a letter gives
`r F (m + k) ≤ F (m + k + 1) + (r - 1) F m`, which telescopes to
`F (m + k) ≥ (r - 1) (F m + ⋯ + F (m + k - 1))`, and by induction `F m ≥ xᵐ` whenever
`1 < x ≤ r` and `r - 1 ≤ xᵏ (r - x)`. Hence `zeroRunCode z k m` has at least
`(r - 1)² xᵐ` words (`pow_le_ncard_zeroRunCode`).

## Asymptotics

With `u = (r - 1) / rᵏ⁺¹` the choice `x = (1 - δ) r`, `δ = u (1 + 2 k u)`, is admissible once
`k u ≤ 1/5`. For word length `n` choose `k` minimal with `rᵏ ≥ c₀ n`, where
`c₀ = (r - 1)² / (r² ln r)`, and put `s = c₀ n / rᵏ ∈ (1/r, 1]`. Then the code has at least
`ln r · s (1 - δ)ⁿ rⁿ / n` words. Concavity of `log` gives `s ≥ exp (-B (1 - s))` with
`B = r ln r / (r - 1)`, so `rᵏ ≥ c₀ n` makes `s (1 - δ)ⁿ ≥ exp (-B) · (1 - o(1))` as `n → ∞`, and
`exp B = r^(r/(r-1))`.

## Main results

* `zeroRunCode`: the code `{zᵏ c v c' | c, c' ≠ z, |v| = m, zᵏ not an infix of v}`.
* `isSolid_zeroRunCode`: it is a solid code.
* `pow_le_ncard_zeroRunCode`: it has at least `(r - 1)² xᵐ` words when `1 < x` and
  `r - 1 ≤ xᵏ (r - x)`.
* `eventually_exists_isSolid_ncard_ge`: the lower bound of Theorem 11.4,
  `μ_solid(n) ≳ rⁿ ln r / (n r^(r/(r-1)))`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open Filter

variable {α : Type*}

/-- The words `zᵏ c v c'` with letters `c, c' ≠ z` and a word `v` of length `m` that has no
infix `zᵏ`. It is a solid code of words of length `m + k + 2` (`isSolid_zeroRunCode`), empty
for `k = 0`. -/
@[expose] def zeroRunCode (z : α) (k m : ℕ) : Set (List α) :=
  {w | ∃ c v c', c ≠ z ∧ c' ≠ z ∧ v.length = m ∧ ¬List.replicate k z <:+: v ∧
    w = List.replicate k z ++ c :: (v ++ [c'])}

/-- Every word of `zeroRunCode z k m` has length `m + k + 2`. -/
theorem length_of_mem_zeroRunCode {z : α} {k m : ℕ} {w : List α} (hw : w ∈ zeroRunCode z k m) :
    w.length = m + k + 2 := by
  obtain ⟨c, v, c', -, -, hv, -, rfl⟩ := hw
  simp [hv]
  omega

/-- `zᵏ` occurs in `zᵏ c y` only as a prefix when `c ≠ z` and `zᵏ` is not an infix of `c y`. -/
private theorem replicate_append_ne {z c : α} {k : ℕ} (hc : c ≠ z) {y p q : List α}
    (hy : ¬List.replicate k z <:+: c :: y) (hp : p ≠ []) :
    List.replicate k z ++ c :: y ≠ p ++ (List.replicate k z ++ q) := by
  intro h
  rcases List.append_eq_append_iff.1 h with ⟨a, rfl, h'⟩ | ⟨a, ha, h'⟩
  · exact hy ⟨a, q, by rw [h', List.append_assoc]⟩
  have hlen := congrArg List.length ha
  simp only [List.length_append, List.length_replicate] at hlen
  have hp' := List.length_pos_of_ne_nil hp
  rcases List.append_eq_append_iff.1 h' with ⟨b, hb, -⟩ | ⟨b, hb, h''⟩
  · have := congrArg List.length hb
    simp only [List.length_append, List.length_replicate] at this
    omega
  rcases b with _ | ⟨d, b⟩
  · have := congrArg List.length hb
    simp only [List.append_nil, List.length_replicate] at this
    omega
  have hd : d ∈ List.replicate k z := by
    rw [hb]
    simp
  rw [List.mem_replicate] at hd
  simp only [List.cons_append, List.cons.injEq] at h''
  exact hc (h''.1 ▸ hd.2)

theorem isSolid_zeroRunCode (z : α) (k m : ℕ) :
    IsSolid (zeroRunCode z k m) := by
  refine ⟨fun h => ?_, fun x hx y hy hxy => hxy.eq_of_length (by
    rw [length_of_mem_zeroRunCode hx, length_of_mem_zeroRunCode hy]), ?_⟩
  · obtain ⟨c, v, c', -, -, -, -, h⟩ := h
    simp at h
  rintro u₁ u₂ u₃ h₁ h₂ h₃ ⟨c₁, v₁, c₁', hc₁, hc₁', -, hv₁, he₁⟩
    ⟨c₂, v₂, c₂', hc₂, hc₂', -, hv₂, he₂⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at hv₁
  have hy : ¬List.replicate k z <:+: c₁ :: (v₁ ++ [c₁']) := by
    intro hi
    rcases List.infix_cons_iff.1 hi with hpre | hi
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [List.replicate_succ, List.cons_prefix_cons] at hpre
      exact hc₁ hpre.1.symm
    rcases List.infix_concat_iff.1 hi with hsuf | hi
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [List.replicate_succ'] at hsuf
      obtain ⟨t, ht, -⟩ := List.suffix_concat_iff.1 hsuf |>.resolve_left (by simp)
      have := (List.append_inj' ht rfl).2
      simp only [List.cons.injEq, and_true] at this
      exact hc₁' this.symm
    exact hv₁ hi
  rcases le_or_gt u₂.length k with hle | hlt
  · -- `u₂` is a prefix of `zᵏ`, so it ends with `z`; but code words end with `c' ≠ z`.
    have hpre : u₂ <+: List.replicate k z := by
      have h1 : u₂ <+: List.replicate k z ++ c₂ :: (v₂ ++ [c₂']) := he₂ ▸ List.prefix_append _ _
      exact List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) (by simpa using hle)
    obtain ⟨u₂', b, rfl⟩ := List.eq_nil_or_concat u₂ |>.resolve_left h₂
    have hb : b = z := List.eq_of_mem_replicate (hpre.subset (by simp))
    have : u₁ ++ u₂' ++ [b] = List.replicate k z ++ c₁ :: v₁ ++ [c₁'] := by simpa using he₁
    have h' := (List.append_inj' this rfl).2
    simp only [List.cons.injEq, and_true] at h'
    exact hc₁' (h' ▸ hb)
  · -- `zᵏ` is a prefix of `u₂`, hence a non-prefix infix of the first code word.
    have hpre : List.replicate k z <+: u₂ := by
      have h1 : List.replicate k z <+: u₂ ++ u₃ := he₂ ▸ List.prefix_append _ _
      exact List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) (by simpa using hlt.le)
    obtain ⟨q, rfl⟩ := hpre
    exact replicate_append_ne hc₁ hy h₁ he₁.symm

section Counting

variable [Fintype α]

private theorem ncard_setOf_ne (z : α) : {c : α | c ≠ z}.ncard = Fintype.card α - 1 := by
  change ({z}ᶜ : Set α).ncard = _
  rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]

/-- The words of length `m` with no infix `zᵏ`. -/
private def avoidSet (z : α) (k m : ℕ) : Set (List α) :=
  {w | w.length = m ∧ ¬List.replicate k z <:+: w}

omit [Fintype α] in
private theorem finite_avoidSet [Finite α] (z : α) (k m : ℕ) : (avoidSet z k m).Finite :=
  (List.finite_length_eq α m).subset fun _ h => h.1

private theorem ncard_avoidSet_of_lt (z : α) {k m : ℕ} (h : m < k) :
    (avoidSet z k m).ncard = Fintype.card α ^ m := by
  rw [← Cslib.ForMathlib.List.ncard_setOf_length_eq α m]
  congr 1
  ext w
  refine ⟨fun hw => hw.1, fun hw => ⟨hw, fun hi => ?_⟩⟩
  have := hi.length_le
  simp only [List.length_replicate, Set.mem_ofPred_eq] at this hw
  omega

private theorem pow_le_ncard_avoidSet_add_one (z : α) (k : ℕ) :
    Fintype.card α ^ k ≤ (avoidSet z k k).ncard + 1 := by
  rw [← Cslib.ForMathlib.List.ncard_setOf_length_eq α k, ← Set.ncard_singleton (List.replicate k z)]
  refine (Set.ncard_le_ncard (t := avoidSet z k k ∪ {List.replicate k z}) (fun w hw => ?_)
    ((finite_avoidSet z k k).union (Set.finite_singleton _))).trans (Set.ncard_union_le _ _)
  by_cases hi : List.replicate k z <:+: w
  · exact Or.inr (hi.eq_of_length (by simpa using hw.symm)).symm
  · exact Or.inl ⟨hw, hi⟩

/-- Appending a letter: `r F (m + k) ≤ F (m + k + 1) + (r - 1) F m`. -/
private theorem card_mul_ncard_avoidSet_le (z : α) {k : ℕ} (hk : 0 < k) (m : ℕ) :
    (avoidSet z k (m + k)).ncard * Fintype.card α ≤
      (avoidSet z k (m + k + 1)).ncard + (avoidSet z k m).ncard * (Fintype.card α - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hsub : (fun p : List α × α => p.1 ++ [p.2]) '' (avoidSet z (k + 1) (m + (k + 1)) ×ˢ
      Set.univ) ⊆ avoidSet z (k + 1) (m + (k + 1) + 1) ∪
      (fun q : List α × α => q.1 ++ q.2 :: List.replicate (k + 1) z) ''
        (avoidSet z (k + 1) m ×ˢ {c | c ≠ z}) := by
    rintro _ ⟨⟨w, a⟩, ⟨⟨hw, hav⟩, -⟩, rfl⟩
    by_cases h : List.replicate (k + 1) z <:+: w ++ [a]
    · right
      rcases List.infix_concat_iff.1 h with hs | hi
      · rw [List.replicate_succ'] at hs
        obtain ⟨t, ht, ⟨u', rfl⟩⟩ := List.suffix_concat_iff.1 hs |>.resolve_left (by simp)
        obtain ⟨rfl, ha⟩ := List.append_inj' ht rfl
        simp only [List.cons.injEq, and_true] at ha
        subst ha
        simp only [List.length_append, List.length_replicate] at hw
        obtain ⟨u, c, rfl⟩ := List.eq_nil_or_concat u' |>.resolve_left (by
          rintro rfl
          simp at hw
          omega)
        simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hw hav
        refine ⟨(u, c), ⟨⟨show u.length = m by omega, fun hi => hav ?_⟩, fun hc => hav ?_⟩, ?_⟩
        · exact hi.trans ⟨[], [c] ++ List.replicate k z, by simp⟩
        · simp only at hc
          subst hc
          exact ⟨u, [], by simp [List.replicate_succ]⟩
        · simp [List.replicate_succ']
      · exact absurd hi hav
    · exact Or.inl ⟨by simp [hw], h⟩
  have hinj₁ : Function.Injective (fun p : List α × α => p.1 ++ [p.2]) := by
    rintro ⟨w, a⟩ ⟨w', a'⟩ h
    obtain ⟨rfl, h'⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at h'
    rw [h']
  have hle := Set.ncard_le_ncard hsub ((finite_avoidSet _ _ _).union
    (((finite_avoidSet _ _ _).prod (Set.toFinite _)).image _))
  rw [Set.ncard_image_of_injective _ hinj₁, Set.ncard_prod, Set.ncard_univ,
    Nat.card_eq_fintype_card] at hle
  refine hle.trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (Set.ncard_image_le ((finite_avoidSet _ _ _).prod (Set.toFinite _))).trans ?_
  rw [Set.ncard_prod, ncard_setOf_ne]

/-- The telescoped recurrence `(r - 1) (F m + ⋯ + F (m + k - 1)) ≤ F (m + k)`. -/
private theorem sum_le_ncard_avoidSet (z : α) {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ((Fintype.card α : ℝ) - 1) * ∑ j ∈ Finset.range k, ((avoidSet z k (m + j)).ncard : ℝ) ≤
      (avoidSet z k (m + k)).ncard := by
  have hR : (1 : ℝ) ≤ Fintype.card α := by
    have : Nonempty α := ⟨z⟩
    exact_mod_cast Fintype.card_pos
  have h2 : ((Fintype.card α : ℝ) ^ k : ℝ) ≤ (avoidSet z k k).ncard + 1 := by
    exact_mod_cast pow_le_ncard_avoidSet_add_one z k
  set R : ℝ := (Fintype.card α : ℝ)
  induction m with
  | zero =>
    have h1 : ∑ j ∈ Finset.range k, ((avoidSet z k (0 + j)).ncard : ℝ) =
        ∑ j ∈ Finset.range k, R ^ j :=
      Finset.sum_congr rfl fun j hj => by
        rw [zero_add, ncard_avoidSet_of_lt z (Finset.mem_range.1 hj)]
        push_cast
        rfl
    rw [h1, mul_comm, geom_sum_mul, zero_add]
    linarith
  | succ m ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h3 : (avoidSet z (k + 1) (m + (k + 1))).ncard * R ≤
        (avoidSet z (k + 1) (m + (k + 1) + 1)).ncard +
          (avoidSet z (k + 1) m).ncard * (R - 1) := by
      have := card_mul_ncard_avoidSet_le z hk m
      rw [← Nat.cast_le (α := ℝ)] at this
      push_cast [Nat.cast_sub (Nat.one_le_cast.1 hR)] at this
      exact this
    rw [Finset.sum_range_succ'] at ih
    rw [Finset.sum_range_succ]
    have e : ∀ j, m + 1 + j = m + (j + 1) := fun j => by omega
    simp only [e, add_zero] at ih ⊢
    rw [show m + (k + 1) + 1 = m + (k + 1 + 1) by omega] at h3
    nlinarith

/-- `xᵐ ≤ F m` when `1 < x ≤ r` and `r - 1 ≤ xᵏ (r - x)`. -/
private theorem pow_le_ncard_avoidSet (z : α) {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 1 < x)
    (hxr : x ≤ Fintype.card α) (hchar : (Fintype.card α : ℝ) - 1 ≤ x ^ k * (Fintype.card α - x))
    (m : ℕ) : x ^ m ≤ (avoidSet z k m).ncard := by
  set R : ℝ := (Fintype.card α : ℝ)
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases lt_or_ge m k with h | h
    · rw [ncard_avoidSet_of_lt z h]
      push_cast
      exact pow_le_pow_left₀ (by linarith) hxr m
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + k := ⟨m - k, by omega⟩
    have hgeom : x ^ k ≤ (R - 1) * ∑ j ∈ Finset.range k, x ^ j := by
      have := geom_sum_mul x k
      refine le_of_mul_le_mul_right ?_ (sub_pos.2 hx)
      nlinarith
    have hsum : x ^ m * ((R - 1) * ∑ j ∈ Finset.range k, x ^ j) ≤
        (R - 1) * ∑ j ∈ Finset.range k, ((avoidSet z k (m + j)).ncard : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have := ih (m + j) (by simp at hj; omega)
      rw [pow_add] at this
      have hR : 0 ≤ R - 1 := by linarith
      nlinarith
    calc x ^ (m + k) = x ^ m * x ^ k := pow_add _ _ _
      _ ≤ x ^ m * ((R - 1) * ∑ j ∈ Finset.range k, x ^ j) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ _ := hsum.trans (sum_le_ncard_avoidSet z hk m)

/-- `zeroRunCode z k m` has at least `(r - 1)² xᵐ` words when `1 < x` and
`r - 1 ≤ xᵏ (r - x)`, where `r` is the size of the alphabet (these force `x < r` and `k ≥ 1`). -/
theorem pow_le_ncard_zeroRunCode (z : α) {k : ℕ} (m : ℕ) {x : ℝ} (hx : 1 < x)
    (hchar : (Fintype.card α : ℝ) - 1 ≤ x ^ k * (Fintype.card α - x)) :
    ((Fintype.card α : ℝ) - 1) ^ 2 * x ^ m ≤ (zeroRunCode z k m).ncard := by
  have hR1 : (1 : ℝ) ≤ Fintype.card α := by
    have : Nonempty α := ⟨z⟩
    exact_mod_cast Fintype.card_pos
  have hxr : x ≤ Fintype.card α := by
    by_contra! h
    have : 0 < x ^ k := by positivity
    nlinarith
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by
    subst h
    simp only [pow_zero, one_mul] at hchar
    linarith
  set φ : α × List α × α → List α := fun p => List.replicate k z ++ p.1 :: (p.2.1 ++ [p.2.2])
  have hinj : Function.Injective φ := by
    rintro ⟨c, v, c'⟩ ⟨d, v', d'⟩ h
    have h' : c :: (v ++ [c']) = d :: (v' ++ [d']) := List.append_cancel_left h
    simp only [List.cons.injEq] at h'
    obtain ⟨rfl, h₂⟩ := h'
    obtain ⟨rfl, h₃⟩ := List.append_inj' h₂ rfl
    rw [List.singleton_inj.1 h₃]
  have hsub : φ '' ({c | c ≠ z} ×ˢ (avoidSet z k m ×ˢ {c | c ≠ z})) ⊆ zeroRunCode z k m := by
    rintro _ ⟨⟨c, v, c'⟩, ⟨hc, ⟨hv, hav⟩, hc'⟩, rfl⟩
    exact ⟨c, v, c', hc, hc', hv, hav, rfl⟩
  have hfin : (zeroRunCode z k m).Finite :=
    (List.finite_length_eq α (m + k + 2)).subset fun _ hw => length_of_mem_zeroRunCode hw
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_image_of_injective _ hinj, Set.ncard_prod, Set.ncard_prod, ncard_setOf_ne] at hle
  have hR := hR1
  have hF := pow_le_ncard_avoidSet z hk hx hxr hchar m
  have hle' : (((Fintype.card α - 1) * ((avoidSet z k m).ncard * (Fintype.card α - 1)) : ℕ) : ℝ)
      ≤ (zeroRunCode z k m).ncard := by exact_mod_cast hle
  push_cast [Nat.cast_sub (Nat.one_le_cast.1 hR)] at hle'
  have h0 : (0 : ℝ) ≤ (Fintype.card α - 1) ^ 2 := sq_nonneg _
  nlinarith

end Counting

section Asymptotics

/-- `u = (r - 1) / rᵏ⁺¹`, the rate at which a run `zᵏ` starts at a given position. -/
private noncomputable def runU (R : ℝ) (k : ℕ) : ℝ := (R - 1) / R ^ (k + 1)

/-- `δ = u (1 + 2 k u)`; the admissible base is `x = (1 - δ) r`. -/
private noncomputable def runDelta (R : ℝ) (k : ℕ) : ℝ :=
  runU R k * (1 + 2 * (k * runU R k))

/-- The loss factor `X = (1 + 2 k u) / (1 - δ)`, which tends to `1`. -/
private noncomputable def runLoss (R : ℝ) (k : ℕ) : ℝ :=
  (1 + 2 * (k * runU R k)) / (1 - runDelta R k)

private theorem runDelta_bounds {R : ℝ} (hR : 2 ≤ R) {k : ℕ} (hk : 0 < k)
    (hku : k * runU R k ≤ 1 / 5) :
    0 ≤ runDelta R k ∧ runDelta R k ≤ 7 / 25 ∧ k * runDelta R k ≤ 7 / 25 := by
  have hu0 : 0 ≤ runU R k := div_nonneg (by linarith) (by positivity)
  have hu : runU R k ≤ k * runU R k :=
    le_mul_of_one_le_left hu0 (by exact_mod_cast hk)
  have ht0 : 0 ≤ k * runU R k := by positivity
  unfold runDelta
  refine ⟨by positivity, by nlinarith, ?_⟩
  rw [← mul_assoc]
  nlinarith

/-- `x = (1 - δ) r` satisfies `1 < x` and `r - 1 ≤ xᵏ (r - x)` once `k u ≤ 1/5`. -/
private theorem runDelta_admissible {R : ℝ} (hR : 2 ≤ R) {k : ℕ} (hk : 0 < k)
    (hku : k * runU R k ≤ 1 / 5) :
    1 < (1 - runDelta R k) * R ∧
      R - 1 ≤ ((1 - runDelta R k) * R) ^ k * (R - (1 - runDelta R k) * R) := by
  obtain ⟨hδ0, hδ1, hkδ⟩ := runDelta_bounds hR hk hku
  refine ⟨by nlinarith, ?_⟩
  set u := runU R k with hu_def
  set t := (k : ℝ) * u
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by positivity)
  have hRu : R ^ (k + 1) * u = R - 1 := by
    rw [hu_def, runU, mul_div_cancel₀ _ (by positivity)]
  have hδ : runDelta R k = u * (1 + 2 * t) := rfl
  have ht0 : 0 ≤ t := by positivity
  have hkδ' : (k : ℝ) * runDelta R k = t * (1 + 2 * t) := by rw [hδ]; ring
  have hbern := one_add_mul_le_pow (a := -runDelta R k) (by linarith) k
  have hkey : u ≤ (1 - k * runDelta R k) * runDelta R k := by
    rw [hkδ', hδ]
    nlinarith [mul_nonneg hu0 ht0, mul_nonneg (mul_nonneg hu0 ht0) ht0]
  have hRk : 0 < R ^ k := by positivity
  calc R - 1 = R ^ k * R * u := by rw [← hRu, pow_succ]
    _ ≤ R ^ k * R * ((1 - k * runDelta R k) * runDelta R k) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ ≤ R ^ k * R * ((1 - runDelta R k) ^ k * runDelta R k) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hδ0) (by positivity)
        simpa [sub_eq_add_neg, mul_neg] using hbern
    _ = ((1 - runDelta R k) * R) ^ k * (R - (1 - runDelta R k) * R) := by rw [mul_pow]; ring

/-- Concavity of `log`: `exp (-B (1 - s)) ≤ s` for `1/r ≤ s ≤ 1`, where `B = r ln r / (r - 1)`. -/
private theorem exp_neg_mul_one_sub_le {R s : ℝ} (hR : 1 < R) (hs₁ : 1 / R ≤ s) (hs₂ : s ≤ 1) :
    Real.exp (-(R * Real.log R / (R - 1)) * (1 - s)) ≤ s := by
  have hR0 : 0 < R := by linarith
  have h := Cslib.ForMathlib.Real.div_mul_log_le_log (one_div_pos.2 hR0)
    ((div_lt_one hR0).2 hR) hs₁ hs₂
  have e : (1 - s) / (1 - 1 / R) * Real.log (1 / R) = -(R * Real.log R / (R - 1)) * (1 - s) := by
    have : R - 1 ≠ 0 := by linarith
    rw [one_div, Real.log_inv]
    field_simp
  rw [e] at h
  exact (Real.exp_le_exp.2 h).trans_eq (Real.exp_log (lt_of_lt_of_le (by positivity) hs₁))

/-- The estimate for one word length `n`: if `c₀ n ≤ rᵏ ≤ r c₀ n` and `k u ≤ 1/5`, then
`(r - 1)² ((1 - δ) r)^(n-k-2) ≥ exp (-B (X - 1)) · rⁿ ln r / (n exp B)`. -/
private theorem le_pow_runDelta {R : ℝ} (hR : 2 ≤ R) {k n : ℕ} (hk : 0 < k) (hn : k + 2 ≤ n)
    (hku : k * runU R k ≤ 1 / 5)
    (h₁ : (R - 1) ^ 2 / (R ^ 2 * Real.log R) * n ≤ R ^ k)
    (h₂ : R ^ k ≤ R * ((R - 1) ^ 2 / (R ^ 2 * Real.log R) * n)) :
    Real.exp (-(R * Real.log R / (R - 1) * (runLoss R k - 1))) *
        (R ^ n * Real.log R / (n * Real.exp (R * Real.log R / (R - 1)))) ≤
      (R - 1) ^ 2 * ((1 - runDelta R k) * R) ^ (n - k - 2) := by
  obtain ⟨hδ0, hδ1, -⟩ := runDelta_bounds hR hk hku
  have hR0 : 0 < R := by linarith
  have hL : 0 < Real.log R := Real.log_pos (by linarith)
  have hRk : 0 < R ^ k := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set L := Real.log R
  set B := R * L / (R - 1)
  set δ := runDelta R k
  set s := (R - 1) ^ 2 / (R ^ 2 * L) * n / R ^ k
  have hs₁ : 1 / R ≤ s := by
    rw [le_div_iff₀ hRk, div_mul_eq_mul_div, div_le_iff₀ hR0]
    linarith
  have hs₂ : s ≤ 1 := div_le_one_of_le₀ h₁ hRk.le
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs₁
  have hchord : Real.exp (-B * (1 - s)) ≤ s := exp_neg_mul_one_sub_le (by linarith) hs₁ hs₂
  have h1δ : 0 < 1 - δ := by linarith
  have hnδ : n * δ / (1 - δ) = B * s * runLoss R k := by
    have : (n : ℝ) * runU R k = B * s := by
      simp only [runU, B, s]
      field_simp
      ring
    simp only [runLoss, δ, runDelta]
    rw [← mul_assoc, this]
    ring
  have hku0 : 0 ≤ (k : ℝ) * runU R k :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (by positivity))
  have hX : 1 ≤ runLoss R k := (one_le_div h1δ).2 (by linarith)
  have hpow : Real.exp (-(B * s * runLoss R k)) ≤ (1 - δ) ^ n :=
    hnδ ▸ Cslib.ForMathlib.Real.exp_neg_mul_div_le_one_sub_pow (by linarith) n
  have hA : (R - 1) ^ 2 * R ^ (n - k - 2) = L * s * R ^ n / n := by
    have : R ^ n = R ^ (n - k - 2) * R ^ k * R ^ 2 := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [this]
    simp only [s]
    field_simp
  have hC : 0 ≤ L * R ^ n / n := by positivity
  calc Real.exp (-(B * (runLoss R k - 1))) * (R ^ n * L / (n * Real.exp B))
      = L * R ^ n / n * Real.exp (-(B * (runLoss R k - 1)) - B) := by
        rw [Real.exp_sub]
        field_simp
    _ ≤ L * R ^ n / n * (Real.exp (-B * (1 - s)) * Real.exp (-(B * s * runLoss R k))) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hB : 0 < B := div_pos (by positivity) (by linarith)
        nlinarith [mul_nonneg (mul_nonneg hB.le (sub_nonneg.2 hX)) (sub_nonneg.2 hs₂)]
    _ ≤ L * R ^ n / n * (s * (1 - δ) ^ n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hchord hpow (by positivity) hs0.le) hC
    _ = (R - 1) ^ 2 * R ^ (n - k - 2) * (1 - δ) ^ n := by rw [hA]; ring
    _ ≤ (R - 1) ^ 2 * R ^ (n - k - 2) * (1 - δ) ^ (n - k - 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h1δ.le (by linarith) (by omega))
          (by positivity)
    _ = (R - 1) ^ 2 * ((1 - δ) * R) ^ (n - k - 2) := by rw [mul_pow]; ring

/-- As `k → ∞`, `k u → 0` and `exp (-B (X - 1)) → 1`. -/
private theorem tendsto_runU_runLoss {R : ℝ} (hR : 2 ≤ R) :
    Tendsto (fun k : ℕ => (k : ℝ) * runU R k) atTop (nhds 0) ∧
      Tendsto (fun k : ℕ => Real.exp (-(R * Real.log R / (R - 1) * (runLoss R k - 1)))) atTop
        (nhds 1) := by
  have hR0 : 0 < R := by linarith
  have hr0 : 0 ≤ 1 / R := by positivity
  have hr1 : 1 / R < 1 := by rw [div_lt_one hR0]; linarith
  have e : ∀ k : ℕ, runU R k = (R - 1) / R * (1 / R) ^ k := fun k => by
    rw [runU, one_div_pow, pow_succ]
    field_simp
  have hu : Tendsto (runU R) atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul ((R - 1) / R)
    rw [mul_zero] at this
    exact this.congr fun k => (e k).symm
  have hku : Tendsto (fun k : ℕ => (k : ℝ) * runU R k) atTop (nhds 0) := by
    have := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).const_mul ((R - 1) / R)
    rw [mul_zero] at this
    refine this.congr fun k => ?_
    rw [e]
    ring
  refine ⟨hku, ?_⟩
  have hδ : Tendsto (runDelta R) atTop (nhds 0) := by
    have h := hu.mul ((tendsto_const_nhds (x := (1 : ℝ))).add (hku.const_mul 2))
    rw [zero_mul] at h
    exact h
  have hX : Tendsto (runLoss R) atTop (nhds 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add (hku.const_mul 2)).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ) (by norm_num)
    rw [mul_zero, add_zero, sub_zero, div_one] at h
    exact h
  have h := (Real.continuous_exp.tendsto _).comp (((hX.sub_const 1).const_mul
    (R * Real.log R / (R - 1))).neg)
  rw [sub_self, mul_zero, neg_zero, Real.exp_zero] at h
  exact h

/-- [JurgensenKonstantinidis1997, Theorem 11.4, p. 590], lower bound:
`μ_solid(n) ≳ rⁿ ln r / (n r^(r/(r-1)))`. For every `ε > 0` and all sufficiently large `n`, there
is a solid code of words of length `n` over an alphabet of size `r > 1` with at least
`(1 - ε) rⁿ ln r / (n r^(r/(r-1)))` words; that is, `liminf_{n → ∞}` of the ratio of `μ_solid(n)`
to `rⁿ ln r / (n r^(r/(r-1)))` is at least `1`. The chapter gives no proof (it cites [77], [84],
which were not consulted); the code `zeroRunCode` and the estimates were written for this
formalization. -/
theorem eventually_exists_isSolid_ncard_ge [Fintype α] (hα : 1 < Fintype.card α) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ C : Set (List α), IsSolid C ∧ (∀ w ∈ C, w.length = n) ∧
      (1 - ε) * ((Fintype.card α : ℝ) ^ n * Real.log (Fintype.card α) /
        (n * (Fintype.card α : ℝ) ^ ((Fintype.card α : ℝ) / (Fintype.card α - 1)))) ≤
        C.ncard := by
  obtain ⟨z⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  have hR : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hα
  set R : ℝ := (Fintype.card α : ℝ)
  have hR0 : 0 < R := by linarith
  have hL : 0 < Real.log R := Real.log_pos (by linarith)
  set c₀ := (R - 1) ^ 2 / (R ^ 2 * Real.log R)
  have hc₀ : 0 < c₀ := div_pos (by nlinarith) (by positivity)
  have hq : c₀ / Real.log R < 1 := by
    have h := Real.log_lt_sub_one_of_pos (one_div_pos.2 hR0) (by
      rw [ne_eq, div_eq_one_iff_eq hR0.ne']; linarith)
    rw [one_div, Real.log_inv] at h
    have h' : (R - 1) / (R * Real.log R) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [mul_inv_cancel₀ hR0.ne']
    have : c₀ / Real.log R = ((R - 1) / (R * Real.log R)) ^ 2 := by
      simp only [c₀]
      field_simp
    rw [this]
    exact pow_lt_one₀ (div_nonneg (by linarith) (by positivity)) h' two_ne_zero
  obtain ⟨hku, hloss⟩ := tendsto_runU_runLoss hR
  have hK := (eventually_gt_atTop 0).and ((hku.eventually (Iic_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 5))).and (hloss.eventually (Ici_mem_nhds
    (by linarith : 1 - ε < 1))))
  have hkn : Tendsto (fun n : ℕ => ⌈Real.logb R (c₀ * n)⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((Real.tendsto_logb_atTop (by linarith)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc₀))
  filter_upwards [hkn.eventually hK, eventually_ge_atTop ⌈1 / c₀⌉₊,
    eventually_ge_atTop ⌈3 / (1 - c₀ / Real.log R)⌉₊] with n ⟨hk, hku', hloss'⟩ hn₁ hn₂
  set k := ⌈Real.logb R (c₀ * n)⌉₊
  have hx : 1 ≤ c₀ * n := by
    have := (Nat.ceil_le.1 hn₁)
    rwa [div_le_iff₀ hc₀, mul_comm] at this
  have h₁ := Cslib.ForMathlib.Real.le_pow_ceil_logb (by linarith : 1 < R) (by linarith : 0 < c₀ * n)
  have h₂ := Cslib.ForMathlib.Real.pow_ceil_logb_le_mul (by linarith : 1 < R) hx
  have h₃ := Cslib.ForMathlib.Real.ceil_logb_lt (by linarith : 1 < R) hx
  have hkn' : k + 2 ≤ n := by
    have h4 := Nat.ceil_le.1 hn₂
    rw [div_le_iff₀ (by linarith)] at h4
    have : (c₀ * n - 1) / Real.log R ≤ c₀ / Real.log R * n := by
      rw [show c₀ / Real.log R * n = c₀ * n / Real.log R by ring]
      exact div_le_div_of_nonneg_right (by linarith) hL.le
    have : (k : ℝ) + 2 < n := by nlinarith
    exact_mod_cast this.le
  obtain ⟨hx₁, hchar⟩ := runDelta_admissible hR hk hku'
  refine ⟨zeroRunCode z k (n - k - 2), isSolid_zeroRunCode z k _, fun w hw => by
    rw [length_of_mem_zeroRunCode hw]; omega, ?_⟩
  have hT : 0 ≤ R ^ n * Real.log R / (n * Real.exp (R * Real.log R / (R - 1))) := by positivity
  have hrpow : R ^ (R / (R - 1)) = Real.exp (R * Real.log R / (R - 1)) := by
    rw [Real.rpow_def_of_pos hR0]
    ring_nf
  rw [hrpow]
  calc (1 - ε) * (R ^ n * Real.log R / (n * Real.exp (R * Real.log R / (R - 1))))
      ≤ Real.exp (-(R * Real.log R / (R - 1) * (runLoss R k - 1))) *
          (R ^ n * Real.log R / (n * Real.exp (R * Real.log R / (R - 1)))) :=
        mul_le_mul_of_nonneg_right hloss' hT
    _ ≤ (R - 1) ^ 2 * ((1 - runDelta R k) * R) ^ (n - k - 2) :=
        le_pow_runDelta hR hk hkn' hku' h₁ h₂
    _ ≤ _ := pow_le_ncard_zeroRunCode z _ hx₁ hchar

end Asymptotics

/-- Non-vacuity of `pow_le_ncard_zeroRunCode`: over `Bool` with `k = 2`, the base `x = 3/2` is
admissible, so `zeroRunCode false 2 m` has at least `(3/2)ᵐ` words. -/
private example (m : ℕ) : ((3 : ℝ) / 2) ^ m ≤ (zeroRunCode false 2 m : Set (List Bool)).ncard := by
  have := pow_le_ncard_zeroRunCode false (k := 2) m (x := 3 / 2) (by norm_num)
    (by simp; norm_num)
  norm_num at this
  exact this

end Cslib.Language
