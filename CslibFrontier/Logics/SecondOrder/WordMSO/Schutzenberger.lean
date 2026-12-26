/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Languages.SyntacticMonoid
public import CslibFrontier.Foundations.Algebra.AperiodicMonoid
public import CslibFrontier.Logics.SecondOrder.WordMSO.McNaughtonPapert
import Cslib.Computability.Languages.Language
import CslibFrontier.Computability.Languages.SyntacticMonoid
import CslibFrontier.Foundations.Data.List.Append
import CslibFrontier.Foundations.Combinatorics.Words.Power
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Schützenberger's theorem: star-free languages are exactly the aperiodic ones

Over a finite alphabet, a language is star-free if and only if it is recognized by a finite
aperiodic monoid, if and only if it is regular and its syntactic monoid is aperiodic
[Schützenberger 1965][Schutzenberger1965]. With the McNaughton–Papert theorem
(`Cslib.Logic.WordMSO.foDefinable_iff_isStarFree`) this gives the classical trinity
`FO[<] = star-free = aperiodic` [Diekert–Gastin][DiekertGastin2008].

Aperiodicity is the shared predicate `Cslib.IsAperiodicMonoid` from
`CslibFrontier.Foundations.Algebra.AperiodicMonoid` (every element satisfies `m ^ (t + 1) = m ^ t`
for some `t`), and the syntactic monoid is `Language.SyntacticMonoid` from cslib.

## Proof

* **Star-free ⇒ aperiodic.** A language is `n`-aperiodic (`IsAperiodicOfIndex n L`) when
  `u xⁿ v ∈ L ↔ u xⁿ⁺¹ v ∈ L` for all words `u, x, v`. By induction on star-free expressions,
  every star-free language is `n`-aperiodic for some `n`: letters are `2`-aperiodic, Boolean
  operations preserve the index, and if `K` and `L` are `n`-aperiodic then `K · L` is
  `(2n + 1)`-aperiodic, because a factorization of `u x^k v` with `k ≥ 2n + 1` leaves at least `n`
  copies of `x` entirely on one side of the cut. An `n`-aperiodic language has an aperiodic
  syntactic monoid.
* **Aperiodic ⇒ star-free.** Following Kufleitner's local-divisor proof [Kufleitner2014]
  (with local divisors as in [DiekertGastin2008]), for a finite aperiodic monoid `M` and a letter
  map `f : A → M`, every language `{w | (w.map f).prod = m}` is star-free, by induction on
  `(|M|, |A|)` lexicographically. If every letter maps to `1` the language is empty or everything.
  Otherwise pick a letter `c` with `f c ≠ 1`; aperiodicity makes `f c` a non-unit, so the local
  divisor `f c · M ∩ M · f c` (with product `(x · f c) ∘ (f c · y) = x · f c · y`) is a smaller
  aperiodic monoid. Every word factors uniquely as `w₀ c (u₁ c ⋯ uₖ c) wₖ₊₁` with `c`-free blocks.
  The `c`-free parts are handled by induction on the alphabet, the middle part by induction on the
  monoid applied to the local divisor over the alphabet `M` of block values, and a substitution
  lemma (`c`-free blocks followed by `c` form a code) transports star-freeness back.
* **Decision procedure.** For a DFA with state set `Q`, every transition map of a word is the
  transition map of a word of length at most `N = |Q → Q|` (pigeonhole), and the syntactic monoid
  of its language has at most `N` elements, so the language is star-free if and only if it is
  `N`-aperiodic. `starFreeTest` checks `N`-aperiodicity on the finitely many transition maps.

## Main definitions

* `Cslib.Language.IsAperiodicOfIndex`: `u xⁿ v ∈ L ↔ u xⁿ⁺¹ v ∈ L` for all words `u, x, v`.
* `Cslib.Language.transitionMaps`: the transition maps of the words of length at most `k` of a DFA.
* `Cslib.Language.starFreeTest`: a computable star-freeness test for DFA languages.

## Main results

* `Cslib.Language.IsStarFree.exists_isAperiodicOfIndex`: star-free languages are `n`-aperiodic
  for some `n`.
* `Cslib.Language.IsAperiodicOfIndex.isAperiodicMonoid_syntacticMonoid`: an `n`-aperiodic language
  has an aperiodic syntactic monoid.
* `Cslib.Language.isStarFree_preimage_of_isAperiodicMonoid`: every language recognized by a finite
  aperiodic monoid is star-free.
* `Cslib.Language.isStarFree_iff_exists_isAperiodicMonoid`,
  `Cslib.Language.isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid`,
  `Cslib.Language.isStarFree_iff_isRegular_and_exists_isAperiodicOfIndex`: **Schützenberger's
  theorem**.
* `Cslib.Logic.WordMSO.foDefinable_iff_exists_isAperiodicMonoid`,
  `Cslib.Logic.WordMSO.foDefinable_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid`: the trinity
  `FO[<] = star-free = aperiodic`.
* `Cslib.Language.starFreeTest_eq_true_iff`: `starFreeTest` is sound and complete, and
  `Cslib.Language.decidableIsStarFreeLanguage` makes star-freeness of DFA languages decidable.

## References

* [M. P. Schützenberger, *On finite monoids having only trivial subgroups*][Schutzenberger1965]
* [V. Diekert and P. Gastin, *First-order definable languages*][DiekertGastin2008]
* [M. Kufleitner, *Star-free languages and local divisors*][Kufleitner2014]
* [R. McNaughton and S. Papert, *Counter-Free Automata*][McNaughtonPapert1971]
-/

public section

namespace Cslib.Language

open FreeMonoid Cslib.Combinatorics.Words

/-! ### Powers of words and aperiodicity thresholds -/

section Threshold

variable {α : Type*}

/-- A language `L` is `n`-aperiodic when one more copy of a factor that is already repeated `n`
times never changes membership: `u xⁿ v ∈ L ↔ u xⁿ⁺¹ v ∈ L` for all words `u`, `x` and `v`. -/
@[expose] def IsAperiodicOfIndex (n : ℕ) (L : _root_.Language α) : Prop :=
  ∀ u x v : List α, u ++ (List.replicate n x).flatten ++ v ∈ L ↔
    u ++ (List.replicate (n + 1) x).flatten ++ v ∈ L

private theorem isAperiodicOfIndex_iff {n : ℕ} {L : _root_.Language α} :
    IsAperiodicOfIndex n L ↔
      ∀ u x v : List α, u ++ wordPow x n ++ v ∈ L ↔ u ++ wordPow x (n + 1) ++ v ∈ L :=
  Iff.rfl

theorem IsAperiodicOfIndex.succ {n : ℕ} {L : _root_.Language α} (h : IsAperiodicOfIndex n L) :
    IsAperiodicOfIndex (n + 1) L := by
  rw [isAperiodicOfIndex_iff] at h ⊢
  intro u x v
  simpa only [wordPow_succ', List.append_assoc] using h (u ++ x) x v

theorem IsAperiodicOfIndex.mono {n m : ℕ} {L : _root_.Language α} (h : IsAperiodicOfIndex n L)
    (hnm : n ≤ m) : IsAperiodicOfIndex m L := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem IsAperiodicOfIndex.compl {n : ℕ} {L : _root_.Language α} (h : IsAperiodicOfIndex n L) :
    IsAperiodicOfIndex n Lᶜ := fun u x v => not_congr (h u x v)

theorem IsAperiodicOfIndex.add {n : ℕ} {K L : _root_.Language α} (hK : IsAperiodicOfIndex n K)
    (hL : IsAperiodicOfIndex n L) : IsAperiodicOfIndex n (K + L) := fun u x v =>
  or_congr (hK u x v) (hL u x v)

theorem isAperiodicOfIndex_zero_language (n : ℕ) :
    IsAperiodicOfIndex n (0 : _root_.Language α) :=
  fun _ _ _ => iff_of_false (Language.notMem_zero _) (Language.notMem_zero _)

theorem isAperiodicOfIndex_singleton (a : α) :
    IsAperiodicOfIndex 2 ({[a]} : _root_.Language α) := by
  rw [isAperiodicOfIndex_iff]
  intro u x v
  by_cases hx : x = []
  · rw [hx, wordPow_nil, wordPow_nil]
  · have hne (k : ℕ) (hk : 2 ≤ k) (h : u ++ wordPow x k ++ v ∈ ({[a]} : _root_.Language α)) :
        False := by
      have hlen := congrArg List.length (Set.mem_singleton_iff.1 h)
      simp only [List.length_append, wordPow_length, List.length_singleton] at hlen
      have hkx : k ≤ k * x.length := Nat.le_mul_of_pos_right k (List.length_pos_iff.2 hx)
      omega
    exact iff_of_false (hne 2 le_rfl) (hne 3 (by decide))

/-- **Cutting a power.** A factorization `y · z` of `u xᵏ v` cuts inside `u`, inside one copy of
`x`, or inside `v`. -/
private theorem cut_wordPow {x : List α} :
    ∀ (k : ℕ) {u v y z : List α}, u ++ wordPow x k ++ v = y ++ z →
      (∃ y', u = y ++ y' ∧ z = y' ++ wordPow x k ++ v) ∨
      (∃ i j x₁ x₂, i + 1 + j = k ∧ x = x₁ ++ x₂ ∧ y = u ++ wordPow x i ++ x₁ ∧
        z = x₂ ++ wordPow x j ++ v) ∨
      (∃ v₁ v₂, v = v₁ ++ v₂ ∧ y = u ++ wordPow x k ++ v₁ ∧ z = v₂)
  | 0, u, v, y, z, h => by
    simp only [wordPow_zero, List.append_nil] at h ⊢
    rcases List.append_eq_append_iff.1 h with ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
    · exact .inr (.inr ⟨a, z, rfl, rfl, rfl⟩)
    · exact .inl ⟨b, rfl, rfl⟩
  | k + 1, u, v, y, z, h => by
    rcases cut_wordPow k (u := u ++ x)
        (by simpa only [wordPow_succ', List.append_assoc] using h) with
      ⟨y', hy', rfl⟩ | ⟨i, j, x₁, x₂, hij, hx, rfl, rfl⟩ | ⟨v₁, v₂, rfl, rfl, rfl⟩
    · rcases List.append_eq_append_iff.1 hy' with ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
      · exact .inr (.inl ⟨0, k, a, y', by omega, rfl,
          by simp only [wordPow_zero, List.append_nil], rfl⟩)
      · exact .inl ⟨b, rfl, by simp only [wordPow_succ', List.append_assoc]⟩
    · exact .inr (.inl ⟨i + 1, j, x₁, x₂, by omega, hx,
        by simp only [wordPow_succ', List.append_assoc], rfl⟩)
    · exact .inr (.inr ⟨v₁, z, rfl, by simp only [wordPow_succ', List.append_assoc], rfl⟩)

theorem IsAperiodicOfIndex.mul {n : ℕ} {K L : _root_.Language α} (hK : IsAperiodicOfIndex n K)
    (hL : IsAperiodicOfIndex n L) : IsAperiodicOfIndex (2 * n + 1) (K * L) := by
  have hge {M : _root_.Language α} (hM : IsAperiodicOfIndex n M) {i : ℕ} (hi : n ≤ i)
      (u x v : List α) : u ++ wordPow x i ++ v ∈ M ↔ u ++ wordPow x n ++ v ∈ M := by
    induction hi with
    | refl => exact Iff.rfl
    | @step m hm ih => exact (hM.mono hm u x v).symm.trans ih
  have hiff {M : _root_.Language α} (hM : IsAperiodicOfIndex n M) {i j : ℕ} (hi : n ≤ i)
      (hj : n ≤ j) (u x v : List α) : u ++ wordPow x i ++ v ∈ M ↔ u ++ wordPow x j ++ v ∈ M :=
    (hge hM hi u x v).trans (hge hM hj u x v).symm
  have hstep {a b : ℕ} (ha : 2 * n + 1 ≤ a) (hb : 2 * n + 1 ≤ b) (hab : a ≤ b + 1)
      {u x v : List α} (h : u ++ wordPow x a ++ v ∈ K * L) : u ++ wordPow x b ++ v ∈ K * L := by
    obtain ⟨y, hy, z, hz, hyz⟩ := Language.mem_mul.1 h
    rcases cut_wordPow a hyz.symm with ⟨y', rfl, rfl⟩ | ⟨i, j, x₁, x₂, hij, rfl, rfl, rfl⟩ |
        ⟨v₁, v₂, rfl, rfl, rfl⟩
    · exact Language.mem_mul.2 ⟨y, hy, y' ++ wordPow x b ++ v,
        (hiff hL (by omega) (by omega) y' x v).1 hz, by simp only [List.append_assoc]⟩
    · by_cases hi : i ≤ n
      · refine Language.mem_mul.2 ⟨_, hy, x₂ ++ wordPow (x₁ ++ x₂) (b - 1 - i) ++ v,
          (hiff hL (by omega) (by omega) x₂ (x₁ ++ x₂) v).1 hz, ?_⟩
        conv_rhs =>
          rw [show b = i + 1 + (b - 1 - i) by omega, wordPow_add, wordPow_add, wordPow_one]
        simp only [List.append_assoc]
      · refine Language.mem_mul.2 ⟨u ++ wordPow (x₁ ++ x₂) (b - 1 - j) ++ x₁,
          (hiff hK (by omega) (by omega) u (x₁ ++ x₂) x₁).1 hy, _, hz, ?_⟩
        conv_rhs =>
          rw [show b = b - 1 - j + 1 + j by omega, wordPow_add, wordPow_add, wordPow_one]
        simp only [List.append_assoc]
    · exact Language.mem_mul.2 ⟨u ++ wordPow x b ++ v₁,
        (hiff hK (by omega) (by omega) u x v₁).1 hy, z, hz, by simp only [List.append_assoc]⟩
  exact fun u x v => ⟨hstep le_rfl (by omega) (by omega), hstep (by omega) le_rfl le_rfl⟩

/-- Every star-free expression denotes an `n`-aperiodic language for some `n`. -/
theorem StarFreeExpression.exists_isAperiodicOfIndex :
    ∀ e : StarFreeExpression α, ∃ n, IsAperiodicOfIndex n e.matches'
  | .zero => ⟨0, isAperiodicOfIndex_zero_language 0⟩
  | .char a => ⟨2, isAperiodicOfIndex_singleton a⟩
  | .plus e f =>
    let ⟨n, hn⟩ := exists_isAperiodicOfIndex e
    let ⟨m, hm⟩ := exists_isAperiodicOfIndex f
    ⟨max n m, (hn.mono (le_max_left n m)).add (hm.mono (le_max_right n m))⟩
  | .compl e => (exists_isAperiodicOfIndex e).imp fun _ => IsAperiodicOfIndex.compl
  | .comp e f =>
    let ⟨n, hn⟩ := exists_isAperiodicOfIndex e
    let ⟨m, hm⟩ := exists_isAperiodicOfIndex f
    ⟨2 * max n m + 1, (hn.mono (le_max_left n m)).mul (hm.mono (le_max_right n m))⟩

/-- **Star-free languages are aperiodic**: every star-free language is `n`-aperiodic for some
`n`. -/
theorem IsStarFree.exists_isAperiodicOfIndex {L : _root_.Language α} (h : IsStarFree L) :
    ∃ n, IsAperiodicOfIndex n L :=
  let ⟨e, he⟩ := h
  he ▸ e.exists_isAperiodicOfIndex

end Threshold

/-! ### Syntactic monoids -/

section Syntactic

variable {α : Type}

private theorem ofList_wordPow (k : ℕ) (x : List α) :
    FreeMonoid.ofList (wordPow x k) = FreeMonoid.ofList x ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wordPow_succ', FreeMonoid.ofList_append, ih, pow_succ']

/-- An `n`-aperiodic language has an aperiodic syntactic monoid. -/
theorem IsAperiodicOfIndex.isAperiodicMonoid_syntacticMonoid {n : ℕ} {L : _root_.Language α}
    (h : IsAperiodicOfIndex n L) : IsAperiodicMonoid L.SyntacticMonoid := by
  intro m
  obtain ⟨x, rfl⟩ := L.MyhillCongruence.toCon.mk'_surjective m
  refine ⟨n, ?_⟩
  rw [← map_pow, ← map_pow, ← FreeMonoid.ofList_toList x, ← ofList_wordPow, ← ofList_wordPow]
  exact Language.homSyntacticMonoid_iff_myhillCongruence.2 fun w z =>
    (h w (FreeMonoid.toList x) z).symm

end Syntactic

/-! ### Aperiodic monoids recognize star-free languages -/

section Aperiodic

variable {A M : Type} [Monoid M]

/-- The image of a concatenation of blocks `u ++ [c]`. -/
private theorem prod_map_flatten_blocks (f : A → M) (c : A) (us : List (List A)) :
    (((us.map (· ++ [c])).flatten).map f).prod =
      ((us.map fun u => (u.map f).prod).map (· * f c)).prod := by
  induction us with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.prod_append, ih,
      List.prod_cons, List.map_nil, List.prod_nil, mul_one, mul_assoc]

/-! #### The local divisor -/

/-- The carrier `c M ∩ M c` of the local divisor of `M` at `c`. -/
private def LocDiv (c : M) : Type := {p : M // (∃ x, p = x * c) ∧ ∃ y, p = c * y}

namespace LocDiv

variable {c : M}

private theorem mul_right_wd {p : M} (hp : ∃ x, p = x * c) {y y' : M} (h : c * y = c * y') :
    p * y = p * y' := by
  obtain ⟨x, rfl⟩ := hp
  rw [mul_assoc, h, ← mul_assoc]

/-- The local-divisor product `(x c) ∘ (c y) = x c y`. -/
private noncomputable def mul' (p q : LocDiv c) : LocDiv c :=
  ⟨p.val * q.property.2.choose, by
    obtain ⟨xp, hxp⟩ := p.property.1
    obtain ⟨xq, hxq⟩ := q.property.1
    obtain ⟨yp, hyp⟩ := p.property.2
    refine ⟨⟨xp * xq, ?_⟩, ⟨yp * q.property.2.choose, ?_⟩⟩
    · rw [hxp, mul_assoc, ← q.property.2.choose_spec, hxq, mul_assoc]
    · rw [hyp, mul_assoc]⟩

private theorem val_mul' (p q : LocDiv c) {y : M} (hy : q.val = c * y) : (mul' p q).val =
    p.val * y :=
  mul_right_wd p.property.1 (q.property.2.choose_spec.symm.trans hy)

/-- The identity `c` of the local divisor. -/
private def one' : LocDiv c := ⟨c, ⟨1, (one_mul c).symm⟩, ⟨1, (mul_one c).symm⟩⟩

private noncomputable instance : Monoid (LocDiv c) where
  one := one'
  mul := mul'
  mul_assoc p q r := by
    obtain ⟨yq, hyq⟩ := q.property.2
    obtain ⟨yr, hyr⟩ := r.property.2
    apply Subtype.ext
    change (mul' (mul' p q) r).val = (mul' p (mul' q r)).val
    have hqr : (mul' q r).val = c * (yq * yr) := by rw [val_mul' q r hyr, hyq, mul_assoc]
    rw [val_mul' _ r hyr, val_mul' p q hyq, val_mul' p (mul' q r) hqr, mul_assoc]
  one_mul q := by
    obtain ⟨y, hy⟩ := q.property.2
    apply Subtype.ext
    change (mul' one' q).val = q.val
    rw [val_mul' _ q hy, hy]
    rfl
  mul_one p := by
    apply Subtype.ext
    change (mul' p one').val = p.val
    rw [val_mul' p _ (y := 1) (mul_one c).symm, mul_one]

private theorem val_one : (1 : LocDiv c).val = c := rfl

private theorem val_mul (p q : LocDiv c) {y : M} (hy : q.val = c * y) : (p * q).val = p.val * y :=
  val_mul' p q hy

private instance [Finite M] : Finite (LocDiv c) :=
  inferInstanceAs (Finite {p : M // (∃ x, p = x * c) ∧ ∃ y, p = c * y})

private theorem card_lt [Finite M] (hc : ¬ ((∃ x, (1 : M) = x * c) ∧ ∃ y, (1 : M) = c * y)) :
    Nat.card (LocDiv c) < Nat.card M :=
  Finite.card_subtype_lt (p := fun p : M => (∃ x, p = x * c) ∧ ∃ y, p = c * y) hc

private theorem isAperiodicMonoid (hM : IsAperiodicMonoid M) : IsAperiodicMonoid (LocDiv c) := by
  intro p
  obtain ⟨y, hy⟩ := p.property.2
  have hpow (k : ℕ) : (p ^ (k + 1)).val = c * y ^ (k + 1) := by
    induction k with
    | zero => rw [zero_add, pow_one, pow_one, hy]
    | succ k ih => rw [pow_succ, val_mul _ p hy, ih, pow_succ y (k + 1), mul_assoc]
  obtain ⟨t, ht⟩ := hM y
  exact ⟨t + 1, Subtype.ext <| by rw [hpow (t + 1), hpow t, pow_succ y (t + 1), ht, ← pow_succ, ht]⟩

/-- The letter `t ↦ c t c` of the local divisor. -/
private def gen (c t : M) : LocDiv c := ⟨c * t * c, ⟨c * t, rfl⟩, ⟨t * c, mul_assoc c t c⟩⟩

private theorem val_prod_map_gen : ∀ ts : List M,
    ((ts.map (gen c)).prod).val = c * (ts.map (· * c)).prod
  | [] => by simp [val_one]
  | t :: ts => by
    rw [List.map_cons, List.prod_cons, val_mul _ _ (val_prod_map_gen ts), List.map_cons,
      List.prod_cons]
    simp only [gen, mul_assoc]

end LocDiv

/-! #### Star-free languages over sub-alphabets -/

private theorem exists_map_val_eq {p : A → Prop} :
    ∀ w : List A, (∀ a ∈ w, p a) → ∃ v : List {a // p a}, v.map Subtype.val = w
  | [], _ => ⟨[], rfl⟩
  | a :: w, h =>
    let ⟨v, hv⟩ := exists_map_val_eq w fun b hb => h b (List.mem_cons_of_mem a hb)
    ⟨⟨a, h a List.mem_cons_self⟩ :: v, by rw [List.map_cons, hv]⟩

/-- The words over `A` using only letters satisfying `p`. -/
private def allMem (p : A → Prop) : _root_.Language A := {w | ∀ a ∈ w, p a}

/-- The image in `A` of a language over the sub-alphabet `{a // p a}`. -/
private def liftLang {p : A → Prop} (K : _root_.Language {a // p a}) : _root_.Language A :=
  {w | ∃ v ∈ K, v.map Subtype.val = w}

/-- Over a finite alphabet, a star-free language over a sub-alphabet is star-free over the
alphabet. -/
private theorem isStarFree_liftLang [Finite A] {p : A → Prop} :
    ∀ e : StarFreeExpression {a // p a}, IsStarFree (liftLang e.matches')
  | .zero => by
    suffices liftLang (StarFreeExpression.zero : StarFreeExpression {a // p a}).matches' =
        (0 : _root_.Language A) from this ▸ IsStarFree.zero
    exact Set.ext fun w =>
      iff_of_false (fun ⟨v, hv, _⟩ => Language.notMem_zero v hv) (Language.notMem_zero w)
  | .char b => by
    suffices liftLang (StarFreeExpression.char b).matches' = ({[b.val]} : _root_.Language A) from
      this ▸ IsStarFree.char b.val
    refine Set.ext fun w => ⟨fun ⟨_, hv, hw⟩ => ?_, fun h => ⟨[b], rfl, h.symm⟩⟩
    rw [← hw, (_root_.Language.mem_singleton _ _).1 hv]
    rfl
  | .plus e f => by
    suffices liftLang (e.plus f).matches' = liftLang e.matches' + liftLang f.matches' from
      this ▸ (isStarFree_liftLang e).add (isStarFree_liftLang f)
    refine Set.ext fun w => ?_
    change (∃ v ∈ e.matches' + f.matches', v.map Subtype.val = w) ↔
      (∃ v ∈ e.matches', v.map Subtype.val = w) ∨ (∃ v ∈ f.matches', v.map Subtype.val = w)
    simp only [Language.mem_add, or_and_right, exists_or]
  | .comp e f => by
    suffices liftLang (e.comp f).matches' = liftLang e.matches' * liftLang f.matches' from
      this ▸ (isStarFree_liftLang e).mul (isStarFree_liftLang f)
    refine Set.ext fun w => ⟨?_, fun hw => ?_⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Language.mem_mul.1 hv
      exact Language.mem_mul.2 ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, (List.map_append ..).symm⟩
    · obtain ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, rfl⟩ := Language.mem_mul.1 hw
      exact ⟨v₁ ++ v₂, Language.mem_mul.2 ⟨v₁, hv₁, v₂, hv₂, rfl⟩, List.map_append ..⟩
  | .compl e => by
    suffices liftLang e.compl.matches' = allMem p ⊓ (liftLang e.matches')ᶜ from
      this ▸ (IsStarFree.setOf_forall_mem p).inf (isStarFree_liftLang e).compl
    refine Set.ext fun w => ⟨?_, fun ⟨hw, hne⟩ => ?_⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨fun _ ha => ?_,
        fun ⟨_, hv', heq⟩ => hv (List.map_injective_iff.2 Subtype.val_injective heq ▸ hv')⟩
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      exact b.property
    · obtain ⟨v, rfl⟩ := exists_map_val_eq w hw
      exact ⟨v, fun hv => hne ⟨v, hv, rfl⟩, rfl⟩

/-! #### Blocks ending in a marker letter -/

/-- Factorizations into `c`-free blocks each followed by `c` are unique. -/
private theorem blocks_inj {c : A} :
    ∀ {us vs : List (List A)}, (∀ u ∈ us, c ∉ u) → (∀ v ∈ vs, c ∉ v) →
      (us.map (· ++ [c])).flatten = (vs.map (· ++ [c])).flatten → us = vs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | u :: _, v :: _, hus, hvs, h => by
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.singleton_append] at h
    obtain ⟨rfl, h'⟩ := (List.append_cons_inj_of_notMem_prefix
      (hus u List.mem_cons_self) (hvs v List.mem_cons_self)).1 h
    exact congrArg (u :: ·) (blocks_inj (fun _ hu => hus _ (List.mem_cons_of_mem _ hu))
      (fun _ hv => hvs _ (List.mem_cons_of_mem _ hv)) h')

/-- Every word is a concatenation of `c`-free blocks each followed by `c`, then a `c`-free tail. -/
private theorem exists_blocks_append (c : A) :
    ∀ w : List A, ∃ us : List (List A), ∃ r : List A, (∀ u ∈ us, c ∉ u) ∧ c ∉ r ∧
      w = (us.map (· ++ [c])).flatten ++ r
  | [] => ⟨[], [], by simp, by simp, rfl⟩
  | a :: w => by
    obtain ⟨us, r, hus, hr, rfl⟩ := exists_blocks_append c w
    by_cases ha : a = c
    · exact ⟨[] :: us, r, by simpa using hus, hr, by simp [ha]⟩
    · cases us with
      | nil => exact ⟨[], a :: r, by simp, by simp [Ne.symm ha, hr], by simp⟩
      | cons u us =>
        refine ⟨(a :: u) :: us, r, ?_, hr, by simp⟩
        simp only [List.mem_cons, forall_eq_or_imp] at hus ⊢
        exact ⟨by simp [Ne.symm ha, hus.1], hus.2⟩

/-- The words whose `c`-free blocks, each followed by `c`, have images spelling a word of `K`. -/
private def blocks (c : A) (f : A → M) (K : _root_.Language M) : _root_.Language A :=
  {w | ∃ us : List (List A), (∀ u ∈ us, c ∉ u) ∧ (us.map (· ++ [c])).flatten = w ∧
    us.map (fun u => (u.map f).prod) ∈ K}

/-- The `c`-free words with image `t`. -/
private def cfree (c : A) (f : A → M) (t : M) : _root_.Language A :=
  {w | c ∉ w ∧ (w.map f).prod = t}

private theorem blocks_top_eq (c : A) (f : A → M) :
    blocks c f ⊤ = 1 + ⊤ * {[c]} := by
  refine Set.ext fun w => ⟨?_, ?_⟩
  · rintro ⟨us, -, rfl, -⟩
    induction us with
    | nil => exact .inl rfl
    | cons u us ih =>
      refine .inr (Language.mem_mul.2 ?_)
      rcases ih with h | h
      · exact ⟨u, trivial, [c], rfl, by simp [(Language.mem_one _).1 h]⟩
      · obtain ⟨p, -, q, hq, hpq⟩ := Language.mem_mul.1 h
        exact ⟨u ++ [c] ++ p, trivial, q, hq,
          by rw [List.map_cons, List.flatten_cons, ← hpq, List.append_assoc]⟩
  · rintro (rfl | h)
    · exact ⟨[], by simp, rfl, trivial⟩
    · obtain ⟨p, -, q, hq, rfl⟩ := Language.mem_mul.1 h
      rw [(_root_.Language.mem_singleton _ _).1 hq]
      obtain ⟨us, r, hus, hr, rfl⟩ := exists_blocks_append c p
      exact ⟨us ++ [r], by simpa [List.mem_append, or_imp, forall_and] using ⟨hus, hr⟩,
        by simp, trivial⟩

private theorem isStarFree_blocks [Finite A] (c : A) (f : A → M)
    (hcf : ∀ t : M, IsStarFree (cfree c f t)) :
    ∀ e : StarFreeExpression M, IsStarFree (blocks c f e.matches')
  | .zero => by
    suffices blocks c f (StarFreeExpression.zero : StarFreeExpression M).matches' =
        (0 : _root_.Language A) from this ▸ IsStarFree.zero
    exact Set.ext fun w =>
      iff_of_false (fun ⟨_, _, _, h⟩ => Language.notMem_zero _ h) (Language.notMem_zero w)
  | .char t => by
    suffices blocks c f (StarFreeExpression.char t).matches' = cfree c f t * {[c]} from
      this ▸ (hcf t).mul (IsStarFree.char c)
    refine Set.ext fun w => ⟨?_, fun hw => ?_⟩
    · rintro ⟨us, hus, rfl, hts⟩
      obtain ⟨u, rfl, hu⟩ :=
        List.map_eq_singleton_iff.1 ((_root_.Language.mem_singleton _ _).1 hts)
      exact Language.mem_mul.2 ⟨u, ⟨hus u List.mem_cons_self, hu⟩, [c], rfl, by simp⟩
    · obtain ⟨u, ⟨hcu, hu⟩, _, hc, rfl⟩ := Language.mem_mul.1 hw
      rw [(_root_.Language.mem_singleton _ _).1 hc]
      exact ⟨[u], by simpa using hcu, by simp, by simp [hu]⟩
  | .plus e g => by
    suffices blocks c f (e.plus g).matches' = blocks c f e.matches' + blocks c f g.matches' from
      this ▸ (isStarFree_blocks c f hcf e).add (isStarFree_blocks c f hcf g)
    refine Set.ext fun w => ?_
    change (∃ us : List (List A), (∀ u ∈ us, c ∉ u) ∧ (us.map (· ++ [c])).flatten = w ∧
        us.map (fun u => (u.map f).prod) ∈ e.matches' + g.matches') ↔
      (∃ us : List (List A), (∀ u ∈ us, c ∉ u) ∧ (us.map (· ++ [c])).flatten = w ∧
        us.map (fun u => (u.map f).prod) ∈ e.matches') ∨
      (∃ us : List (List A), (∀ u ∈ us, c ∉ u) ∧ (us.map (· ++ [c])).flatten = w ∧
        us.map (fun u => (u.map f).prod) ∈ g.matches')
    simp only [Language.mem_add, and_or_left, exists_or]
  | .comp e g => by
    suffices blocks c f (e.comp g).matches' = blocks c f e.matches' * blocks c f g.matches' from
      this ▸ (isStarFree_blocks c f hcf e).mul (isStarFree_blocks c f hcf g)
    refine Set.ext fun w => ⟨?_, fun hw => ?_⟩
    · rintro ⟨us, hus, rfl, h⟩
      obtain ⟨ts₁, hts₁, ts₂, hts₂, hts⟩ := Language.mem_mul.1 h
      obtain ⟨us₁, us₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hts.symm
      exact Language.mem_mul.2 ⟨_, ⟨us₁, fun u hu => hus u (List.mem_append_left _ hu), rfl, hts₁⟩,
        _, ⟨us₂, fun u hu => hus u (List.mem_append_right _ hu), rfl, hts₂⟩, by simp⟩
    · obtain ⟨_, ⟨us₁, hus₁, rfl, h₁⟩, _, ⟨us₂, hus₂, rfl, h₂⟩, rfl⟩ := Language.mem_mul.1 hw
      exact ⟨us₁ ++ us₂, by simpa [List.mem_append, or_imp, forall_and] using ⟨hus₁, hus₂⟩,
        by simp, List.map_append .. ▸ Language.mem_mul.2 ⟨_, h₁, _, h₂, rfl⟩⟩
  | .compl e => by
    suffices blocks c f e.compl.matches' = blocks c f ⊤ ⊓ (blocks c f e.matches')ᶜ from
      this ▸ (blocks_top_eq c f ▸ IsStarFree.one.add (IsStarFree.top.mul (IsStarFree.char c))).inf
        (isStarFree_blocks c f hcf e).compl
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨us, hus, rfl, h⟩
      exact ⟨⟨us, hus, rfl, trivial⟩, fun ⟨vs, hvs, heq, h'⟩ => h (blocks_inj hvs hus heq ▸ h')⟩
    · rintro ⟨⟨us, hus, rfl, -⟩, hne⟩
      exact ⟨us, hus, rfl, fun h => hne ⟨us, hus, rfl, h⟩⟩

/-! #### The induction -/

/-- The words whose image under `f` is `m`. -/
private def prodEq (f : A → M) (m : M) : _root_.Language A := {w | (w.map f).prod = m}

/-- If every letter maps to `1`, the language `prodEq f m` is empty or everything. -/
private theorem isStarFree_prodEq_of_forall_eq_one (f : A → M) (hf : ∀ a, f a = 1) (m : M) :
    IsStarFree (prodEq f m) := by
  have hw (w : List A) : (w.map f).prod = 1 :=
    List.prod_eq_one fun _ hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      exact hf a
  by_cases hm : m = 1
  · exact (Set.ext fun w => iff_of_true (by rw [prodEq, Set.mem_ofPred_eq, hw, hm]) trivial :
      prodEq f m = ⊤) ▸ IsStarFree.top
  · exact (Set.ext fun w => iff_of_false (fun h => hm (h.symm.trans (hw w)))
      (Language.notMem_zero w) : prodEq f m = 0) ▸ IsStarFree.zero

/-- **Unique factorization around a marker letter `c`.** -/
private theorem prodEq_eq (c : A) (f : A → M) (m : M) :
    prodEq f m =
      cfree c f m + ⨆ i : {i : M × LocDiv (f c) × M // i.1 * i.2.1.val * i.2.2 = m},
        cfree c f i.val.1 * {[c]} *
          blocks c f {ts : List M | (ts.map (LocDiv.gen (f c))).prod = i.val.2.1} *
          cfree c f i.val.2.2 := by
  refine Set.ext fun w => (Language.mem_add ..).trans ?_ |>.symm
  rw [Language.mem_iSup]
  constructor
  · rintro (h | ⟨⟨⟨m₀, x, m₁⟩, rfl⟩, hw⟩)
    · exact h.2
    · obtain ⟨w', hw', w₁, hw₁, rfl⟩ := Language.mem_mul.1 hw
      obtain ⟨w'', hw'', _, ⟨us, -, rfl, hus⟩, rfl⟩ := Language.mem_mul.1 hw'
      obtain ⟨w₀, hw₀, _, hc, rfl⟩ := Language.mem_mul.1 hw''
      rw [(_root_.Language.mem_singleton _ _).1 hc]
      have hx : x.val = f c * ((us.map fun u => (u.map f).prod).map (· * f c)).prod := by
        have hus' : ((us.map fun u => (u.map f).prod).map (LocDiv.gen (f c))).prod = x := hus
        rw [← hus', LocDiv.val_prod_map_gen]
      simp only [prodEq, Set.mem_ofPred_eq, List.map_append, List.prod_append, hw₀.2, hw₁.2,
        prod_map_flatten_blocks, hx, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, mul_assoc]
  · intro hw
    by_cases hcw : c ∈ w
    · right
      obtain ⟨us, r, hus, hr, rfl⟩ := exists_blocks_append c w
      rcases us with _ | ⟨u, us⟩
      · simp [hr] at hcw
      · let x : LocDiv (f c) := ((us.map fun v => (v.map f).prod).map (LocDiv.gen (f c))).prod
        refine ⟨⟨((u.map f).prod, x, (r.map f).prod), ?_⟩,
          Language.mem_mul.2 ⟨_, Language.mem_mul.2 ⟨_, Language.mem_mul.2 ⟨u,
            ⟨hus u List.mem_cons_self, rfl⟩, [c], rfl, rfl⟩, _,
            ⟨us, fun v hv => hus v (List.mem_cons_of_mem u hv), rfl, rfl⟩, rfl⟩,
            r, ⟨hr, rfl⟩, by simp only [List.map_cons, List.flatten_cons, List.append_assoc]⟩⟩
        rw [← hw, LocDiv.val_prod_map_gen]
        simp only [List.map_cons, List.flatten_cons, List.map_append, List.prod_append,
          prod_map_flatten_blocks, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    · exact .inl ⟨hcw, hw⟩

private theorem isStarFree_prodEq_aux :
    ∀ (n : ℕ) (M : Type) [Monoid M] [Finite M], Nat.card M ≤ n → IsAperiodicMonoid M →
      ∀ (k : ℕ) (A : Type) [Finite A], Nat.card A ≤ k → ∀ (f : A → M) (m : M),
        IsStarFree (prodEq f m)
  | 0, M, _, _, hM, _, _, _, _, _, _, _ => absurd (Nat.card_pos (α := M)) (by omega)
  | n + 1, M, _, _, hcardM, hM, 0, A, _, hA, f, m =>
    isStarFree_prodEq_of_forall_eq_one f (fun a =>
      absurd (Nat.card_pos_iff.2 ⟨⟨a⟩, inferInstance⟩) (by omega)) m
  | n + 1, M, _, _, hcardM, hM, k + 1, A, _, hA, f, m => by
    classical
    by_cases hall : ∀ a, f a = 1
    · exact isStarFree_prodEq_of_forall_eq_one f hall m
    push Not at hall
    obtain ⟨c, hc⟩ := hall
    have hnu : ¬ ((∃ x, (1 : M) = x * f c) ∧ ∃ y, (1 : M) = f c * y) := by
      rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      have hxy : x = y := by rw [← mul_one x, hy, ← mul_assoc, ← hx, one_mul]
      let u : Mˣ := ⟨f c, x, hxy ▸ hy.symm, hx.symm⟩
      obtain ⟨t, ht⟩ := hM (f c)
      have hu : u * u ^ t = 1 * u ^ t := by
        rw [← pow_succ', one_mul]
        exact Units.ext (by simpa only [Units.val_pow_eq_pow_val] using ht)
      exact hc (congrArg Units.val (mul_right_cancel hu))
    have hcf (t : M) : IsStarFree (cfree c f t) := by
      have hB : Nat.card {a : A // a ≠ c} ≤ k :=
        Nat.lt_succ_iff.1 ((Finite.card_subtype_lt (x := c) (by simp)).trans_le hA)
      obtain ⟨e, he⟩ := isStarFree_prodEq_aux (n + 1) M hcardM hM k {a : A // a ≠ c} hB
        (fun b => f b.val) t
      suffices cfree c f t = liftLang e.matches' from this ▸ isStarFree_liftLang e
      rw [he]
      refine Set.ext fun w => ⟨?_, ?_⟩
      · rintro ⟨hcw, rfl⟩
        obtain ⟨v, rfl⟩ := exists_map_val_eq (p := fun a : A => a ≠ c) w
          fun a ha hac => hcw (hac ▸ ha)
        exact ⟨v, show (v.map fun b => f b.val).prod = _ by simp, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨fun hmem => ?_, by
          simpa only [List.map_map, Function.comp_def] using
            (show (v.map fun b => f b.val).prod = t from hv)⟩
        obtain ⟨b, -, hb⟩ := List.mem_map.1 hmem
        exact b.property hb
    have hmid (x : LocDiv (f c)) :
        IsStarFree (blocks c f {ts : List M | (ts.map (LocDiv.gen (f c))).prod = x}) := by
      obtain ⟨e, he⟩ := isStarFree_prodEq_aux n (LocDiv (f c))
        (Nat.lt_succ_iff.1 ((LocDiv.card_lt hnu).trans_le hcardM))
        (LocDiv.isAperiodicMonoid hM) (Nat.card M) M le_rfl (LocDiv.gen (f c)) x
      exact (congrArg (blocks c f) he).symm ▸ isStarFree_blocks c f hcf e
    rw [prodEq_eq c f m]
    exact (hcf m).add (IsStarFree.iSup fun i =>
      (((hcf _).mul (IsStarFree.char c)).mul (hmid _)).mul (hcf _))

/-- **Aperiodic ⇒ star-free** [Kufleitner2014]: for a finite aperiodic
monoid `M` and a letter map `f`, every language `{w | (w.map f).prod = m}` over a finite alphabet
is star-free. -/
theorem isStarFree_setOf_prod_map_eq [Finite A] [Finite M] (hM : IsAperiodicMonoid M)
    (f : A → M) (m : M) : IsStarFree {w : List A | (w.map f).prod = m} :=
  isStarFree_prodEq_aux _ M le_rfl hM _ A le_rfl f m

private theorem map_ofList_eq_prod (f : FreeMonoid A →* M) :
    ∀ w : List A, f (FreeMonoid.ofList w) = (w.map (f ∘ FreeMonoid.of)).prod
  | [] => by rw [FreeMonoid.ofList_nil, map_one, List.map_nil, List.prod_nil]
  | a :: w => by
    rw [FreeMonoid.ofList_cons, map_mul, map_ofList_eq_prod f w, List.map_cons, List.prod_cons]
    rfl

/-- **Languages recognized by finite aperiodic monoids are star-free.** -/
theorem isStarFree_preimage_of_isAperiodicMonoid [Finite A] [Finite M] (hM : IsAperiodicMonoid M)
    (f : FreeMonoid A →* M) (S : Set M) : IsStarFree ((f ∘ FreeMonoid.ofList) ⁻¹' S) := by
  suffices ((f ∘ FreeMonoid.ofList) ⁻¹' S : _root_.Language A) =
      ⨆ m : S, prodEq (f ∘ FreeMonoid.of) m.val from
    this ▸ IsStarFree.iSup fun m => isStarFree_prodEq_aux _ M le_rfl hM _ A le_rfl _ m.val
  refine Set.ext fun w => ?_
  change f (FreeMonoid.ofList w) ∈ S ↔ w ∈ ⨆ m : S, prodEq (f ∘ FreeMonoid.of) m.val
  rw [Language.mem_iSup, map_ofList_eq_prod]
  exact ⟨fun hw => ⟨⟨_, hw⟩, rfl⟩, fun ⟨m, hm⟩ => (hm : (w.map _).prod = m.val) ▸ m.property⟩

end Aperiodic

/-! ### Schützenberger's theorem -/

section Main

variable {α : Type} [Finite α] {L : _root_.Language α}

/-- **Schützenberger's theorem** [Schützenberger 1965][Schutzenberger1965]: over a finite
alphabet, a language is star-free if and only if it is regular and its syntactic monoid is
aperiodic. -/
theorem isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid :
    IsStarFree L ↔ L.IsRegular ∧ IsAperiodicMonoid L.SyntacticMonoid := by
  refine ⟨fun h => ⟨h.isRegular,
      let ⟨_, hn⟩ := h.exists_isAperiodicOfIndex
      hn.isAperiodicMonoid_syntacticMonoid⟩, fun ⟨hreg, hap⟩ => ?_⟩
  have : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).1 hreg
  simpa only [Cslib.ForMathlib.Language.preimage_image_homSyntacticMonoid] using
    isStarFree_preimage_of_isAperiodicMonoid hap L.homSyntacticMonoid
      ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L)

/-- **Schützenberger's theorem**, monoid form: over a finite alphabet, a language is star-free if
and only if it is recognized by a finite aperiodic monoid. -/
theorem isStarFree_iff_exists_isAperiodicMonoid :
    IsStarFree L ↔ ∃ (M : Type) (_ : Monoid M) (_ : Finite M), IsAperiodicMonoid M ∧
      ∃ (f : FreeMonoid α →* M) (S : Set M), (f ∘ FreeMonoid.ofList) ⁻¹' S = L :=
  ⟨fun h =>
    let ⟨hreg, hap⟩ := isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid.1 h
    ⟨L.SyntacticMonoid, inferInstance, (Language.IsRegular.iff_finite_syntacticMonoid L).1 hreg,
      hap, L.homSyntacticMonoid, (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L,
      Cslib.ForMathlib.Language.preimage_image_homSyntacticMonoid L⟩,
   fun ⟨_, _, _, hM, f, S, hfS⟩ => hfS ▸ isStarFree_preimage_of_isAperiodicMonoid hM f S⟩

/-- **Schützenberger's theorem**, combinatorial form: over a finite alphabet, a language is
star-free if and only if it is regular and `n`-aperiodic for some `n`. -/
theorem isStarFree_iff_isRegular_and_exists_isAperiodicOfIndex :
    IsStarFree L ↔ L.IsRegular ∧ ∃ n, IsAperiodicOfIndex n L :=
  ⟨fun h => ⟨h.isRegular, h.exists_isAperiodicOfIndex⟩, fun ⟨hreg, _, hn⟩ =>
    isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid.2
      ⟨hreg, hn.isAperiodicMonoid_syntacticMonoid⟩⟩

end Main

/-! ### Deciding star-freeness of the language of a DFA -/

section Decide

open Cslib.Automata

/-- In a finite aperiodic monoid, every element satisfies `m ^ s = m ^ (s + 1)` as soon as `s` is
at least the cardinality of the monoid. -/
private theorem pow_eq_pow_succ_of_card_le {M : Type} [Monoid M] [Finite M]
    (hM : IsAperiodicMonoid M) {s : ℕ} (hs : Nat.card M ≤ s) (m : M) : m ^ s = m ^ (s + 1) := by
  classical
  have := Fintype.ofFinite M
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (s + 1) => m ^ (k : ℕ)) (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      omega)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have hper (p : ℕ) : m ^ ((i : ℕ) + p * ((j : ℕ) - i)) = m ^ (i : ℕ) := by
    induction p with
    | zero => rw [zero_mul, add_zero]
    | succ p ih =>
      rw [show (i : ℕ) + (p + 1) * ((j : ℕ) - i) = (j : ℕ) + p * ((j : ℕ) - i) by
        rw [Nat.succ_mul]
        omega, pow_add, ← heq, ← pow_add, ih]
  obtain ⟨t, ht⟩ := hM m
  have hit : m ^ (i : ℕ) = m ^ t :=
    (hper t).symm.trans (pow_eq_of_pow_succ_eq ht _
      (Nat.le_add_left_of_le (Nat.le_mul_of_pos_right t (Nat.sub_pos_of_lt hlt))))
  have hi : m ^ ((i : ℕ) + 1) = m ^ (i : ℕ) := by rw [pow_succ', hit, ← pow_succ', ht]
  have his : (i : ℕ) ≤ s := Nat.lt_succ_iff.1 i.isLt
  rw [pow_eq_of_pow_succ_eq hi s his, pow_eq_of_pow_succ_eq hi (s + 1) (Nat.le_succ_of_le his)]

/-- A syntactic monoid in which every element satisfies `m ^ n = m ^ (n + 1)` makes the language
`n`-aperiodic. -/
private theorem isAperiodicOfIndex_of_syntacticMonoid {α : Type} {L : _root_.Language α} {n : ℕ}
    (h : ∀ m : L.SyntacticMonoid, m ^ n = m ^ (n + 1)) : IsAperiodicOfIndex n L := by
  rw [isAperiodicOfIndex_iff]
  intro u x v
  have hx := h (L.homSyntacticMonoid (FreeMonoid.ofList x))
  rw [← map_pow, ← map_pow, ← ofList_wordPow, ← ofList_wordPow] at hx
  exact Language.homSyntacticMonoid_iff_myhillCongruence.1 hx u v

variable {α State : Type}

/-- The transition maps of the words of length at most `k` of a DFA, computed by closure. -/
@[expose] def transitionMaps [Fintype α] [Fintype State] [DecidableEq State]
    (dfa : DA.FinAcc State α) : ℕ → Finset (State → State)
  | 0 => {id}
  | k + 1 => transitionMaps dfa k ∪ (transitionMaps dfa k ×ˢ (Finset.univ : Finset α)).image
      fun p => fun s => dfa.tr (p.1 s) p.2

/-- **A sound and complete decision procedure for star-freeness of DFA languages.** With
`N = |State → State|`, it checks `σ (τ_x^N q) ∈ F ↔ σ (τ_x^(N + 1) q) ∈ F` for every reachable state
`q` and all transition maps `τ_x`, `σ` of words. -/
@[expose] def starFreeTest [Fintype α] [Fintype State] [DecidableEq State]
    (dfa : DA.FinAcc State α) [DecidablePred (· ∈ dfa.accept)] : Bool :=
  decide (∀ τ ∈ transitionMaps dfa (Fintype.card (State → State)),
    ∀ x ∈ transitionMaps dfa (Fintype.card (State → State)),
      ∀ σ ∈ transitionMaps dfa (Fintype.card (State → State)),
        (σ (x^[Fintype.card (State → State)] (τ dfa.start)) ∈ dfa.accept ↔
          σ (x^[Fintype.card (State → State) + 1] (τ dfa.start)) ∈ dfa.accept))

variable (dfa : DA.FinAcc State α)

/-- The transition map of a word. -/
private def trMap (w : List α) : State → State := fun s => dfa.mtr s w

private theorem trMap_append (w v : List α) : trMap dfa (w ++ v) = trMap dfa v ∘ trMap dfa w :=
  funext fun _ => FLTS.mtr_append_eq

private theorem trMap_concat (w : List α) (a : α) (s : State) :
    trMap dfa (w ++ [a]) s = dfa.tr (trMap dfa w s) a :=
  FLTS.mtr_concat_eq

private theorem trMap_wordPow (k : ℕ) (x : List α) :
    trMap dfa (wordPow x k) = (trMap dfa x)^[k] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wordPow_succ', trMap_append, ih, Function.iterate_succ]

private theorem mem_language_iff (w : List α) :
    w ∈ Acceptor.language dfa ↔ trMap dfa w dfa.start ∈ dfa.accept := Iff.rfl

section Finite

variable [Fintype State] [DecidableEq State]

/-- Every transition map is realized by a word of length at most `|State → State|`. -/
private theorem exists_short (w : List α) :
    ∃ w' : List α, w'.length ≤ Fintype.card (State → State) ∧ trMap dfa w' = trMap dfa w := by
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hn : n ≤ Fintype.card (State → State)
    · exact ⟨w, h ▸ hn, rfl⟩
    · obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (w.length + 1) => trMap dfa (w.take i)) (by
          rw [Fintype.card_fin]
          omega)
      wlog hlt : i < j generalizing i j
      · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
      have hlen : (w.take i ++ w.drop j).length < n := by
        simp only [List.length_append, List.length_take, List.length_drop]
        have := j.isLt
        omega
      have htr : trMap dfa (w.take i ++ w.drop j) = trMap dfa w := by
        rw [trMap_append, heq, ← trMap_append, List.take_append_drop]
      obtain ⟨w', h₁, h₂⟩ := ih _ hlen (w.take i ++ w.drop j) rfl
      exact ⟨w', h₁, h₂.trans htr⟩

/-- The syntactic monoid of a DFA language has at most `|State → State|` elements. -/
private theorem card_syntacticMonoid_le :
    Nat.card (Acceptor.language dfa).SyntacticMonoid ≤ Fintype.card (State → State) := by
  classical
  let L := Acceptor.language dfa
  let g : {τ : State → State // ∃ w : List α, trMap dfa w = τ} → L.SyntacticMonoid :=
    fun τ => L.homSyntacticMonoid (FreeMonoid.ofList τ.property.choose)
  have hg : Function.Surjective g := fun m => by
    obtain ⟨x, rfl⟩ := L.MyhillCongruence.toCon.mk'_surjective m
    refine ⟨⟨trMap dfa (FreeMonoid.toList x), _, rfl⟩,
      Language.homSyntacticMonoid_iff_myhillCongruence.2 fun u v => ?_⟩
    have hspec := (⟨_, rfl⟩ :
      ∃ w : List α, trMap dfa w = trMap dfa (FreeMonoid.toList x)).choose_spec
    simp only [L, mem_language_iff, trMap_append, hspec]
  exact ((Nat.card_le_card_of_surjective g hg).trans (Finite.card_subtype_le _)).trans_eq
    Nat.card_eq_fintype_card

variable [Fintype α]

private theorem mem_transitionMaps (k : ℕ) (τ : State → State) :
    τ ∈ transitionMaps dfa k ↔ ∃ w : List α, w.length ≤ k ∧ trMap dfa w = τ := by
  induction k generalizing τ with
  | zero =>
    simp only [transitionMaps, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff,
      exists_eq_left]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | succ k ih =>
    simp only [transitionMaps, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, and_true, Prod.exists, ih]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨τ', a, ⟨w, hw, rfl⟩, rfl⟩)
      · exact ⟨w, Nat.le_succ_of_le hw, rfl⟩
      · exact ⟨w ++ [a], (by
            simpa only [List.length_append, List.length_singleton] using Nat.succ_le_succ hw),
          funext fun s => trMap_concat dfa w a s⟩
    · rintro ⟨w, hw, rfl⟩
      by_cases hwk : w.length ≤ k
      · exact .inl ⟨w, hwk, rfl⟩
      · rcases w.eq_nil_or_concat with rfl | ⟨w', a, rfl⟩
        · exact .inl ⟨[], Nat.zero_le k, rfl⟩
        · rw [List.concat_eq_append] at hw ⊢
          rw [List.length_append, List.length_singleton] at hw
          exact .inr ⟨trMap dfa w', a, ⟨w', Nat.le_of_succ_le_succ hw, rfl⟩,
            funext fun s => (trMap_concat dfa w' a s).symm⟩

private theorem mem_transitionMaps_card (τ : State → State) :
    τ ∈ transitionMaps dfa (Fintype.card (State → State)) ↔ ∃ w : List α, trMap dfa w = τ :=
  (mem_transitionMaps dfa _ τ).trans ⟨fun ⟨w, _, h⟩ => ⟨w, h⟩, fun ⟨w, h⟩ =>
    let ⟨w', h₁, h₂⟩ := exists_short dfa w
    ⟨w', h₁, h₂.trans h⟩⟩

/-- **Correctness of `starFreeTest`**: it returns `true` exactly when the language of the DFA is
star-free (equivalently, by McNaughton–Papert, first-order definable). -/
theorem starFreeTest_eq_true_iff [DecidablePred (· ∈ dfa.accept)] :
    starFreeTest dfa = true ↔ IsStarFree (Acceptor.language dfa) := by
  set N := Fintype.card (State → State)
  have htest : starFreeTest dfa = true ↔ IsAperiodicOfIndex N (Acceptor.language dfa) := by
    rw [starFreeTest, @decide_eq_true_iff _ (id _), isAperiodicOfIndex_iff]
    simp only [mem_transitionMaps_card, forall_exists_index, forall_apply_eq_imp_iff,
      mem_language_iff, trMap_append, trMap_wordPow, Function.comp_apply]
    rfl
  rw [htest]
  refine ⟨fun h => isStarFree_iff_isRegular_and_exists_isAperiodicOfIndex.2
    ⟨Cslib.Language.IsRegular.iff_dfa.2 ⟨State, inferInstance, dfa, rfl⟩, N, h⟩, fun h => ?_⟩
  obtain ⟨hreg, hap⟩ := isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid.1 h
  have : Finite (Acceptor.language dfa).SyntacticMonoid :=
    (Language.IsRegular.iff_finite_syntacticMonoid _).1 hreg
  exact isAperiodicOfIndex_of_syntacticMonoid fun m =>
    pow_eq_pow_succ_of_card_le hap (card_syntacticMonoid_le dfa) m

/-- Star-freeness of DFA languages is decidable, through `starFreeTest`. -/
instance decidableIsStarFreeLanguage [DecidablePred (· ∈ dfa.accept)] :
    Decidable (IsStarFree (Acceptor.language dfa)) :=
  decidable_of_iff _ (starFreeTest_eq_true_iff dfa)

end Finite

end Decide

end Cslib.Language

namespace Cslib.Logic.WordMSO

open Cslib.Language

variable {α : Type} [Finite α] {L : _root_.Language α}

/-- **`FO[<] = aperiodic`**: over a finite alphabet, a language is first-order definable if and only
if it is recognized by a finite aperiodic monoid
([McNaughton–Papert][McNaughtonPapert1971] and [Schützenberger][Schutzenberger1965]). -/
theorem foDefinable_iff_exists_isAperiodicMonoid :
    FODefinable L ↔ ∃ (M : Type) (_ : Monoid M) (_ : Finite M), IsAperiodicMonoid M ∧
      ∃ (f : FreeMonoid α →* M) (S : Set M), (f ∘ FreeMonoid.ofList) ⁻¹' S = L :=
  foDefinable_iff_isStarFree.trans isStarFree_iff_exists_isAperiodicMonoid

/-- **`FO[<] = aperiodic`**, syntactic form: over a finite alphabet, a language is first-order
definable if and only if it is regular and its syntactic monoid is aperiodic. -/
theorem foDefinable_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid :
    FODefinable L ↔ L.IsRegular ∧ IsAperiodicMonoid L.SyntacticMonoid :=
  foDefinable_iff_isStarFree.trans isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid

end Cslib.Logic.WordMSO
