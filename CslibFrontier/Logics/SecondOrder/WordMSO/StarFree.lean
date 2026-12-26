/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.StarFree
public import CslibFrontier.Logics.SecondOrder.WordMSO.FirstOrder
import CslibFrontier.Foundations.Data.List.Extract
import CslibFrontier.Logics.SecondOrder.WordMSO.Separation

/-!
# Star-free languages are first-order definable

Every star-free language is first-order definable over words (in `FO[<]` with letter predicates).
This is the direction star-free ⇒ FO of [Libkin, Theorem 7.26][Libkin2004], which is due to
McNaughton and Papert [McNaughtonPapert1971]. The translation `starFreeSentence` follows the proof
there, by structural induction: `∅` becomes `⊥`, union disjunction, complement negation, and a
concatenation `e · f` guesses the last position `x` of the `e`-factor and relativizes the
quantifiers of the two translations to the positions up to `x` and after `x`.

Nested concatenations relativize to nested windows, so the translation keeps two optional bounds
`lo < x ≤ hi`, given by bound variables, where a missing bound means the start or the end of the
word. A concatenation whose `e`-factor is empty has no last position `x`; it adds the disjunct for
`f` alone exactly when `e` matches the empty word (`StarFreeExpression.matchEpsilon`). Libkin's
proof sketch quantifies over a split point `x` only, which leaves this case implicit.

With `not_foDefinable_even` this gives [Libkin, Corollary 7.27][Libkin2004]: even length is
regular but not star-free (over a one-letter alphabet, `(aa)*`), over any nonempty alphabet.

The converse, FO ⇒ star-free, holds over a finite alphabet [Libkin, Theorem 7.26][Libkin2004]:
it is `FODefinable.isStarFree` in the module `WordMSO.McNaughtonPapert`, which combines both
directions into `foDefinable_iff_isStarFree`. It fails over an infinite alphabet, where `{ε}` is
first-order definable but not star-free (`exists_foDefinable_not_isStarFree`). This is an
elementary remark outside the finite-alphabet setting of the cited sources, not a result taken from
them. For the connections between automata, logical definability and circuit complexity, Libkin
refers to Straubing's book [Straubing1994].

## Main definitions

* `Cslib.Logic.WordMSO.starFreeSentence`: the first-order sentence of a star-free expression.

## Main results

* `Cslib.Logic.WordMSO.isFO_starFreeSentence`: the translation is first-order.
* `Cslib.Logic.WordMSO.starFreeSentence_language`: it defines the language of the expression.
* `Cslib.Language.IsStarFree.foDefinable`: star-free languages are first-order definable.
* `Cslib.Language.IsStarFree.exists_sentence`: a star-free language is the language of a Mathlib
  first-order sentence over the word vocabulary.
* `Cslib.Logic.WordMSO.not_isStarFree_even`, `Cslib.Logic.WordMSO.exists_isRegular_not_isStarFree`:
  even length is regular but not star-free.
* `Cslib.Logic.WordMSO.foDefinable_one`: `{ε}` is first-order definable.
* `Cslib.Logic.WordMSO.exists_foDefinable_not_isStarFree`: over an infinite alphabet, some
  first-order definable language is not star-free.

## References

* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004]
* [R. McNaughton and S. Papert, *Counter-Free Automata*][McNaughtonPapert1971]
* [H. Straubing, *Finite Automata, Formal Logic, and Circuit Complexity*][Straubing1994]
-/

public section

universe u

namespace Cslib.Logic.WordMSO

open Cslib.Language

variable {α : Type u}

/-! ### Windows -/

/-- `lo < x`, where the bound `none` is the start of the word (no constraint). -/
private def afterLo {m n : ℕ} (lo : Option (Fin m)) (x : Fin m) : Formula α m n :=
  match lo with
  | none => .top
  | some l => .lt l x

/-- `x ≤ hi`, where the bound `none` is the end of the word (no constraint). -/
private def upToHi {m n : ℕ} (hi : Option (Fin m)) (x : Fin m) : Formula α m n :=
  match hi with
  | none => .top
  | some h => .not (.lt h x)

/-- `x` lies in the window strictly after `lo` and at most `hi`. -/
private def inWindow {m n : ℕ} (lo hi : Option (Fin m)) (x : Fin m) : Formula α m n :=
  .and (afterLo lo x) (upToHi hi x)

/-- A window bound under one more bound variable. -/
private def liftBound {m : ℕ} (b : Option (Fin m)) : Option (Fin (m + 1)) :=
  b.map Fin.castSucc

/-- The formula expressing that the factor of the word in the window `(lo, hi]` belongs to the
language of `e`. -/
private def window : {m n : ℕ} → StarFreeExpression α → Option (Fin m) → Option (Fin m) →
    Formula α m n
  | _, _, .zero, _, _ => .falsum
  | m, _, .char a, lo, hi =>
    .ex (.and (inWindow (liftBound lo) (liftBound hi) (Fin.last m))
      (.and (.letter a (Fin.last m))
        (.all (.imp
          (inWindow (liftBound (liftBound lo)) (liftBound (liftBound hi)) (Fin.last (m + 1)))
          (.eq (Fin.last (m + 1)) (Fin.castSucc (Fin.last m)))))))
  | _, _, .plus e f, lo, hi => .or (window e lo hi) (window f lo hi)
  | _, _, .compl e, lo, hi => .not (window e lo hi)
  | m, _, .comp e f, lo, hi =>
    .or (if e.matchEpsilon then window f lo hi else .falsum)
      (.ex (.and (inWindow (liftBound lo) (liftBound hi) (Fin.last m))
        (.and (window e (liftBound lo) (some (Fin.last m)))
          (window f (some (Fin.last m)) (liftBound hi)))))

private theorem isFO_inWindow {m n : ℕ} (lo hi : Option (Fin m)) (x : Fin m) :
    (inWindow lo hi x : Formula α m n).IsFO := by
  cases lo <;> cases hi <;> simp [inWindow, afterLo, upToHi]

private theorem isFO_window : ∀ (e : StarFreeExpression α) {m n : ℕ} (lo hi : Option (Fin m)),
    (window e lo hi : Formula α m n).IsFO
  | .zero, _, _, _, _ => Formula.isFO_falsum
  | .char a, _, _, lo, hi => by simp [window, isFO_inWindow]
  | .plus e f, _, _, lo, hi => Formula.isFO_or.2 ⟨isFO_window e lo hi, isFO_window f lo hi⟩
  | .compl e, _, _, lo, hi => Formula.isFO_not.2 (isFO_window e lo hi)
  | .comp e f, _, _, lo, hi => by
    cases h : e.matchEpsilon <;> simp [window, h, isFO_inWindow, isFO_window e, isFO_window f]

variable {ℓ : ℕ}

/-- The first position of the window with lower bound `lo`. -/
private def lowerCut {m : ℕ} (v : Fin m → Fin ℓ) : Option (Fin m) → ℕ
  | none => 0
  | some l => v l + 1

/-- One past the last position of the window with upper bound `hi`. -/
private def upperCut {m : ℕ} (v : Fin m → Fin ℓ) : Option (Fin m) → ℕ
  | none => ℓ
  | some h => v h + 1

private theorem upperCut_le {m : ℕ} (v : Fin m → Fin ℓ) : ∀ b : Option (Fin m), upperCut v b ≤ ℓ
  | none => le_rfl
  | some h => (v h).isLt

private theorem lowerCut_liftBound {m : ℕ} (v : Fin m → Fin ℓ) (p : Fin ℓ) (b : Option (Fin m)) :
    lowerCut (Fin.snoc v p) (liftBound b) = lowerCut v b := by
  cases b <;> simp [liftBound, lowerCut]

private theorem upperCut_liftBound {m : ℕ} (v : Fin m → Fin ℓ) (p : Fin ℓ) (b : Option (Fin m)) :
    upperCut (Fin.snoc v p) (liftBound b) = upperCut v b := by
  cases b <;> simp [liftBound, upperCut]

private theorem realize_inWindow (w : Fin ℓ → α) {m n : ℕ} (lo hi : Option (Fin m)) (x : Fin m)
    (v : Fin m → Fin ℓ) (V : Fin n → Set (Fin ℓ)) :
    (inWindow lo hi x : Formula α m n).Realize w v V ↔
      lowerCut v lo ≤ v x ∧ (v x : ℕ) < upperCut v hi := by
  cases lo <;> cases hi <;> simp [inWindow, afterLo, upToHi, lowerCut, upperCut]

/-! ### Factors of a word -/

/-- A factor of `u` lies in `L * M` iff either `L` matches the empty word and the whole factor lies
in `M`, or the factor splits after some position `p` in the window into a nonempty `L`-factor and
an `M`-factor. -/
private theorem extract_mem_mul {L M : _root_.Language α} (u : List α) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ u.length) :
    u.extract i j ∈ L * M ↔ ([] ∈ L ∧ u.extract i j ∈ M) ∨
      ∃ p : Fin u.length, (i ≤ p ∧ (p : ℕ) < j) ∧
        u.extract i (p + 1) ∈ L ∧ u.extract (p + 1) j ∈ M := by
  rw [Language.mem_mul]
  refine ⟨fun ⟨x, hx, y, hy, hxy⟩ => ?_, fun h => h.elim (fun ⟨hL, hM⟩ => ⟨[], hL, _, hM, rfl⟩)
    fun ⟨p, ⟨hip, hpj⟩, hL, hM⟩ => ⟨_, hL, _, hM, u.extract_append_extract (by omega) (by omega)⟩⟩
  cases x with
  | nil => exact .inl ⟨hx, hxy ▸ hy⟩
  | cons a xs =>
    have hlen := congrArg List.length hxy
    simp only [List.length_append, List.length_cons, List.extract_eq_take_drop,
      List.length_take, List.length_drop] at hlen
    rw [← u.extract_append_extract (a := i) (b := i + xs.length + 1) (by omega) (by omega)] at hxy
    obtain ⟨h1, h2⟩ := List.append_inj hxy (by
      simp only [List.length_cons, List.extract_eq_take_drop, List.length_take, List.length_drop]
      omega)
    exact .inr ⟨⟨i + xs.length, by omega⟩,
      ⟨Nat.le_add_right _ _, show i + xs.length < j by omega⟩, h1 ▸ hx, h2 ▸ hy⟩

/-- A factor of `u` is the one-letter word `a` iff the window has exactly one position, and `u`
has the letter `a` there. -/
private theorem extract_eq_singleton (u : List α) (a : α) {i j : ℕ} (hj : j ≤ u.length) :
    u.extract i j = [a] ↔ ∃ p : Fin u.length, (i ≤ p ∧ (p : ℕ) < j) ∧ u[p] = a ∧
      ∀ q : Fin u.length, i ≤ q ∧ (q : ℕ) < j → q = p := by
  constructor
  · intro h
    have hlen := congrArg List.length h
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop,
      List.length_singleton] at hlen
    obtain rfl : j = i + 1 := by omega
    rw [List.extract_eq_singleton (List.getElem?_eq_getElem (by omega)), List.singleton_inj] at h
    exact ⟨⟨i, by omega⟩, ⟨le_rfl, Nat.lt_succ_self i⟩, h,
      fun q hq => Fin.ext (show (q : ℕ) = i by omega)⟩
  · rintro ⟨⟨p, hp⟩, ⟨hip, hpj⟩, hpa, huniq⟩
    have hip' : i ≤ p := hip
    have hpj' : p < j := hpj
    obtain rfl : j = i + 1 := by_contra fun hne =>
      absurd (congrArg Fin.val ((huniq ⟨i, by omega⟩ ⟨le_rfl, show i < j by omega⟩).trans
        (huniq ⟨i + 1, by omega⟩ ⟨Nat.le_succ i, show i + 1 < j by omega⟩).symm)) (by simp)
    obtain rfl : p = i := Nat.eq_of_le_of_lt_succ hip' hpj'
    exact List.extract_eq_singleton (List.getElem?_eq_some_iff.mpr ⟨hp, hpa⟩)

/-- The window formula of `e` holds iff the factor of the word in the window belongs to the
language of `e`. -/
private theorem realize_window (u : List α) : ∀ (e : StarFreeExpression α) {m n : ℕ}
    (lo hi : Option (Fin m)) (v : Fin m → Fin u.length) (V : Fin n → Set (Fin u.length)),
    lowerCut v lo ≤ upperCut v hi →
    ((window e lo hi : Formula α m n).Realize (fun i : Fin u.length => u[i]) v V ↔
      u.extract (lowerCut v lo) (upperCut v hi) ∈ e.matches')
  | .zero, _, _, _, _, _, _, _ => by simp [window]
  | .char a, _, _, lo, hi, v, _, _ => by
    simp only [window, Formula.realize_ex, Formula.realize_and, realize_inWindow,
      Formula.realize_letter, Formula.realize_all, Formula.realize_imp, Formula.realize_eq,
      Fin.snoc_last, Fin.snoc_castSucc, lowerCut_liftBound, upperCut_liftBound,
      StarFreeExpression.matches'_char]
    exact (extract_eq_singleton u a (upperCut_le v hi)).symm
  | .plus e f, _, _, lo, hi, v, V, h => by
    simp only [window, Formula.realize_or, StarFreeExpression.matches'_plus, Language.mem_add,
      realize_window u e lo hi v V h, realize_window u f lo hi v V h]
  | .compl e, _, _, lo, hi, v, V, h => by
    simp only [window, Formula.realize_not, StarFreeExpression.matches'_compl,
      realize_window u e lo hi v V h]
    exact Iff.rfl
  | .comp e f, _, _, lo, hi, v, V, h => by
    rw [StarFreeExpression.matches'_comp, extract_mem_mul u h (upperCut_le v hi)]
    simp only [window, Formula.realize_or, Formula.realize_ex, Formula.realize_and,
      realize_inWindow, Fin.snoc_last, lowerCut_liftBound, upperCut_liftBound]
    refine or_congr ?_ (exists_congr fun p => and_congr_right fun ⟨hip, hpj⟩ => and_congr ?_ ?_)
    · rw [← StarFreeExpression.matchEpsilon_iff e]
      cases e.matchEpsilon
      · simp
      · simpa only [↓reduceIte, true_and] using realize_window u f lo hi v V h
    · rw [realize_window u e _ _ _ V (by simpa [lowerCut_liftBound, upperCut] using by omega),
        lowerCut_liftBound, upperCut, Fin.snoc_last]
    · rw [realize_window u f _ _ _ V (by simpa [lowerCut, upperCut_liftBound] using by omega),
        lowerCut, Fin.snoc_last, upperCut_liftBound]

/-! ### The translation -/

/-- The first-order sentence defining the language of a star-free expression, following
[Libkin, Theorem 7.26][Libkin2004]. -/
def starFreeSentence (e : StarFreeExpression α) : Sentence α := window e none none

/-- The translation of a star-free expression is first-order. -/
theorem isFO_starFreeSentence (e : StarFreeExpression α) : (starFreeSentence e).IsFO :=
  isFO_window e none none

/-- The translation of a star-free expression defines its language. -/
theorem starFreeSentence_language (e : StarFreeExpression α) :
    (starFreeSentence e).language = e.matches' := by
  ext u
  exact (realize_window u e none none Fin.elim0 Fin.elim0 (Nat.zero_le _)).trans
    (by simp [lowerCut, upperCut])

end Cslib.Logic.WordMSO

namespace Cslib.Language.IsStarFree

open Cslib.Logic.WordMSO

variable {α : Type u}

/-- **Star-free languages are first-order definable** (McNaughton–Papert), the direction
star-free ⇒ FO of [Libkin, Theorem 7.26][Libkin2004]. The alphabet may be infinite. -/
theorem foDefinable {L : _root_.Language α} (h : IsStarFree L) : FODefinable L :=
  let ⟨e, he⟩ := h
  ⟨starFreeSentence e, isFO_starFreeSentence e, (starFreeSentence_language e).trans he⟩

/-- A star-free language is the language of a Mathlib first-order sentence over the word
vocabulary. -/
theorem exists_sentence {L : _root_.Language α} (h : IsStarFree L) :
    ∃ φ : (wordLanguage α).Sentence, WordFO.language φ = L :=
  foDefinable_iff_exists_sentence.1 h.foDefinable

end Cslib.Language.IsStarFree

namespace Cslib.Logic.WordMSO

open Cslib.Language

variable {α : Type u}

/-- **Even length is not star-free**, over any nonempty alphabet: it is not first-order definable.
Over a one-letter alphabet this is `(aa)*` [Libkin, Corollary 7.27][Libkin2004]. -/
theorem not_isStarFree_even [Nonempty α] : ¬ IsStarFree {w : List α | Even w.length} :=
  fun h => not_foDefinable_even h.foDefinable

/-- **Some regular language is not star-free** [Libkin, Corollary 7.27][Libkin2004]: even length,
over any nonempty alphabet. -/
theorem exists_isRegular_not_isStarFree [Nonempty α] :
    ∃ L : _root_.Language α, L.IsRegular ∧ ¬ IsStarFree L :=
  ⟨_, definable_even.isRegular, not_isStarFree_even⟩

/-- `{ε}` is first-order definable, by `¬ ∃ x, ⊤`. -/
theorem foDefinable_one : FODefinable (1 : _root_.Language α) := by
  refine ⟨.not (.ex .top), by simp, ?_⟩
  ext w
  change (Formula.not (Formula.ex Formula.top) : Sentence α).Realize
    (fun i : Fin w.length => w[i]) Fin.elim0 Fin.elim0 ↔ _
  simpa only [Formula.realize_not, Formula.realize_ex, Formula.realize_top, exists_const_iff,
    and_true, not_nonempty_iff, Fin.isEmpty_iff, List.length_eq_zero_iff] using
    (Language.mem_one w).symm

/-- Over an infinite alphabet, some first-order definable language, `{ε}`, is not star-free, so the
direction FO ⇒ star-free of [Libkin, Theorem 7.26][Libkin2004] needs a finite alphabet. This is an
elementary remark (`Cslib.Language.not_isStarFree_one`). -/
theorem exists_foDefinable_not_isStarFree [Infinite α] :
    ∃ L : _root_.Language α, FODefinable L ∧ ¬ IsStarFree L :=
  ⟨1, foDefinable_one, not_isStarFree_one⟩

end Cslib.Logic.WordMSO
