/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.DensityCharacterization
public import CslibFrontier.Computability.Languages.RegularFactors
public import CslibFrontier.Computability.Languages.PrefixFractional
public import Cslib.Computability.Languages.LanguageHom

/-!
# Densities under operations on regular languages

Theorem 3.8 [Yu1997, §3.5, p. 81] lists how the order of the density of regular languages behaves
under operations. Let `L₁` and `L₂` have densities `Θ(nᵏ)` and `Θ(nˡ)`. The prefixes, the infixes
and the suffixes of `L₁` have density `Θ(nᵏ)` (parts (a)–(c)); `L₁ ∪ L₂` has density
`Θ(n^max(k,l))` (d); `L₁ ∩ L₂` has density `O(n^min(k,l))` (e); `L₁ L₂` has density `O(n^(k+l))`
(f); and a morphic image of `L₁` has density `O(nᵏ)` (g). Part (f) is misprinted: `a*` and `b*`
have density `Θ(1)` but `a* b*` has density `n + 1`, so the bound proved here is `O(n^(k+l+1))`.
For part (h), on `(1/m)(L₁) = {x₁ | x₁ ⋯ x_m ∈ L₁, |x₁| = ⋯ = |x_m|}`, only the upper bound
`O(nᵏ)` is proved.

Each `Θ` statement is split into its two halves. For (a)–(c) the upper bound needs regularity and
Theorem 3.6, as in the chapter's proof of (a): the prefixes (suffixes) of `x y₁* z₁ ⋯ y_m* z_m` lie
in a finite union of such languages with at most `m` stars. The lower bound holds at every length
because `L₁` is contained in its prefixes, infixes and suffixes. Parts (d)–(f) hold for all
languages over a finite alphabet, and so does the upper bound in (h); (g) holds for regular `L₁`,
again through Theorem 3.6.

## Main results

* `Cslib.ForMathlib.Language.density_prefixes_of_isRegular`,
  `Cslib.ForMathlib.Language.density_suffixes_of_isRegular`,
  `Cslib.ForMathlib.Language.density_infixes_of_isRegular`: Theorem 3.8 (a)–(c).
* `Cslib.ForMathlib.Language.density_add`: Theorem 3.8 (d).
* `Cslib.ForMathlib.Language.density_inf_le`: Theorem 3.8 (e).
* `Cslib.ForMathlib.Language.density_mul_le_pow`: Theorem 3.8 (f), with the exponent `k + l + 1`;
  `Cslib.ForMathlib.Language.exists_isRegular_density_eq_one_add_one_le_density_mul` shows that
  the printed `O(n^(k+l))` is false.
* `Cslib.ForMathlib.Language.IsRegular.exists_density_image_le`: Theorem 3.8 (g).
* `Cslib.ForMathlib.Language.density_fractionalPart_le`: the upper bound of Theorem 3.8 (h).

## References

* [S. Yu, *Regular Languages*][Yu1997]
-/

public section

open scoped Computability

namespace Cslib.ForMathlib.Language

open Cslib.Combinatorics.Words Finset

variable {α : Type*}

/-! ### Prefixes and suffixes of star chains -/

/-- The chains `(x.drop i, l)`, or `(x.take i, [])` when `take` is set. -/
private def cuts (take : Bool) (x : List α) (l : List (List α × List α)) :
    List (List α × List (List α × List α)) :=
  (List.range (x.length + 1)).map fun i => if take then (x.take i, []) else (x.drop i, l)

private theorem mem_cuts {take : Bool} {x : List α} {l : List (List α × List α)} {i : ℕ}
    (hi : i ≤ x.length) :
    (if take then (x.take i, []) else (x.drop i, l)) ∈ cuts take x l :=
  List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩

private theorem length_le_of_mem_cuts {take : Bool} {x : List α} {l : List (List α × List α)}
    {q : List α × List (List α × List α)} (hq : q ∈ cuts take x l) : q.2.length ≤ l.length := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
  cases take <;> simp

/-- Chains covering the prefixes of the words of `x y₁* z₁ ⋯ y_m* z_m`. -/
private def prefChains : List α → List (List α × List α) → List (List α × List (List α × List α))
  | x, [] => cuts true x []
  | x, (y, z) :: l => cuts true x [] ++ (List.range y.length).map (fun j => (x, [(y, y.take j)])) ++
      (prefChains z l).map fun q => (x, (y, q.1) :: q.2)

/-- Chains covering the suffixes of the words of `x y₁* z₁ ⋯ y_m* z_m`. -/
private def sufChains : List α → List (List α × List α) → List (List α × List (List α × List α))
  | x, [] => cuts false x []
  | x, (y, z) :: l => cuts false x ((y, z) :: l) ++ cuts false y ((y, z) :: l) ++ sufChains z l

private theorem length_le_of_mem_prefChains {x : List α} {l : List (List α × List α)}
    {q : List α × List (List α × List α)} (hq : q ∈ prefChains x l) : q.2.length ≤ l.length := by
  induction l generalizing x q with
  | nil => exact length_le_of_mem_cuts hq
  | cons p l ih =>
    obtain ⟨y, z⟩ := p
    simp only [prefChains, List.mem_append, List.mem_map] at hq
    rcases hq with (hq | ⟨j, -, rfl⟩) | ⟨q', hq', rfl⟩
    · exact (length_le_of_mem_cuts hq).trans (Nat.zero_le _)
    · simp
    · simpa using ih hq'

private theorem length_le_of_mem_sufChains {x : List α} {l : List (List α × List α)}
    {q : List α × List (List α × List α)} (hq : q ∈ sufChains x l) : q.2.length ≤ l.length := by
  induction l generalizing x q with
  | nil => exact length_le_of_mem_cuts hq
  | cons p l ih =>
    obtain ⟨y, z⟩ := p
    simp only [sufChains, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact length_le_of_mem_cuts hq
    · exact length_le_of_mem_cuts hq
    · exact (ih hq).trans (Nat.le_succ _)

private theorem mem_starChain_nil {x w : List α} : w ∈ starChain x [] ↔ w = x := Iff.rfl

private theorem exists_mem_cuts_take {w a : List α} :
    ∃ q ∈ cuts true (w ++ a) [], w ∈ starChain q.1 q.2 :=
  ⟨_, mem_cuts (take := true) (i := w.length) (by simp), by simp [mem_starChain_nil]⟩

private theorem exists_mem_prefChains {x w r : List α} {l : List (List α × List α)}
    (h : w ++ r ∈ starChain x l) : ∃ q ∈ prefChains x l, w ∈ starChain q.1 q.2 := by
  induction l generalizing x w r with
  | nil => exact (mem_starChain_nil.1 h) ▸ exists_mem_cuts_take
  | cons p l ih =>
    obtain ⟨y, z⟩ := p
    obtain ⟨e, v, hv, he⟩ := mem_starChain_cons.1 h
    rw [List.append_assoc, List.append_eq_append_iff] at he
    simp only [prefChains, List.mem_append, List.mem_map, List.mem_range]
    rcases he with ⟨a, rfl, -⟩ | ⟨c, rfl, hc⟩
    · obtain ⟨q, hq, hw⟩ := exists_mem_cuts_take (w := w) (a := a)
      exact ⟨q, .inl (.inl hq), hw⟩
    rcases prefix_wordPow_append_cases hc.symm with ⟨e', j, hj, rfl⟩ | ⟨v', rfl, rfl⟩
    · exact ⟨_, .inl (.inr ⟨j, hj, rfl⟩),
        mem_starChain_cons.2 ⟨e', _, rfl, by simp [List.append_assoc]⟩⟩
    · obtain ⟨q, hq, hw⟩ := ih hv
      exact ⟨_, .inr ⟨q, hq, rfl⟩, mem_starChain_cons.2 ⟨e, _, hw, by simp [List.append_assoc]⟩⟩

private theorem exists_mem_sufChains {x w r : List α} {l : List (List α × List α)}
    (h : r ++ w ∈ starChain x l) : ∃ q ∈ sufChains x l, w ∈ starChain q.1 q.2 := by
  induction l generalizing x w r with
  | nil =>
    obtain rfl := mem_starChain_nil.1 h
    exact ⟨_, mem_cuts (take := false) (i := r.length) (by simp), by simp [mem_starChain_nil]⟩
  | cons p l ih =>
    obtain ⟨y, z⟩ := p
    obtain ⟨e, v, hv, he⟩ := mem_starChain_cons.1 h
    rw [List.append_assoc, List.append_eq_append_iff] at he
    simp only [sufChains, List.mem_append]
    rcases he with ⟨a, rfl, rfl⟩ | ⟨c, rfl, hc⟩
    · refine ⟨_, .inl (.inl (mem_cuts (take := false) (i := r.length) (by simp))), ?_⟩
      exact mem_starChain_cons.2 ⟨e, v, hv, by simp [List.append_assoc]⟩
    rcases suffix_wordPow_append_cases hc.symm with ⟨e', j, hj, rfl⟩ | ⟨v', rfl⟩
    · exact ⟨_, .inl (.inr (mem_cuts (take := false) hj)), mem_starChain_cons.2 ⟨e', v, hv, rfl⟩⟩
    · obtain ⟨q, hq, hw⟩ := ih hv
      exact ⟨q, .inr hq, hw⟩

/-! ### Covers by finitely many star chains -/

/-- `L` lies in a finite union of languages `x y₁* z₁ ⋯ y_j* z_j` with `j ≤ m`. -/
private def Covered (m : ℕ) (L : _root_.Language α) : Prop :=
  ∃ S : List (List α × List (List α × List α)), (∀ p ∈ S, p.2.length ≤ m) ∧
    ∀ w ∈ L, ∃ p ∈ S, w ∈ starChain p.1 p.2

private theorem exists_density_le_of_covered {k : ℕ} {L : _root_.Language α}
    (h : Covered (k + 1) L) : ∃ C, ∀ n, density L n ≤ C * (n + 1) ^ k := by
  obtain ⟨S, hS, hL⟩ := h
  refine ⟨S.length, fun n => ?_⟩
  have hfin : {w | w ∈ ⨆ i : Fin S.length, starChain S[i].1 S[i].2 ∧ w.length = n}.Finite :=
    (Set.finite_iUnion fun i : Fin S.length => finite_setOf_mem_starChain S[i].1 S[i].2 n).subset
      fun w hw => by
        obtain ⟨i, hi⟩ := _root_.Language.mem_iSup.1 hw.1
        exact Set.mem_iUnion.2 ⟨i, hi, hw.2⟩
  refine (Set.ncard_le_ncard (fun w hw => ?_) hfin).trans ?_
  · obtain ⟨p, hp, hwp⟩ := hL w hw.1
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    exact ⟨_root_.Language.mem_iSup.2 ⟨⟨i, hi⟩, hwp⟩, hw.2⟩
  · simpa [density] using density_iSup_starChain_le (fun i : Fin S.length => S[i].1)
      (fun i => S[i].2) (fun i => hS _ (List.getElem_mem i.isLt)) n

private theorem covered_of_density_le [Finite α] {k C : ℕ} {L : _root_.Language α}
    (hL : L.IsRegular) (hC : ∀ n, density L n ≤ C * (n + 1) ^ k) : Covered (k + 1) L := by
  obtain ⟨N, x, l, hl, rfl⟩ := (IsRegular.exists_density_le_iff hL k).1 ⟨C, hC⟩
  refine ⟨(List.finRange N).map fun i => (x i, l i), ?_, fun w hw => ?_⟩
  · simp only [List.mem_map, List.mem_finRange, true_and]
    rintro _ ⟨i, rfl⟩
    exact (hl i).le
  · obtain ⟨i, hi⟩ := _root_.Language.mem_iSup.1 hw
    exact ⟨(x i, l i), List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, hi⟩

private theorem Covered.prefixes {m : ℕ} {L : _root_.Language α} (h : Covered m L) :
    Covered m (prefixes L) := by
  obtain ⟨S, hS, hL⟩ := h
  refine ⟨S.flatMap fun p => prefChains p.1 p.2, fun q hq => ?_, fun w hw => ?_⟩
  · obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
    exact (length_le_of_mem_prefChains hq).trans (hS p hp)
  · obtain ⟨r, hr⟩ := mem_prefixes.1 hw
    obtain ⟨p, hp, hwr⟩ := hL _ hr
    obtain ⟨q, hq, hwq⟩ := exists_mem_prefChains hwr
    exact ⟨q, List.mem_flatMap.2 ⟨p, hp, hq⟩, hwq⟩

private theorem Covered.suffixes {m : ℕ} {L : _root_.Language α} (h : Covered m L) :
    Covered m (suffixes L) := by
  obtain ⟨S, hS, hL⟩ := h
  refine ⟨S.flatMap fun p => sufChains p.1 p.2, fun q hq => ?_, fun w hw => ?_⟩
  · obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
    exact (length_le_of_mem_sufChains hq).trans (hS p hp)
  · obtain ⟨r, hr⟩ := mem_suffixes.1 hw
    obtain ⟨p, hp, hwr⟩ := hL _ hr
    obtain ⟨q, hq, hwq⟩ := exists_mem_sufChains hwr
    exact ⟨q, List.mem_flatMap.2 ⟨p, hp, hq⟩, hwq⟩

/-! ### Theorem 3.8 (a)–(c) -/

/-- Over a finite alphabet, a language has at most the density of any language containing it. -/
theorem density_mono [Finite α] {A B : _root_.Language α} (h : A ≤ B) (n : ℕ) :
    density A n ≤ density B n :=
  Set.ncard_le_ncard (fun _ hw => ⟨h hw.1, hw.2⟩) (finite_setOf_mem_length_eq B n)

/-- **Theorem 3.8 (a)** [Yu1997, §3.5, p. 81]: the prefixes of a regular language of density
`O(nᵏ)` have density `O(nᵏ)`, and at least the density of the language at every length. -/
theorem density_prefixes_of_isRegular [Finite α] {k C : ℕ} {L : _root_.Language α}
    (hL : L.IsRegular) (hC : ∀ n, density L n ≤ C * (n + 1) ^ k) :
    (∃ C', ∀ n, density (prefixes L) n ≤ C' * (n + 1) ^ k) ∧
      ∀ n, density L n ≤ density (prefixes L) n :=
  ⟨exists_density_le_of_covered (covered_of_density_le hL hC).prefixes,
    density_mono fun w (hw : w ∈ L) => mem_prefixes.2 ⟨[], by simpa using hw⟩⟩

/-- **Theorem 3.8 (c)** [Yu1997, §3.5, p. 81]: the suffixes of a regular language of density
`O(nᵏ)` have density `O(nᵏ)`, and at least the density of the language at every length. -/
theorem density_suffixes_of_isRegular [Finite α] {k C : ℕ} {L : _root_.Language α}
    (hL : L.IsRegular) (hC : ∀ n, density L n ≤ C * (n + 1) ^ k) :
    (∃ C', ∀ n, density (suffixes L) n ≤ C' * (n + 1) ^ k) ∧
      ∀ n, density L n ≤ density (suffixes L) n :=
  ⟨exists_density_le_of_covered (covered_of_density_le hL hC).suffixes,
    density_mono fun _ hw => mem_suffixes.2 ⟨[], hw⟩⟩

/-- **Theorem 3.8 (b)** [Yu1997, §3.5, p. 81]: the infixes of a regular language of density
`O(nᵏ)` have density `O(nᵏ)`, and at least the density of the language at every length. -/
theorem density_infixes_of_isRegular [Finite α] {k C : ℕ} {L : _root_.Language α}
    (hL : L.IsRegular) (hC : ∀ n, density L n ≤ C * (n + 1) ^ k) :
    (∃ C', ∀ n, density (infixes L) n ≤ C' * (n + 1) ^ k) ∧
      ∀ n, density L n ≤ density (infixes L) n :=
  ⟨exists_density_le_of_covered (covered_of_density_le hL hC).prefixes.suffixes,
    density_mono fun w (hw : w ∈ L) => mem_infixes.2 ⟨[], [], by simpa using hw⟩⟩

/-! ### Theorem 3.8 (d)–(g) -/

/-- **Theorem 3.8 (d)** [Yu1997, §3.5, p. 81]: the density of a union is at most the sum of the
densities and, over a finite alphabet, at least each of them. -/
theorem density_add [Finite α] (A B : _root_.Language α) (n : ℕ) :
    density (A + B) n ≤ density A n + density B n ∧
      max (density A n) (density B n) ≤ density (A + B) n := by
  refine ⟨(Set.ncard_le_ncard (fun w hw => ?_) ((finite_setOf_mem_length_eq A n).union
    (finite_setOf_mem_length_eq B n))).trans (Set.ncard_union_le _ _),
    max_le (density_mono (fun w hw => ?_) n) (density_mono (fun w hw => ?_) n)⟩
  · rcases (_root_.Language.mem_add _ _ _).1 hw.1 with h | h
    exacts [.inl ⟨h, hw.2⟩, .inr ⟨h, hw.2⟩]
  · exact (_root_.Language.mem_add _ _ _).2 (.inl hw)
  · exact (_root_.Language.mem_add _ _ _).2 (.inr hw)

/-- **Theorem 3.8 (e)** [Yu1997, §3.5, p. 81]: over a finite alphabet, the density of an
intersection is at most each of the densities. -/
theorem density_inf_le [Finite α] (A B : _root_.Language α) (n : ℕ) :
    density (A ⊓ B) n ≤ min (density A n) (density B n) :=
  le_min (density_mono inf_le_left n) (density_mono inf_le_right n)

/-- **Theorem 3.8 (f), corrected** [Yu1997, §3.5, p. 81]: over a finite alphabet, the
concatenation of languages of densities `O(nᵏ)` and `O(nˡ)` has density `O(n^(k+l+1))`. The
chapter prints `O(n^(k+l))`, which is false by
`exists_isRegular_density_eq_one_add_one_le_density_mul`. -/
theorem density_mul_le_pow [Finite α] {A B : _root_.Language α} {k l C D : ℕ}
    (hA : ∀ n, density A n ≤ C * (n + 1) ^ k) (hB : ∀ n, density B n ≤ D * (n + 1) ^ l)
    (n : ℕ) : density (A * B) n ≤ C * D * (n + 1) ^ (k + l + 1) := by
  refine (density_mul_le (finite_setOf_mem_length_eq A) (finite_setOf_mem_length_eq B) n).trans ?_
  calc ∑ i ∈ range (n + 1), density A i * density B (n - i)
      ≤ ∑ _i ∈ range (n + 1), C * (n + 1) ^ k * (D * (n + 1) ^ l) :=
        Finset.sum_le_sum fun i hi => Nat.mul_le_mul
          ((hA i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            (by have := Finset.mem_range.1 hi; omega) _)))
          ((hB _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
    _ = C * D * (n + 1) ^ (k + l + 1) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

/-- The language `b*` has exactly one word of each length. -/
private theorem density_starChain_single (b : Bool) (n : ℕ) :
    density (starChain [] [([b], [])]) n = 1 := by
  refine le_antisymm (by simpa using density_starChain_le [] [([b], [])] n)
    ((Set.ncard_pos (finite_setOf_mem_length_eq _ n)).2 ⟨List.replicate n b, ?_, by simp⟩)
  exact mem_starChain_cons.2 ⟨n, [], rfl, by simp [wordPow]⟩

/-- The exponent `k + l + 1` in Theorem 3.8 (f) cannot be lowered to the printed `k + l`: the
regular languages `a*` and `b*` have density `1 = (n+1)⁰` at every length, but `a* b*` has `n + 1`
words of each length `n`. -/
theorem exists_isRegular_density_eq_one_add_one_le_density_mul :
    ∃ A B : _root_.Language Bool, A.IsRegular ∧ B.IsRegular ∧ (∀ n, density A n = 1) ∧
      (∀ n, density B n = 1) ∧ ∀ n, n + 1 ≤ density (A * B) n := by
  refine ⟨starChain [] [([true], [])], starChain [] [([false], [])], isRegular_starChain _ _,
    isRegular_starChain _ _, density_starChain_single true, density_starChain_single false,
    fun n => ?_⟩
  let f : ℕ → List Bool := fun i => List.replicate i true ++ List.replicate (n - i) false
  have hf : Set.InjOn f (range (n + 1) : Set ℕ) := fun i _ j _ h => by
    simpa [f, List.count_replicate] using congrArg (List.count true) h
  calc n + 1 = (f '' (range (n + 1) : Set ℕ)).ncard := by
        rw [hf.ncard_image, Set.ncard_coe_finset, card_range]
    _ ≤ _ := Set.ncard_le_ncard ?_ (finite_setOf_mem_length_eq _ n)
  rintro _ ⟨i, hi, rfl⟩
  have hi : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
  refine ⟨_root_.Language.mem_mul.2 ⟨_, mem_starChain_cons.2 ⟨i, [], rfl, ?_⟩, _,
    mem_starChain_cons.2 ⟨n - i, [], rfl, ?_⟩, rfl⟩, by simp [f]; omega⟩ <;> simp [wordPow]

/-- **Theorem 3.8 (h), upper bound** [Yu1997, §3.5, p. 81]: over a finite alphabet, if `L` has
density `O(nᵏ)`, then so has `(1/m)(L) = {x₁ | x₁ ⋯ xₘ ∈ L, |x₁| = ⋯ = |xₘ|}` for `m ≥ 1`. -/
theorem density_fractionalPart_le [Finite α] {L : _root_.Language α} {C k m : ℕ}
    (hL : ∀ n, density L n ≤ C * (n + 1) ^ k) (hm : 1 ≤ m) (n : ℕ) :
    density (fractionalPart 1 m L) n ≤ C * m ^ k * (n + 1) ^ k := by
  have hsub : {w | w ∈ fractionalPart 1 m L ∧ w.length = n} ⊆
      (fun w => w.take n) '' {w | w ∈ L ∧ w.length = m * n} := by
    rintro w ⟨hw, rfl⟩
    obtain ⟨l, hl, x, hx, hwx⟩ := mem_fractionalPart.1 hw
    refine ⟨w ++ x, ⟨hwx, ?_⟩, by simp⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [List.length_append, hx, hl]
    simp only [Nat.add_sub_cancel, one_mul]
    ring
  calc density _ n ≤ _ := Set.ncard_le_ncard hsub ((finite_setOf_mem_length_eq L _).image _)
    _ ≤ density L (m * n) := Set.ncard_image_le (finite_setOf_mem_length_eq L _)
    _ ≤ C * (m * n + 1) ^ k := hL _
    _ ≤ C * (m * (n + 1)) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
    _ = C * m ^ k * (n + 1) ^ k := by rw [mul_pow, mul_assoc]

/-- The image of `x y₁* z₁ ⋯ y_m* z_m` under a morphism is a language of the same form. -/
private theorem image_starChain {β : Type*} (f : _root_.Language.Hom α β) (x : List α)
    (l : List (List α × List α)) :
    (starChain x l).image f = starChain (f x) (l.map fun p => (f p.1, f p.2)) := by
  induction l generalizing x with
  | nil => exact _root_.Language.image_singleton _ x
  | cons p l ih =>
    simp only [starChain, List.map_cons, _root_.Language.image_mul, _root_.Language.image_kstar,
      _root_.Language.image_singleton, ih]

/-- **Theorem 3.8 (g)** [Yu1997, §3.5, p. 81]: the image of a regular language of density
`O(nᵏ)` under a morphism has density `O(nᵏ)`. -/
theorem IsRegular.exists_density_image_le [Finite α] {β : Type*} {k C : ℕ}
    {L : _root_.Language α} (hL : L.IsRegular) (hC : ∀ n, density L n ≤ C * (n + 1) ^ k)
    (f : _root_.Language.Hom α β) : ∃ C', ∀ n, density (L.image f) n ≤ C' * (n + 1) ^ k := by
  obtain ⟨N, x, l, hl, rfl⟩ := (IsRegular.exists_density_le_iff hL k).1 ⟨C, hC⟩
  refine ⟨Fintype.card (Fin N), fun n => ?_⟩
  rw [_root_.Language.image_iSup]
  simp only [image_starChain]
  exact density_iSup_starChain_le _ _ (fun i => by simp [hl i]) n

end Cslib.ForMathlib.Language
