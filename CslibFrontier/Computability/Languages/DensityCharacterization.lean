/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Density
public import CslibFrontier.Foundations.Combinatorics.Words.Power
import CslibFrontier.Computability.Languages.RegularLanguage
import CslibFrontier.Foundations.Data.List.CommonPrefix
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Regular languages of polynomial density

A regular language has density `O(nᵏ)` exactly when it is a finite union of languages
`x y₁* z₁ ⋯ y_{k+1}* z_{k+1}` with words `x, yᵢ, zᵢ` [Yu1997, Theorem 3.6, p. 80]. For every `k`
the density of a regular language is `O(nᵏ)` or grows like `n ^ (k + 1)` [Yu1997, Theorem 3.10,
p. 82]: there are `D` and `P > 0` with `(t + 1) ^ (k + 1) ≤ (k + 1)! * ρ(D + P * t)` for all `t`.
As for Theorem 3.11, the lower bound holds along an arithmetic progression of lengths and not at
every large length: the even-length binary words form a regular language whose density is not
`O(nᵏ)` and vanishes at every odd length.

The chapter cites [120] for both theorems and gives no proof; the proofs here are original. A
language `x y₁* z₁ ⋯ y_m* z_m` has at most `(n + 1) ^ (m - 1)` words of length `n`, since each
language `x y* z` has at most one word of each length. Conversely, take a DFA whose density is
polynomially bounded, so that no reachable state from which an accepting state can be reached has
two loops starting with different letters. By induction on the number of such states reachable
from a state `q`, the language accepted from `q` is a finite union of languages
`x y₁* z₁ ⋯ y_m* z_m`. If `q` has a loop `c`, every accepted word is `cᵉ v`, where `v` is a proper
prefix of `c` or leaves `c` after a proper prefix `u` with a letter `b`; the state reached after
`u b` cannot return to `q`. The words `cᵉ u b w` for different `e` are distinct, so a member of the
union with `s + 1` stars yields `D` and `P > 0` with `(t + s).choose s ≤ ρ(D + P * t)` for all
`t`. When the density is `O(nᵏ)` this bounds the number of stars by `k + 1`; otherwise it gives the
lower bound of Theorem 3.10.

## Main definitions

* `Cslib.ForMathlib.Language.starChain`: the language `x y₁* z₁ ⋯ y_m* z_m`.

## Main results

* `Cslib.ForMathlib.Language.density_starChain_le`: `x y₁* z₁ ⋯ y_m* z_m` has at most
  `(n + 1) ^ (m - 1)` words of length `n`.
* `Cslib.ForMathlib.Language.density_iSup_starChain_le`: the "if" part of Theorem 3.6 for any
  finite union, regular by `Cslib.ForMathlib.Language.isRegular_starChain`.
* `Cslib.ForMathlib.Language.IsRegular.exists_density_le_iff`: Theorem 3.6.
* `Cslib.ForMathlib.Language.exists_density_le_and_isRegular_iff`: Theorem 3.6 as a
  characterization among all languages.
* `Cslib.ForMathlib.Language.IsRegular.exists_density_le_or_exists_pow_le`: Theorem 3.10.
* `Cslib.ForMathlib.Language.exists_isRegular_not_density_le_density_odd`: the lower bound of
  Theorem 3.10 holds only along an arithmetic progression.

## References

* [S. Yu, *Regular Languages*][Yu1997]
-/

public section

open scoped Computability Nat

namespace Cslib.ForMathlib

namespace Language

open Cslib.Combinatorics.Words Finset

variable {α : Type*}

/-- The language `x y₁* z₁ ⋯ y_m* z_m` of a word `x` and a list `[(y₁, z₁), …, (y_m, z_m)]` of
pairs of words, the form of the regular expressions in Theorem 3.6 [Yu1997, §3.5, p. 80]. -/
@[expose] def starChain : List α → List (List α × List α) → _root_.Language α
  | x, [] => {x}
  | x, (y, z) :: l => {x} * {y}∗ * starChain z l

private theorem singleton_mul_singleton (u v : List α) :
    ({u} : _root_.Language α) * {v} = {u ++ v} :=
  Set.image2_singleton

private theorem singleton_mul_starChain (u x : List α) (l : List (List α × List α)) :
    {u} * starChain x l = starChain (u ++ x) l := by
  rcases l with _ | ⟨⟨y, z⟩, l⟩
  · exact singleton_mul_singleton u x
  · simp only [starChain, ← mul_assoc, singleton_mul_singleton]

/-- The words of `x y* z ⋯` are `x yᵉ v` with `v` a word of the rest of the chain. -/
theorem mem_starChain_cons {x y z w : List α} {l : List (List α × List α)} :
    w ∈ starChain x ((y, z) :: l) ↔ ∃ e, ∃ v ∈ starChain z l, w = x ++ wordPow y e ++ v := by
  simp only [starChain, _root_.Language.mem_mul, Cslib.Language.mem_kstar_singleton_iff]
  constructor
  · rintro ⟨_, ⟨_, rfl, _, ⟨e, rfl⟩, rfl⟩, v, hv, rfl⟩
    exact ⟨e, v, hv, rfl⟩
  · rintro ⟨e, v, hv, rfl⟩
    exact ⟨_, ⟨x, rfl, _, ⟨e, rfl⟩, rfl⟩, v, hv, rfl⟩

private theorem mem_starChain_append {u x w : List α} {l : List (List α × List α)} :
    w ∈ starChain (u ++ x) l ↔ ∃ v ∈ starChain x l, w = u ++ v := by
  rw [← singleton_mul_starChain, _root_.Language.mem_mul]
  exact ⟨fun ⟨_, ha, v, hv, h⟩ => ⟨v, hv, h ▸ ha ▸ rfl⟩, fun ⟨v, hv, h⟩ => ⟨u, rfl, v, hv, h.symm⟩⟩

private theorem mem_starChain_loop {c u x w : List α} {b : α} {l : List (List α × List α)} :
    w ∈ starChain [] ((c, u ++ b :: x) :: l) ↔
      ∃ e, ∃ v ∈ starChain x l, w = wordPow c e ++ (u ++ b :: v) := by
  rw [mem_starChain_cons]
  constructor
  · rintro ⟨e, _, hv, rfl⟩
    rw [show u ++ b :: x = (u ++ [b]) ++ x by simp] at hv
    obtain ⟨v, hv', rfl⟩ := mem_starChain_append.1 hv
    exact ⟨e, v, hv', by simp⟩
  · rintro ⟨e, v, hv, rfl⟩
    refine ⟨e, (u ++ [b]) ++ v, ?_, by simp⟩
    rw [show u ++ b :: x = (u ++ [b]) ++ x by simp]
    exact mem_starChain_append.2 ⟨v, hv, rfl⟩

/-- Pairs `([], [])` at the end of the list do not change `x y₁* z₁ ⋯ y_m* z_m`. -/
private theorem starChain_append_replicate (x : List α) (l : List (List α × List α)) (r : ℕ) :
    starChain x (l ++ List.replicate r ([], [])) = starChain x l := by
  induction l generalizing x with
  | nil =>
    induction r generalizing x with
    | zero => rfl
    | succ r ih =>
      have h1 : ({[]} : _root_.Language α)∗ = 1 := by
        ext w
        simp [Cslib.Language.mem_kstar_singleton_iff, _root_.Language.mem_one]
      rw [List.nil_append, List.replicate_succ]
      change {x} * {[]}∗ * starChain [] ([] ++ List.replicate r _) = _
      rw [h1, mul_one, ih]
      exact (singleton_mul_singleton x []).trans (by rw [List.append_nil]; rfl)
  | cons p l ih =>
    obtain ⟨y, z⟩ := p
    rw [List.cons_append, starChain, starChain, ih]

private theorem density_singleton_le (x : List α) (n : ℕ) : density {x} n ≤ 1 :=
  (Set.ncard_le_ncard (s := {w | w ∈ ({x} : _root_.Language α) ∧ w.length = n}) (t := {x})
    (fun _ hw => hw.1) (Set.finite_singleton x)).trans (Set.ncard_singleton x).le

/-- The language `x y* z` has at most one word of each length. -/
private theorem subsingleton_starChain_singleton (x y z : List α) (n : ℕ) :
    {w | w ∈ starChain x [(y, z)] ∧ w.length = n}.Subsingleton := by
  rintro _ ⟨h₁, l₁⟩ _ ⟨h₂, l₂⟩
  obtain ⟨e₁, _, rfl, rfl⟩ := mem_starChain_cons.1 h₁
  obtain ⟨e₂, _, rfl, rfl⟩ := mem_starChain_cons.1 h₂
  by_cases hy : y = []
  · subst hy
    simp [wordPow_nil]
  · have hl := l₁.trans l₂.symm
    simp only [List.length_append, wordPow_length] at hl
    have : e₁ = e₂ :=
      Nat.eq_of_mul_eq_mul_right (List.length_pos_iff.2 hy) (by omega)
    rw [this]

private theorem density_starChain_singleton_le (x y z : List α) (n : ℕ) :
    density (starChain x [(y, z)]) n ≤ 1 := by
  rw [density]
  rcases (subsingleton_starChain_singleton x y z n).eq_empty_or_singleton with h | ⟨w, h⟩ <;>
    simp [h]

private theorem setOf_mem_mul_subset (A B : _root_.Language α) (n : ℕ) :
    {w | w ∈ A * B ∧ w.length = n} ⊆ ⋃ i ∈ range (n + 1),
      (fun p : List α × List α => p.1 ++ p.2) ''
        ({u | u ∈ A ∧ u.length = i} ×ˢ {v | v ∈ B ∧ v.length = n - i}) := by
  rintro _ ⟨hw, rfl⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := _root_.Language.mem_mul.1 hw
  refine Set.mem_biUnion (x := u.length) (by simp) ⟨(u, v), ⟨⟨hu, rfl⟩, hv, ?_⟩, rfl⟩
  simp

/-- The density of a concatenation is at most the convolution of the densities, when both
languages have finitely many words of each length. -/
theorem density_mul_le {A B : _root_.Language α}
    (hA : ∀ i, {u | u ∈ A ∧ u.length = i}.Finite) (hB : ∀ i, {v | v ∈ B ∧ v.length = i}.Finite)
    (n : ℕ) : density (A * B) n ≤ ∑ i ∈ range (n + 1), density A i * density B (n - i) := by
  refine (Set.ncard_le_ncard (setOf_mem_mul_subset A B n) (Set.Finite.biUnion
    (Finset.finite_toSet _) fun i _ => ((hA i).prod (hB _)).image _)).trans
    ((Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  exact (Set.ncard_image_le ((hA i).prod (hB _))).trans Set.ncard_prod.le

private theorem starChain_cons_eq (x y z : List α) (l : List (List α × List α)) :
    starChain x ((y, z) :: l) = starChain x [(y, [])] * starChain z l := by
  change {x} * {y}∗ * starChain z l = {x} * {y}∗ * 1 * starChain z l
  rw [mul_one]

/-- A language `x y₁* z₁ ⋯ y_m* z_m` has finitely many words of each length. -/
theorem finite_setOf_mem_starChain (x : List α) (l : List (List α × List α)) (n : ℕ) :
    {w | w ∈ starChain x l ∧ w.length = n}.Finite := by
  induction l generalizing x n with
  | nil => exact (Set.finite_singleton x).subset fun _ hw => hw.1
  | cons p l ih =>
    obtain ⟨y, z⟩ := p
    rw [starChain_cons_eq]
    exact (Set.Finite.biUnion (Finset.finite_toSet _) fun i _ =>
      (((subsingleton_starChain_singleton x y [] i).finite).prod (ih z _)).image _).subset
      (setOf_mem_mul_subset _ _ n)

/-- The density of a finite union is at most the sum of the densities. -/
private theorem density_iSup_le {ι : Type*} [Fintype ι] (L : ι → _root_.Language α)
    (n : ℕ) : density (⨆ i, L i) n ≤ ∑ i, density (L i) n := by
  have : {w | w ∈ ⨆ i, L i ∧ w.length = n} = ⋃ i ∈ (univ : Finset ι),
      {w | w ∈ L i ∧ w.length = n} := by
    ext w
    simp [_root_.Language.mem_iSup]
  rw [density, this]
  exact Finset.set_ncard_biUnion_le _ _

/-- The language `x y₁* z₁ ⋯ y_m* z_m` has at most `(n + 1) ^ (m - 1)` words of length `n`. -/
theorem density_starChain_le (x : List α) (l : List (List α × List α)) (n : ℕ) :
    density (starChain x l) n ≤ (n + 1) ^ (l.length - 1) := by
  induction l generalizing x n with
  | nil => simpa [starChain] using density_singleton_le x n
  | cons p l ih =>
    obtain ⟨y, z⟩ := p
    rcases l with _ | ⟨p', l'⟩
    · simpa using density_starChain_singleton_le x y z n
    rw [starChain_cons_eq]
    refine (density_mul_le (fun i => (subsingleton_starChain_singleton x y [] i).finite)
      (finite_setOf_mem_starChain z _) n).trans ?_
    calc ∑ i ∈ range (n + 1),
          density (starChain x [(y, [])]) i * density (starChain z (p' :: l')) (n - i)
        ≤ ∑ i ∈ range (n + 1), 1 * (n + 1) ^ l'.length := by
          refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul ?_ ?_
          · exact density_starChain_singleton_le x y [] i
          · exact (ih z (n - i)).trans (Nat.pow_le_pow_left (by omega) _)
      _ = (n + 1) ^ ((p' :: l').length + 1 - 1) := by
          simp [pow_succ, mul_comm]

/-- A finite union of languages `x y₁* z₁ ⋯ y_m* z_m` with `m ≤ k + 1` has density `O(nᵏ)`: the
"if" part of Theorem 3.6 [Yu1997, §3.5, p. 80]. -/
theorem density_iSup_starChain_le {ι : Type*} [Fintype ι] (x : ι → List α)
    (l : ι → List (List α × List α)) {k : ℕ} (hl : ∀ i, (l i).length ≤ k + 1) (n : ℕ) :
    density (⨆ i, starChain (x i) (l i)) n ≤ Fintype.card ι * (n + 1) ^ k := by
  refine (density_iSup_le _ n).trans ?_
  rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ =>
    (density_starChain_le _ _ n).trans (Nat.pow_le_pow_right (by omega) (by have := hl i; omega))

/-- Every language `x y₁* z₁ ⋯ y_m* z_m` is regular. -/
theorem isRegular_starChain (x : List α) (l : List (List α × List α)) :
    (starChain x l).IsRegular := by
  induction l generalizing x with
  | nil => exact Cslib.Language.IsRegular.singleton x
  | cons p l ih =>
    exact Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.mul
      (Cslib.Language.IsRegular.singleton _)
      (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.singleton _))) (ih _)

/-- `(t + 1) ^ s ≤ s! * (t + s).choose s`. -/
private theorem pow_le_factorial_mul_choose (t s : ℕ) :
    (t + 1) ^ s ≤ s ! * (t + s).choose s :=
  (Nat.ascFactorial_eq_factorial_mul_choose t s) ▸ Nat.pow_succ_le_ascFactorial (t + 1) s

/-- Hockey-stick identity `Nat.sum_Icc_choose` in the form used for the lower bounds. -/
private theorem sum_range_choose_add (t s : ℕ) :
    ∑ i ∈ range (t + 1), (i + s).choose s = (t + s + 1).choose (s + 1) := by
  rw [← Nat.sum_Icc_choose, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show t + s + 1 - s = t + 1 by omega]
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm]

/-- A lower bound `(t + s).choose s ≤ C * (D + P * t + 1) ^ k` for all `t` forces `s ≤ k`. -/
private theorem not_forall_choose_le {k s : ℕ} (hks : k < s) (C D P : ℕ) :
    ¬∀ t, (t + s).choose s ≤ C * (D + P * t + 1) ^ k := by
  intro h
  set K := s ! * C * (D + P + 1) ^ k
  have h3 : D + P * K + 1 ≤ (D + P + 1) * (K + 1) := by nlinarith
  have h5 : (K + 1) ^ k * (K + 1) ≤ (K + 1) ^ k * K := calc
    (K + 1) ^ k * (K + 1) = (K + 1) ^ (k + 1) := (pow_succ _ _).symm
    _ ≤ (K + 1) ^ s := Nat.pow_le_pow_right (by omega) hks
    _ ≤ s ! * (C * (D + P * K + 1) ^ k) :=
        (pow_le_factorial_mul_choose K s).trans (Nat.mul_le_mul_left _ (h K))
    _ ≤ s ! * (C * ((D + P + 1) * (K + 1)) ^ k) := by gcongr
    _ = (K + 1) ^ k * K := by rw [mul_pow]; ring
  have := Nat.le_of_mul_le_mul_left h5 (by positivity)
  omega

/-- A language `L` has the lower bound of a union member `x y₁* z₁ ⋯ y_{s+1}* z_{s+1}`: there are
`D` and `P > 0` with `(t + s).choose s ≤ ρ_L(D + P * t)` for all `t`. -/
private def ChainGood (L : _root_.Language α) (p : List α × List (List α × List α)) : Prop :=
  ∀ s, p.2.length = s + 1 → ∃ D P, 0 < P ∧ ∀ t, (t + s).choose s ≤ density L (D + P * t)

private theorem density_le_density_of_append_mem [Finite α] {L L' : _root_.Language α}
    (u : List α) (h : ∀ w ∈ L', u ++ w ∈ L) (n : ℕ) :
    density L' n ≤ density L (u.length + n) := by
  rw [density, ← Set.ncard_image_of_injective {w | w ∈ L' ∧ w.length = n} (f := (u ++ ·))
    (fun _ _ h => List.append_cancel_left h)]
  refine Set.ncard_le_ncard ?_ (finite_setOf_mem_length_eq _ _)
  rintro _ ⟨w, ⟨hw, rfl⟩, rfl⟩
  exact ⟨h w hw, by simp⟩

private theorem chainGood_prefix [Finite α] {L L' : _root_.Language α} (u : List α)
    (h : ∀ w ∈ L', u ++ w ∈ L) {p : List α × List (List α × List α)} (hp : ChainGood L' p) :
    ChainGood L (u ++ p.1, p.2) := by
  intro s hs
  obtain ⟨D, P, hP, hb⟩ := hp s hs
  refine ⟨u.length + D, P, hP, fun t => (hb t).trans ?_⟩
  rw [add_assoc]
  exact density_le_density_of_append_mem u h _

private theorem chainGood_single [Finite α] {L : _root_.Language α} {x y z : List α}
    (hy : y ≠ []) (hsub : ∀ w ∈ starChain x [(y, z)], w ∈ L) : ChainGood L (x, [(y, z)]) := by
  intro s hs
  obtain rfl : s = 0 := by simpa using hs
  refine ⟨x.length + z.length, y.length, List.length_pos_iff.2 hy, fun t => ?_⟩
  rw [Nat.choose_zero_right]
  refine (Set.ncard_pos (finite_setOf_mem_length_eq _ _)).2
    ⟨x ++ wordPow y t ++ z, hsub _ (mem_starChain_cons.2 ⟨t, z, rfl, rfl⟩), ?_⟩
  simp [wordPow_length]
  ring

/-- Summing the words `cᵉ u b w` over the exponents `e ∈ s`. -/
private theorem sum_density_le_of_loop [Finite α] {L L' : _root_.Language α} {c u : List α}
    {b : α} (hcb : ∀ r r', u ++ b :: r ≠ c ++ r')
    (h : ∀ e, ∀ w ∈ L', wordPow c e ++ (u ++ b :: w) ∈ L) (s : Finset ℕ) (N : ℕ)
    (hs : ∀ e ∈ s, e * c.length + u.length + 1 ≤ N) :
    ∑ e ∈ s, density L' (N - (e * c.length + u.length + 1)) ≤ density L N := by
  set f : ℕ → Set (List α) := fun e => (fun w => wordPow c e ++ (u ++ b :: w)) ''
    {w | w ∈ L' ∧ w.length = N - (e * c.length + u.length + 1)}
  have hinj : ∀ {e e' : ℕ} {w w' : List α},
      wordPow c e ++ (u ++ b :: w) = wordPow c e' ++ (u ++ b :: w') → e = e' ∧ w = w' :=
    fun hw => wordPow_append_inj (v := u ++ [b]) (fun r r' => by simpa using hcb r r')
      (by simpa only [List.append_assoc, List.singleton_append] using hw)
  have hcard : ∀ e, (f e).ncard = density L' (N - (e * c.length + u.length + 1)) := fun e =>
    Set.ncard_image_of_injective _ fun _ _ hw => (hinj hw).2
  have hdisj : (s : Set ℕ).PairwiseDisjoint f := by
    intro e _ e' _ hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨w, -, rfl⟩ ⟨w', -, hw⟩
    exact hne (hinj hw).1.symm
  have hsub : (⋃ e ∈ (s : Set ℕ), f e) ⊆ {w | w ∈ L ∧ w.length = N} := by
    refine Set.iUnion₂_subset fun e he => ?_
    rintro _ ⟨w, ⟨hw, hl⟩, rfl⟩
    have := hs e he
    refine ⟨h e w hw, ?_⟩
    simp only [List.length_append, wordPow_length, List.length_cons, hl]
    omega
  calc ∑ e ∈ s, density L' (N - (e * c.length + u.length + 1)) = ∑ e ∈ s, (f e).ncard := by
        simp only [hcard]
    _ = (⋃ e ∈ (s : Set ℕ), f e).ncard := by
        rw [(Finset.finite_toSet s).ncard_biUnion (fun e _ => (finite_setOf_mem_length_eq _ _).image
          _) hdisj, finsum_mem_coe_finset]
    _ ≤ density L N := Set.ncard_le_ncard hsub (finite_setOf_mem_length_eq _ _)

/-- A union member reached through a loop `c` gains a star and the matching lower bound. -/
private theorem chainGood_loop [Finite α] {L L' : _root_.Language α} {c u x' : List α} {b : α}
    {l : List (List α × List α)} (hc : c ≠ []) (hcb : ∀ r r', u ++ b :: r ≠ c ++ r')
    (h : ∀ e, ∀ w ∈ L', wordPow c e ++ (u ++ b :: w) ∈ L) (hsub : ∀ w ∈ starChain x' l, w ∈ L')
    (hg : ChainGood L' (x', l)) : ChainGood L ([], (c, u ++ b :: x') :: l) := by
  intro s hs
  rcases s with _ | s
  · obtain rfl : l = [] := List.length_eq_zero_iff.1 (by simpa using hs)
    refine chainGood_single (x := []) (z := u ++ b :: x') hc (fun w hw => ?_) 0 (by simp)
    obtain ⟨e, v, hv, rfl⟩ := mem_starChain_cons.1 hw
    rw [Set.mem_singleton_iff.1 hv]
    exact h e x' (hsub _ rfl)
  obtain ⟨D, P, hP, hb⟩ := hg s (by simpa using hs)
  refine ⟨u.length + 1 + D, P * c.length, Nat.mul_pos hP (List.length_pos_iff.2 hc), fun t => ?_⟩
  have hsum := sum_density_le_of_loop hcb h ((range (t + 1)).image (P * ·))
    (u.length + 1 + D + P * c.length * t) (by
      simp only [Finset.mem_image, Finset.mem_range]
      rintro _ ⟨i, hi, rfl⟩
      have : P * i * c.length ≤ P * c.length * t := by
        rw [mul_right_comm]; exact Nat.mul_le_mul_left _ (by omega)
      omega)
  rw [Finset.sum_image fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hP h] at hsum
  refine le_trans ?_ hsum
  rw [show t + (s + 1) = t + s + 1 by omega, ← sum_range_choose_add, ← Finset.sum_range_reflect]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi : i < t + 1 := Finset.mem_range.1 hi
  have hlen : u.length + 1 + D + P * c.length * t - (P * i * c.length + u.length + 1) =
      D + P * (c.length * (t + 1 - 1 - i)) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hi)
    rw [show i + r + 1 - 1 - i = r by omega, Nat.sub_eq_iff_eq_add (by
      have : P * i * c.length ≤ P * c.length * (i + r) := by
        rw [mul_right_comm]; exact Nat.mul_le_mul_left _ (by omega)
      omega)]
    ring
  rw [hlen]
  refine le_trans ?_ (hb _)
  exact Nat.choose_le_choose _ (by
    have := Nat.le_mul_of_pos_left (t + 1 - 1 - i) (List.length_pos_iff.2 hc); omega)

end Language

namespace DFA

open _root_.Cslib.ForMathlib.Language Cslib.Combinatorics.Words Finset

variable {α σ : Type*} (M : _root_.DFA α σ)

/-- The language accepted from `r` is the union of the members listed in `S`, each with the
lower bound of `ChainGood`. -/
private def Rep (r : σ) (S : List (List α × List (List α × List α))) : Prop :=
  M.acceptsFrom r = ⨆ p ∈ S, starChain p.1 p.2 ∧ ∀ p ∈ S, ChainGood (M.acceptsFrom r) p

/-- Leaving a loop `c` at `q` after the prefix `c.take j` with a letter `b ≠ c[j]` leads to a
state from which `q` cannot be reached. -/
private theorem not_return_of_ne
    (hM : ¬∃ (x z y₁ y₂ : List α) (a b : α), a ≠ b ∧ M.evalFrom (M.eval x) z ∈ M.accept ∧
      M.evalFrom (M.eval x) (a :: y₁) = M.eval x ∧ M.evalFrom (M.eval x) (b :: y₂) = M.eval x)
    {x c z : List α}
    (hz : M.evalFrom (M.eval x) z ∈ M.accept) (hc : M.evalFrom (M.eval x) c = M.eval x)
    {j : ℕ} (hj : j < c.length) {b : α} (hb : b ≠ c[j]) :
    ¬∃ y, M.evalFrom (M.evalFrom (M.eval x) (c.take j ++ [b])) y = M.eval x := by
  rintro ⟨y, hy⟩
  have eval_append' : ∀ u v, M.eval (u ++ v) = M.evalFrom (M.eval u) v := fun _ _ =>
    M.evalFrom_of_append _ _ _
  have hd : c.drop j = c[j] :: c.drop (j + 1) := List.drop_eq_getElem_cons hj
  have hcq : M.evalFrom (M.eval (x ++ c.take j)) (c.drop j) = M.eval x := by
    rw [eval_append', ← M.evalFrom_of_append, List.take_append_drop, hc]
  refine hM ⟨x ++ c.take j, c.drop j ++ z, y ++ c.take j, c.drop (j + 1) ++ c.take j, b, c[j],
    hb, ?_, ?_, ?_⟩
  · rwa [M.evalFrom_of_append, hcq]
  · rw [M.evalFrom_append_singleton] at hy
    rw [eval_append', M.evalFrom_cons, M.evalFrom_of_append, hy]
  · rw [← List.cons_append, ← hd, M.evalFrom_of_append, hcq, eval_append']

private theorem Rep.mem {r : σ} {S : List (List α × List (List α × List α))} (h : Rep M r S)
    {p : List α × List (List α × List α)} (hp : p ∈ S) {w : List α}
    (hw : w ∈ starChain p.1 p.2) : M.evalFrom r w ∈ M.accept := by
  change w ∈ M.acceptsFrom r
  rw [h.1, _root_.Language.mem_iSup]
  exact ⟨p, _root_.Language.mem_iSup.2 ⟨hp, hw⟩⟩

private theorem Rep.exists_mem {r : σ} {S : List (List α × List (List α × List α))}
    (h : Rep M r S) {w : List α} (hw : M.evalFrom r w ∈ M.accept) :
    ∃ p ∈ S, w ∈ starChain p.1 p.2 := by
  change w ∈ M.acceptsFrom r at hw
  rw [h.1, _root_.Language.mem_iSup] at hw
  obtain ⟨p, hp⟩ := hw
  obtain ⟨hp, hw⟩ := _root_.Language.mem_iSup.1 hp
  exact ⟨p, hp, hw⟩

private theorem rep_of_forall {r : σ} {S : List (List α × List (List α × List α))}
    (h₁ : ∀ w, M.evalFrom r w ∈ M.accept → ∃ p ∈ S, w ∈ starChain p.1 p.2)
    (h₂ : ∀ p ∈ S, ∀ w ∈ starChain p.1 p.2, M.evalFrom r w ∈ M.accept)
    (h₃ : ∀ p ∈ S, ChainGood (M.acceptsFrom r) p) : Rep M r S := by
  refine ⟨?_, h₃⟩
  ext w
  simp only [_root_.Language.mem_iSup]
  constructor
  · intro hw
    obtain ⟨p, hp, hw⟩ := h₁ w hw
    exact ⟨p, hp, hw⟩
  · rintro ⟨p, hp, hw⟩
    exact h₂ p hp w hw

open Classical in
/-- A state without a loop: the members of the union start with a letter `b` and continue with
a member for the state reached by `b`. -/
private theorem exists_rep_of_noLoop [Finite α] (q : σ)
    (hT : ∀ b, ∃ S, Rep M (M.step q b) S) : ∃ S, Rep M q S := by
  have := Fintype.ofFinite α
  choose T hT using hT
  refine ⟨(if q ∈ M.accept then [([], [])] else []) ++
    univ.toList.flatMap fun b => (T b).map fun p => ([b] ++ p.1, p.2), rep_of_forall M ?_ ?_ ?_⟩
  · rintro (_ | ⟨b, w⟩) hw
    · exact ⟨([], []), by simpa using hw, rfl⟩
    · obtain ⟨p, hp, hw⟩ := Rep.exists_mem M (hT b) hw
      exact ⟨([b] ++ p.1, p.2), List.mem_append_right _ (List.mem_flatMap.2
        ⟨b, Finset.mem_toList.2 (Finset.mem_univ _), List.mem_map.2 ⟨p, hp, rfl⟩⟩),
        mem_starChain_append.2 ⟨w, hw, rfl⟩⟩
  · intro p hp w hw
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, List.mem_flatMap,
      Finset.mem_toList, Finset.mem_univ, true_and, List.mem_map] at hp
    rcases hp with ⟨hq, rfl⟩ | ⟨b, p, hp, rfl⟩
    · rw [Set.mem_singleton_iff.1 hw]
      exact hq
    · obtain ⟨v, hv, rfl⟩ := mem_starChain_append.1 hw
      exact Rep.mem M (hT b) hp hv
  · intro p hp
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, List.mem_flatMap,
      Finset.mem_toList, Finset.mem_univ, true_and, List.mem_map] at hp
    rcases hp with ⟨-, rfl⟩ | ⟨b, p, hp, rfl⟩
    · intro s hs
      simp at hs
    · exact chainGood_prefix [b] (fun w hw => hw) ((hT b).2 p hp)

open Classical in
/-- The members of the union for a state `q` with a loop `c`. -/
private noncomputable def loopChains [Fintype α] (q : σ) (c : List α)
    (T : List α → List (List α × List (List α × List α))) :
    List (List α × List (List α × List α)) :=
  (List.range c.length).flatMap fun j =>
    (if M.evalFrom q (c.take j) ∈ M.accept then [([], [(c, c.take j)])] else []) ++
    univ.toList.flatMap fun b =>
      if ¬∃ z, M.evalFrom (M.evalFrom q (c.take j ++ [b])) z = q then
        (T (c.take j ++ [b])).map fun p => ([], (c, c.take j ++ b :: p.1) :: p.2)
      else []

private theorem mem_loopChains [Fintype α] {q : σ} {c : List α}
    {T : List α → List (List α × List (List α × List α))}
    {p : List α × List (List α × List α)} :
    p ∈ loopChains M q c T ↔ ∃ j < c.length,
      (M.evalFrom q (c.take j) ∈ M.accept ∧ p = ([], [(c, c.take j)])) ∨
      ∃ b, (¬∃ z, M.evalFrom (M.evalFrom q (c.take j ++ [b])) z = q) ∧
        ∃ p' ∈ T (c.take j ++ [b]), p = ([], (c, c.take j ++ b :: p'.1) :: p'.2) := by
  simp only [loopChains, List.mem_flatMap, List.mem_range, List.mem_append,
    List.mem_ite_nil_right, List.mem_singleton, Finset.mem_toList, Finset.mem_univ, true_and]
  refine exists_congr fun j => and_congr_right fun _ => or_congr_right (exists_congr fun b => ?_)
  simp only [List.mem_map]
  exact and_congr_right fun _ => exists_congr fun p' => and_congr_right fun _ => eq_comm

/-- Leaving the loop `c` with a letter `b` after `c.take j` without a return to `q`: `c.take j b`
is not a prefix of `c` followed by any word. -/
private theorem ne_of_not_return {q : σ} {c : List α} (hc : M.evalFrom q c = q) {j : ℕ}
    (hj : j < c.length) {b : α} (h : ¬∃ z, M.evalFrom (M.evalFrom q (c.take j ++ [b])) z = q) :
    ∀ r r', c.take j ++ b :: r ≠ c ++ r' := by
  intro r r' hr
  have h1 := congrArg (List.take (j + 1)) hr
  rw [List.take_append_of_le_length (l₁ := c) (by omega)] at h1
  have h2 : c.take j ++ [b] = c.take (j + 1) := by
    rw [← h1, List.take_append, List.length_take, min_eq_left hj.le, List.take_take,
      min_eq_right (by omega), show j + 1 - j = 1 by omega]
    rfl
  refine h ⟨c.drop (j + 1), ?_⟩
  rw [h2, ← M.evalFrom_of_append, List.take_append_drop, hc]

/-- A state `q = M.eval x` with an accepting continuation and a loop `c`. -/
private theorem exists_rep_of_loop [Finite α]
    (hM : ¬∃ (x z y₁ y₂ : List α) (a b : α), a ≠ b ∧ M.evalFrom (M.eval x) z ∈ M.accept ∧
      M.evalFrom (M.eval x) (a :: y₁) = M.eval x ∧ M.evalFrom (M.eval x) (b :: y₂) = M.eval x)
    {x c z : List α}
    (hz : M.evalFrom (M.eval x) z ∈ M.accept) (hc0 : c ≠ [])
    (hc : M.evalFrom (M.eval x) c = M.eval x)
    (hT : ∀ y, (¬∃ z, M.evalFrom (M.evalFrom (M.eval x) y) z = M.eval x) →
      ∃ S, Rep M (M.evalFrom (M.eval x) y) S) : ∃ S, Rep M (M.eval x) S := by
  have := Fintype.ofFinite α
  set q := M.eval x
  have hT' : ∀ y, ∃ S, (¬∃ z, M.evalFrom (M.evalFrom q y) z = q) →
      Rep M (M.evalFrom q y) S := fun y => by
    by_cases h : ∃ z, M.evalFrom (M.evalFrom q y) z = q
    · exact ⟨[], fun h' => absurd h h'⟩
    · obtain ⟨S, hS⟩ := hT y h
      exact ⟨S, fun _ => hS⟩
  choose T hT using hT'
  have hpow : ∀ e v, M.evalFrom q (wordPow c e ++ v) = M.evalFrom q v := fun e v => by
    rw [M.evalFrom_of_append, M.evalFrom_of_pow hc (y := wordPow c e)
      (Cslib.Language.mem_kstar_singleton_iff.2 ⟨e, rfl⟩)]
  have hexit : ∀ (u : List α) (b : α) (v : List α),
      M.evalFrom q (u ++ b :: v) = M.evalFrom (M.evalFrom q (u ++ [b])) v := fun u b v => by
    rw [← M.evalFrom_of_append, List.append_assoc, List.singleton_append]
  refine ⟨loopChains M q c T, rep_of_forall M ?_ ?_ ?_⟩
  · intro w hw
    obtain ⟨e, v, rfl, hv⟩ := exists_eq_wordPow_append_not_prefix hc0 w
    rw [hpow] at hw
    rcases Cslib.ForMathlib.List.eq_take_or_eq_take_append_cons_of_not_prefix hv with
      ⟨j, hj, rfl⟩ | ⟨j, hj, b, v', hb, rfl⟩
    · exact ⟨_, (mem_loopChains M).2 ⟨j, hj, .inl ⟨hw, rfl⟩⟩,
        mem_starChain_cons.2 ⟨e, c.take j, rfl, by simp⟩⟩
    · have hn := not_return_of_ne M hM hz hc hj hb
      rw [hexit] at hw
      obtain ⟨p, hp, hw'⟩ := Rep.exists_mem M (hT _ hn) hw
      exact ⟨_, (mem_loopChains M).2 ⟨j, hj, .inr ⟨b, hn, p, hp, rfl⟩⟩,
        mem_starChain_loop.2 ⟨e, v', hw', rfl⟩⟩
  · intro p hp w hw
    obtain ⟨j, hj, ⟨hacc, rfl⟩ | ⟨b, hn, p', hp', rfl⟩⟩ := (mem_loopChains M).1 hp
    · obtain ⟨e, v, hv, rfl⟩ := mem_starChain_cons.1 hw
      rw [Set.mem_singleton_iff.1 hv, List.nil_append, hpow]
      exact hacc
    · obtain ⟨e, v, hv, rfl⟩ := mem_starChain_loop.1 hw
      rw [hpow, hexit]
      exact Rep.mem M (hT _ hn) hp' hv
  · intro p hp
    obtain ⟨j, hj, ⟨hacc, rfl⟩ | ⟨b, hn, p', hp', rfl⟩⟩ := (mem_loopChains M).1 hp
    · refine chainGood_single hc0 fun w hw => ?_
      obtain ⟨e, v, hv, rfl⟩ := mem_starChain_cons.1 hw
      change M.evalFrom q _ ∈ M.accept
      rw [Set.mem_singleton_iff.1 hv, List.nil_append, hpow]
      exact hacc
    · refine chainGood_loop hc0 (ne_of_not_return M hc hj hn) (fun e w hw => ?_)
        (fun w hw => Rep.mem M (hT _ hn) hp' hw) ((hT _ hn).2 p' hp')
      change M.evalFrom q _ ∈ M.accept
      rw [hpow, hexit]
      exact hw

private theorem rep_nil {q : σ} (h : ¬∃ z, M.evalFrom q z ∈ M.accept) : Rep M q [] :=
  rep_of_forall M (fun w hw => absurd ⟨w, hw⟩ h) (by simp) (by simp)

/-- The induction on the number of states that are reachable from `M.eval x` and from which an
accepting state can be reached. -/
private theorem exists_rep [Finite α] [Finite σ]
    (hM : ¬∃ (x z y₁ y₂ : List α) (a b : α), a ≠ b ∧ M.evalFrom (M.eval x) z ∈ M.accept ∧
      M.evalFrom (M.eval x) (a :: y₁) = M.eval x ∧ M.evalFrom (M.eval x) (b :: y₂) = M.eval x)
    (m : ℕ) :
    ∀ x, (liveFrom M (M.eval x)).ncard ≤ m → ∃ S, Rep M (M.eval x) S := by
  induction m with
  | zero =>
    intro x hx
    refine ⟨[], rep_nil M fun ⟨w, hw⟩ => ?_⟩
    have : M.eval x ∈ liveFrom M (M.eval x) := ⟨⟨[], rfl⟩, w, hw⟩
    rw [(Set.ncard_eq_zero (s := liveFrom M (M.eval x)) (Set.toFinite _)).1 (by omega)] at this
    exact this
  | succ m ih =>
    intro x hx
    by_cases hz : ∃ z, M.evalFrom (M.eval x) z ∈ M.accept
    swap
    · exact ⟨[], rep_nil M hz⟩
    have hIH : ∀ y, (¬∃ z, M.evalFrom (M.evalFrom (M.eval x) y) z = M.eval x) →
        ∃ S, Rep M (M.evalFrom (M.eval x) y) S := fun y hy => by
      have he : M.eval (x ++ y) = M.evalFrom (M.eval x) y := M.evalFrom_of_append _ _ _
      rw [← he]
      refine ih _ ?_
      rw [he]
      have := ncard_liveFrom_evalFrom_lt M hz hy
      omega
    obtain ⟨z, hz⟩ := hz
    by_cases hl : ∃ c, c ≠ [] ∧ M.evalFrom (M.eval x) c = M.eval x
    · obtain ⟨c, hc0, hc⟩ := hl
      exact exists_rep_of_loop M hM hz hc0 hc hIH
    · refine exists_rep_of_noLoop M _ fun b => ?_
      have := hIH [b] fun ⟨y, hy⟩ =>
        hl ⟨b :: y, List.cons_ne_nil _ _, by rwa [M.evalFrom_singleton] at hy⟩
      rwa [M.evalFrom_singleton] at this


end DFA

namespace Language

open Finset

variable {α : Type*}

private theorem iSup_mem_eq_iSup_fin (S : List (List α × List (List α × List α))) :
    ⨆ p ∈ S, starChain p.1 p.2 = ⨆ i : Fin S.length, starChain S[i].1 S[i].2 := by
  ext w
  simp only [_root_.Language.mem_iSup]
  constructor
  · rintro ⟨p, hp, hw⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    exact ⟨⟨i, hi⟩, hw⟩
  · rintro ⟨i, hw⟩
    exact ⟨_, List.getElem_mem i.isLt, hw⟩

/-- **Theorem 3.6** [Yu1997, §3.5, p. 80]: a regular language over a finite alphabet has density
`O(nᵏ)` if and only if it is a finite union of languages `x y₁* z₁ ⋯ y_{k+1}* z_{k+1}` with words
`x, yᵢ, zᵢ`. The union is indexed by `Fin N`; member `i` is `starChain (x i) (l i)` with
`l i = [(y₁, z₁), …, (y_{k+1}, z_{k+1})]`. -/
theorem IsRegular.exists_density_le_iff [Finite α] {L : _root_.Language α} (hL : L.IsRegular)
    (k : ℕ) : (∃ C, ∀ n, density L n ≤ C * (n + 1) ^ k) ↔
      ∃ (N : ℕ) (x : Fin N → List α) (l : Fin N → List (List α × List α)),
        (∀ i, (l i).length = k + 1) ∧ L = ⨆ i, starChain (x i) (l i) := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨σ, _, M, rfl⟩ := hL
    obtain ⟨S, hS, hG⟩ := DFA.exists_rep M
      (DFA.not_exists_loops_of_polynomiallyBounded M (PolynomiallyBounded.of_forall_le C k hC))
      _ [] le_rfl
    have hlen : ∀ p ∈ S, p.2.length ≤ k + 1 := fun p hp => by
      by_contra hlt
      obtain ⟨D, P, -, hb⟩ := hG p hp (p.2.length - 1) (by omega)
      exact not_forall_choose_le (by omega : k < p.2.length - 1) C D P
        fun t => (hb t).trans (hC _)
    refine ⟨S.length, fun i => S[i].1,
      fun i => S[i].2 ++ List.replicate (k + 1 - S[i].2.length) ([], []), fun i => ?_, ?_⟩
    · have := hlen _ (List.getElem_mem i.isLt)
      simp only [List.length_append, List.length_replicate, Fin.getElem_fin] at this ⊢
      omega
    · simp only [starChain_append_replicate]
      exact hS.trans (iSup_mem_eq_iSup_fin S)
  · rintro ⟨N, x, l, hl, rfl⟩
    exact ⟨N, fun n => by simpa using density_iSup_starChain_le x l (fun i => (hl i).le) n⟩

/-- **Theorem 3.6** [Yu1997, §3.5, p. 80] as a characterization among all languages over a finite
alphabet: a language is regular with density `O(nᵏ)` if and only if it is a finite union of
languages `x y₁* z₁ ⋯ y_{k+1}* z_{k+1}`. -/
theorem exists_density_le_and_isRegular_iff [Finite α] {L : _root_.Language α} (k : ℕ) :
    ((∃ C, ∀ n, density L n ≤ C * (n + 1) ^ k) ∧ L.IsRegular) ↔
      ∃ (N : ℕ) (x : Fin N → List α) (l : Fin N → List (List α × List α)),
        (∀ i, (l i).length = k + 1) ∧ L = ⨆ i, starChain (x i) (l i) := by
  refine ⟨fun ⟨h, hL⟩ => (IsRegular.exists_density_le_iff hL k).1 h, ?_⟩
  rintro ⟨N, x, l, hl, rfl⟩
  have hreg : (⨆ i, starChain (x i) (l i)).IsRegular := by
    rw [← iSup_univ]
    exact Cslib.Language.IsRegular.iSup fun i _ => isRegular_starChain (x i) (l i)
  exact ⟨(IsRegular.exists_density_le_iff hreg k).2 ⟨N, x, l, hl, rfl⟩, hreg⟩

/-- **Theorem 3.10** [Yu1997, §3.5, p. 82]: for every `k`, the density of a regular language over
a finite alphabet is `O(nᵏ)` or grows like `n ^ (k + 1)` along an arithmetic progression: there are
`D` and `P > 0` with `(t + 1) ^ (k + 1) ≤ (k + 1)! * ρ_L(D + P * t)` for all `t`. The chapter's
`Ω(n^(k+1))` holds only in this sense (`exists_isRegular_not_density_le_density_odd`). -/
theorem IsRegular.exists_density_le_or_exists_pow_le [Finite α] {L : _root_.Language α}
    (hL : L.IsRegular) (k : ℕ) : (∃ C, ∀ n, density L n ≤ C * (n + 1) ^ k) ∨
      ∃ D P, 0 < P ∧ ∀ t, (t + 1) ^ (k + 1) ≤ (k + 1)! * density L (D + P * t) := by
  obtain ⟨σ, _, M, rfl⟩ := hL
  by_cases hM : ∃ (x z y₁ y₂ : List α) (a b : α), a ≠ b ∧ M.evalFrom (M.eval x) z ∈ M.accept ∧
      M.evalFrom (M.eval x) (a :: y₁) = M.eval x ∧ M.evalFrom (M.eval x) (b :: y₂) = M.eval x
  swap
  · obtain ⟨S, hS, hG⟩ := DFA.exists_rep M hM _ [] le_rfl
    by_cases hall : ∀ p ∈ S, p.2.length ≤ k + 1
    · refine .inl ⟨S.length, fun n => ?_⟩
      have h := density_iSup_starChain_le (fun i : Fin S.length => S[i].1) (fun i => S[i].2)
        (fun i => hall _ (List.getElem_mem i.isLt)) n
      rw [Fintype.card_fin, ← iSup_mem_eq_iSup_fin, ← hS] at h
      exact h
    · push Not at hall
      obtain ⟨p, hp, hlt⟩ := hall
      obtain ⟨D, P, hP, hb⟩ := hG p hp (p.2.length - 1) (by omega)
      refine .inr ⟨D, P, hP, fun t => (pow_le_factorial_mul_choose t (k + 1)).trans
        (Nat.mul_le_mul_left _ (le_trans ?_ (hb t)))⟩
      rw [← Nat.choose_symm_add, ← Nat.choose_symm_add]
      exact Nat.choose_le_choose t (by omega)
  · obtain ⟨x, z, y₁, y₂, a, b, hab, hz, h₁, h₂⟩ := hM
    obtain ⟨d, p, hp, hdp⟩ := DFA.exists_two_pow_le_density_accepts M hab hz h₁ h₂
    refine .inr ⟨d + p * (k + 1), p, hp, fun t => ?_⟩
    calc (t + 1) ^ (k + 1) ≤ (k + 1)! * (t + (k + 1)).choose (k + 1) :=
          pow_le_factorial_mul_choose _ _
      _ ≤ (k + 1)! * 2 ^ (t + (k + 1)) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
      _ ≤ (k + 1)! * density M.accepts (d + p * (k + 1) + p * t) := by
          rw [show d + p * (k + 1) + p * t = d + p * (t + (k + 1)) by ring]
          exact Nat.mul_le_mul_left _ (hdp _)

/-- The lower bound of Theorem 3.10 [Yu1997, §3.5, p. 82] cannot hold at every large length: for
every `k`, the even-length binary words form a regular language whose density is not `O(nᵏ)` and
vanishes at every odd length. -/
theorem exists_isRegular_not_density_le_density_odd (k : ℕ) :
    ∃ L : _root_.Language Bool, L.IsRegular ∧ (¬∃ C, ∀ n, density L n ≤ C * (n + 1) ^ k) ∧
      ∀ n, density L (2 * n + 1) = 0 := by
  obtain ⟨L, hL, hnp, hodd⟩ := exists_isRegular_not_polynomiallyBounded_density_odd
  exact ⟨L, hL, fun ⟨C, hC⟩ => hnp (PolynomiallyBounded.of_forall_le C k hC), hodd⟩

end Language

end Cslib.ForMathlib
