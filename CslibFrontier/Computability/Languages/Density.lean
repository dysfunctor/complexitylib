/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.List

/-!
# Densities of regular languages

The density function of a language `L` counts its words of each length,
`ρ_L(n) = |L ∩ Σⁿ|` [Yu1997, §3.5, p. 80]. A language has polynomial density when `ρ_L(n)` is
`O(nᵏ)` for some `k`. For binary words, `Cslib.ForMathlib.Language.IsQSparse` bounds the same
count, taken there as a finset of letter tuples.

The density of a regular language is either polynomially bounded or exponential
[Yu1997, Theorem 3.11, p. 82]: when it is not polynomially bounded there are `d` and `p > 0`
with `2 ^ m ≤ ρ_L(d + p * m)` for all `m`. The exponential lower bound holds along such an
arithmetic progression of lengths but not at every large length: the even-length binary words
form a regular language whose density is not polynomially bounded and vanishes at every odd
length. If the density of the language of a DFA is polynomially bounded, then it is
`O(n ^ (k - 1))`, where `k` is the number of states that are reachable from the start state
and from which an accepting state can be reached [Yu1997, Theorem 3.7, p. 81]. The chapter
allows partial DFAs, whose missing transitions lead to a rejecting sink when completed; the sink
is not counted in `k`, so a `k`-state partial DFA gives the chapter's bound.

The chapter cites [120] for both theorems and gives no proof; the proofs here are original. A
reachable state with an accepting continuation and two loops that start with different letters
`a ≠ b` gives the exponential bound, since the loops `u = (a y₁)(b y₂)` and `v = (b y₂)(a y₁)` have
the same length and generate `2 ^ m` distinct words. Otherwise, at every such state at most one
letter leads back to the state, and an induction on the number `k` of states that are reachable
and can reach an accepting state bounds the density by `C * (n + 1) ^ (k - 1)`.

## Main definitions

* `Cslib.ForMathlib.Language.density`: the number of words of length `n` in a language.

## Main results

* `Cslib.ForMathlib.Language.density_succ`: the density at `n + 1` is the sum over letters `a` of
  the densities at `n` of the left quotients by `a`.
* `Cslib.ForMathlib.Language.density_le_card_pow`, `Cslib.ForMathlib.Language.density_top`:
  `ρ_L(n) ≤ |Σ|ⁿ = ρ_{Σ*}(n)`.
* `Cslib.ForMathlib.DFA.exists_two_pow_le_density_accepts`: two loops starting with different
  letters at a useful state give an exponential density.
* `Cslib.ForMathlib.Language.IsRegular.polynomiallyBounded_density_or_exists_two_pow_le`:
  Theorem 3.11, the polynomial–exponential dichotomy.
* `Cslib.ForMathlib.Language.exists_isRegular_not_polynomiallyBounded_density_odd`: an
  exponential regular density that vanishes at odd lengths.
* `Cslib.ForMathlib.DFA.exists_density_accepts_le_of_polynomiallyBounded`,
  `Cslib.ForMathlib.DFA.exists_density_accepts_le_card_of_polynomiallyBounded`: Theorem 3.7.

## References

* [S. Yu, *Regular Languages*][Yu1997]
-/

public section

namespace Cslib.ForMathlib

namespace Language

variable {α : Type*}

/-- The density function of `L`: the number of words of length `n` in `L`,
`ρ_L(n) = |L ∩ Σⁿ|` [Yu1997, §3.5, p. 80]. Over an infinite alphabet the set may be infinite,
and `Set.ncard` then gives `0`; all results below assume a finite alphabet. -/
@[expose] noncomputable def density (L : _root_.Language α) (n : ℕ) : ℕ :=
  {w | w ∈ L ∧ w.length = n}.ncard

/-- Over a finite alphabet, a language has finitely many words of each length. -/
theorem finite_setOf_mem_length_eq [Finite α] (L : _root_.Language α) (n : ℕ) :
    {w | w ∈ L ∧ w.length = n}.Finite :=
  (List.finite_length_eq α n).subset fun _ hw => hw.2

/-- A language has at most one word of length zero. -/
theorem density_zero_le_one (L : _root_.Language α) : density L 0 ≤ 1 :=
  (Set.ncard_le_ncard (s := {w | w ∈ L ∧ w.length = 0}) (t := {[]})
    (fun _ hw => List.length_eq_zero_iff.1 hw.2)
    (Set.finite_singleton _)).trans (Set.ncard_singleton _).le

/-- The density at `n + 1` is the sum over the letters `a` of the density at `n` of the left
quotient of `L` by `a`. -/
theorem density_succ [Fintype α] (L : _root_.Language α) (n : ℕ) :
    density L (n + 1) = ∑ a, density (L.leftQuotient [a]) n := by
  have hset : {w | w ∈ L ∧ w.length = n + 1} =
      ⋃ a, List.cons a '' {w | w ∈ L.leftQuotient [a] ∧ w.length = n} := by
    ext (_ | ⟨a, w⟩) <;> simp
  rw [density, hset, Set.ncard_iUnion_of_finite, finsum_eq_sum_of_fintype]
  · exact Finset.sum_congr rfl fun a _ => Set.ncard_image_of_injective _ List.cons_injective
  · exact fun a => (finite_setOf_mem_length_eq _ n).image _
  · rintro a b hab
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, -, rfl⟩ ⟨w, -, h⟩
    exact hab (List.cons_eq_cons.1 h).1.symm

/-- The density of a language over `Σ` is at most `|Σ|ⁿ` [Yu1997, §3.5, p. 82]. -/
theorem density_le_card_pow [Fintype α] (L : _root_.Language α) (n : ℕ) :
    density L n ≤ Fintype.card α ^ n := by
  induction n generalizing L with
  | zero => exact density_zero_le_one L
  | succ n ih =>
    rw [density_succ, pow_succ, mul_comm, ← smul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const]
    exact Finset.sum_le_sum fun a _ => ih _

/-- The density of `Σ*` is `|Σ|ⁿ` [Yu1997, §3.5, p. 82]. -/
theorem density_top [Fintype α] (n : ℕ) :
    density (⊤ : _root_.Language α) n = Fintype.card α ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, density, Set.ncard_eq_one]
    exact ⟨[], Set.ext fun w => ⟨fun h => List.length_eq_zero_iff.1 h.2,
      fun h => ⟨Set.mem_univ w, by rw [Set.mem_singleton_iff.1 h]; rfl⟩⟩⟩
  | succ n ih =>
    have h : ∀ a : α, (⊤ : _root_.Language α).leftQuotient [a] = ⊤ := fun _ => rfl
    simp [density_succ, h, ih, pow_succ, mul_comm]

private theorem density_eq_zero_of_forall_notMem {L : _root_.Language α} (h : ∀ w, w ∉ L)
    (n : ℕ) : density L n = 0 := by
  simp [density, h]

end Language

namespace DFA

open _root_.Cslib.ForMathlib.Language

variable {α σ : Type*} (M : _root_.DFA α σ)

/-- A reachable state `q = M.eval x` from which an accepting state can be reached and with two
loops starting with different letters gives an exponential density: there are `d` and `p > 0`
with `2 ^ m ≤ ρ(d + p * m)` for all `m`. -/
theorem exists_two_pow_le_density_accepts [Finite α] {x z y₁ y₂ : List α} {a b : α} (hab : a ≠ b)
    (hz : M.evalFrom (M.eval x) z ∈ M.accept)
    (h₁ : M.evalFrom (M.eval x) (a :: y₁) = M.eval x)
    (h₂ : M.evalFrom (M.eval x) (b :: y₂) = M.eval x) :
    ∃ d p, 0 < p ∧ ∀ m, 2 ^ m ≤ density M.accepts (d + p * m) := by
  set q := M.eval x
  set u := a :: y₁ ++ b :: y₂
  set v := b :: y₂ ++ a :: y₁
  have hu : M.evalFrom q u = q := by rw [DFA.evalFrom_of_append, h₁, h₂]
  have hv : M.evalFrom q v = q := by rw [DFA.evalFrom_of_append, h₂, h₁]
  have hlen : v.length = u.length := by simp [u, v]; omega
  have huv : u ≠ v := fun h => hab (List.cons_eq_cons.1 h).1
  let T : ℕ → Set (List α) := fun m => {w | w.length = u.length * m ∧ M.evalFrom q w = q}
  have hT : ∀ m, (T m).Finite := fun m => (List.finite_length_eq α _).subset fun _ hw => hw.1
  have hcount : ∀ m, 2 ^ m ≤ (T m).ncard := by
    intro m
    induction m with
    | zero => exact (Set.ncard_pos (hT 0)).2 ⟨[], by simp [T]⟩
    | succ m ih =>
      have hsub : (u ++ ·) '' T m ∪ (v ++ ·) '' T m ⊆ T (m + 1) := by
        rintro _ (⟨w, ⟨hw, hq⟩, rfl⟩ | ⟨w, ⟨hw, hq⟩, rfl⟩) <;>
          refine ⟨?_, ?_⟩ <;> simp_all [DFA.evalFrom_of_append, Nat.mul_succ] <;> omega
      have hdisj : Disjoint ((u ++ ·) '' T m) ((v ++ ·) '' T m) := by
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨w, -, rfl⟩ ⟨w', -, h⟩
        exact huv (List.append_inj h hlen).1.symm
      calc 2 ^ (m + 1) ≤ (T m).ncard + (T m).ncard := by rw [pow_succ]; omega
        _ = ((u ++ ·) '' T m ∪ (v ++ ·) '' T m).ncard := by
          rw [Set.ncard_union_eq hdisj ((hT m).image _) ((hT m).image _),
            Set.ncard_image_of_injective _ fun _ _ h => List.append_cancel_left h,
            Set.ncard_image_of_injective _ fun _ _ h => List.append_cancel_left h]
        _ ≤ (T (m + 1)).ncard := Set.ncard_le_ncard hsub (hT _)
  refine ⟨x.length + z.length, u.length, by simp [u], fun m => (hcount m).trans ?_⟩
  rw [← Set.ncard_image_of_injective (T m) (f := fun w => x ++ w ++ z)
    fun w w' h => List.append_cancel_left (List.append_cancel_right h)]
  refine Set.ncard_le_ncard ?_ (finite_setOf_mem_length_eq _ _)
  rintro _ ⟨w, ⟨hw, hq⟩, rfl⟩
  refine ⟨?_, by simp [hw]; ring⟩
  change M.evalFrom M.start (x ++ w ++ z) ∈ M.accept
  rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append]
  change M.evalFrom (M.evalFrom q w) z ∈ M.accept
  rwa [hq]

/-- The states reachable from `q` from which an accepting state can be reached. -/
@[expose] def liveFrom (q : σ) : Set σ :=
  {r | (∃ y, M.evalFrom q y = r) ∧ ∃ z, M.evalFrom r z ∈ M.accept}

/-- The states reachable from `M.evalFrom q y` are reachable from `q`. -/
theorem liveFrom_evalFrom_subset (q : σ) (y : List α) :
    liveFrom M (M.evalFrom q y) ⊆ liveFrom M q := by
  rintro r ⟨⟨y', rfl⟩, hz⟩
  exact ⟨⟨y ++ y', M.evalFrom_of_append _ _ _⟩, hz⟩

/-- Reading `y` from a state `q` with an accepting continuation, to a state from which `q` cannot
be reached, strictly decreases the number of reachable states with an accepting continuation. -/
theorem ncard_liveFrom_evalFrom_lt [Finite σ] {q : σ} (hq : ∃ z, M.evalFrom q z ∈ M.accept)
    {y : List α} (hy : ¬∃ z, M.evalFrom (M.evalFrom q y) z = q) :
    (liveFrom M (M.evalFrom q y)).ncard < (liveFrom M q).ncard :=
  Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (liveFrom_evalFrom_subset M q y)).2
    ⟨q, ⟨⟨[], rfl⟩, hq⟩, fun h => hy h.1⟩) (Set.toFinite _)

/-- The arithmetic step of the polynomial bound. -/
private theorem poly_step (c m n : ℕ) :
    (m + 1) * (c + 1) ^ (m + 1) * (n + 1) ^ m + c * (m * (c + 1) ^ m * (n + 1) ^ (m - 1)) ≤
      (m + 1) * (c + 1) ^ (m + 1) * (n + 1 + 1) ^ m := by
  rcases m with _ | j
  · simp
  · set A := (j + 1 + 1) * (c + 1) ^ (j + 1 + 1)
    have hc : c * ((j + 1) * (c + 1) ^ (j + 1)) ≤ A := by
      simp only [A, pow_succ _ (j + 1)]
      have : c ≤ c + 1 := by omega
      have : j + 1 ≤ j + 1 + 1 := by omega
      calc c * ((j + 1) * (c + 1) ^ (j + 1)) = (j + 1) * ((c + 1) ^ (j + 1) * c) := by ring
        _ ≤ (j + 1 + 1) * ((c + 1) ^ (j + 1) * (c + 1)) := by gcongr
    have hp : (n + 1) ^ (j + 1) + (n + 1) ^ j ≤ (n + 1 + 1) ^ (j + 1) := by
      calc (n + 1) ^ (j + 1) + (n + 1) ^ j = (n + 1 + 1) * (n + 1) ^ j := by ring
        _ ≤ (n + 1 + 1) * (n + 1 + 1) ^ j := by gcongr; omega
        _ = (n + 1 + 1) ^ (j + 1) := by ring
    simp only [Nat.add_sub_cancel]
    calc A * (n + 1) ^ (j + 1) + c * ((j + 1) * (c + 1) ^ (j + 1) * (n + 1) ^ j)
        = A * (n + 1) ^ (j + 1) + c * ((j + 1) * (c + 1) ^ (j + 1)) * (n + 1) ^ j := by ring
      _ ≤ A * (n + 1) ^ (j + 1) + A * (n + 1) ^ j := by gcongr
      _ = A * ((n + 1) ^ (j + 1) + (n + 1) ^ j) := by ring
      _ ≤ A * (n + 1 + 1) ^ (j + 1) := by gcongr

/-- If no reachable state with an accepting continuation has two loops starting with different
letters, the density accepted from a reachable state `M.eval x` is at most
`m * (|Σ| + 1) ^ m * (n + 1) ^ (m - 1)`, where `m` bounds the number of states reachable from
`M.eval x` that can reach an accepting state. -/
private theorem density_acceptsFrom_le [Fintype α] [Finite σ]
    (hM : ¬∃ (x z y₁ y₂ : List α) (a b : α), a ≠ b ∧ M.evalFrom (M.eval x) z ∈ M.accept ∧
      M.evalFrom (M.eval x) (a :: y₁) = M.eval x ∧ M.evalFrom (M.eval x) (b :: y₂) = M.eval x)
    (m : ℕ) : ∀ x, (liveFrom M (M.eval x)).ncard ≤ m → ∀ n,
      density (M.acceptsFrom (M.eval x)) n ≤
        m * (Fintype.card α + 1) ^ m * (n + 1) ^ (m - 1) := by
  induction m with
  | zero =>
    intro x hx n
    have hempty : liveFrom M (M.eval x) = ∅ := (Set.ncard_eq_zero).1 (by omega)
    refine (density_eq_zero_of_forall_notMem (fun w hw => ?_) n).le
    have : M.eval x ∈ liveFrom M (M.eval x) := ⟨⟨[], rfl⟩, w, hw⟩
    simp [hempty] at this
  | succ m ih =>
    intro x hx n
    induction n generalizing x with
    | zero =>
      refine (density_zero_le_one _).trans ?_
      simp only [zero_add, one_pow, mul_one]
      exact Nat.one_le_iff_ne_zero.2 (by positivity)
    | succ n ihn =>
      set q := M.eval x
      by_cases hco : ∃ z, M.evalFrom q z ∈ M.accept
      swap
      · exact (density_eq_zero_of_forall_notMem (fun w hw => hco ⟨w, hw⟩) _).le.trans
          (Nat.zero_le _)
      set c := Fintype.card α
      set X := (m + 1) * (c + 1) ^ (m + 1) * (n + 1) ^ m
      set Y := m * (c + 1) ^ m * (n + 1) ^ (m - 1)
      let R : α → Prop := fun a => ∃ y, M.evalFrom (M.step q a) y = q
      classical
      have hstep : ∀ a, M.step q a = M.eval (x ++ [a]) := fun a =>
        (DFA.eval_append_singleton M x a).symm
      have hterm : ∀ a, density (M.acceptsFrom (M.step q a)) n ≤ (if R a then X else 0) + Y := by
        intro a
        have hsub : liveFrom M (M.step q a) ⊆ liveFrom M q := liveFrom_evalFrom_subset M q [a]
        by_cases hR : R a
        · simp only [hR, ↓reduceIte]
          rw [hstep]
          refine (ihn (x ++ [a]) ?_).trans (Nat.le_add_right _ _)
          exact (Set.ncard_le_ncard (hstep a ▸ hsub) (Set.toFinite _)).trans hx
        · simp only [hR, ↓reduceIte, zero_add]
          rw [hstep]
          refine ih (x ++ [a]) ?_ n
          have hlt : (liveFrom M (M.step q a)).ncard < (liveFrom M q).ncard :=
            ncard_liveFrom_evalFrom_lt M hco (y := [a]) hR
          rw [← hstep]
          omega
      have hcard : (Finset.univ.filter R).card ≤ 1 := by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        obtain ⟨y₁, hy₁⟩ := (Finset.mem_filter.1 ha).2
        obtain ⟨y₂, hy₂⟩ := (Finset.mem_filter.1 hb).2
        by_contra hab
        exact hM ⟨x, hco.choose, y₁, y₂, a, b, hab, hco.choose_spec, hy₁, hy₂⟩
      rw [density_succ]
      calc ∑ a, density ((M.acceptsFrom q).leftQuotient [a]) n
          ≤ ∑ a, ((if R a then X else 0) + Y) := Finset.sum_le_sum fun a _ => hterm a
        _ = (Finset.univ.filter R).card * X + c * Y := by
          rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, Finset.sum_const, Finset.card_univ, smul_eq_mul, smul_eq_mul]
        _ ≤ 1 * X + c * Y := by gcongr
        _ ≤ (m + 1) * (c + 1) ^ (m + 1) * (n + 1 + 1) ^ m := by
          rw [one_mul]; exact poly_step c m n

/-- A polynomially bounded density of a DFA language excludes two loops starting with different
letters at a reachable state from which an accepting state can be reached. -/
theorem not_exists_loops_of_polynomiallyBounded [Finite α]
    (h : PolynomiallyBounded (density M.accepts)) :
    ¬∃ (x z y₁ y₂ : List α) (a b : α), a ≠ b ∧ M.evalFrom (M.eval x) z ∈ M.accept ∧
      M.evalFrom (M.eval x) (a :: y₁) = M.eval x ∧ M.evalFrom (M.eval x) (b :: y₂) = M.eval x := by
  rintro ⟨x, z, y₁, y₂, a, b, hab, hz, h₁, h₂⟩
  obtain ⟨d, p, -, hdp⟩ := exists_two_pow_le_density_accepts M hab hz h₁ h₂
  obtain ⟨m, hm⟩ := h.exists_lt_two_pow_add_mul d p
  exact (hdp m).not_gt hm

/-- **Theorem 3.7** [Yu1997, §3.5, p. 81]: if the density of the language of a DFA is
polynomially bounded, then it is `O(n ^ (k - 1))`, where `k` is the number of states that are
reachable from the start state and from which an accepting state can be reached. For a partial
DFA with `k` states, completed by a rejecting sink, this is the chapter's bound for a `k`-state
DFA. -/
theorem exists_density_accepts_le_of_polynomiallyBounded [Finite α] [Finite σ]
    (h : PolynomiallyBounded (density M.accepts)) :
    ∃ C, ∀ n, density M.accepts n ≤
      C * (n + 1) ^ ({q | (∃ x, M.eval x = q) ∧ ∃ z, M.evalFrom q z ∈ M.accept}.ncard - 1) := by
  have := Fintype.ofFinite α
  set k := {q | (∃ x, M.eval x = q) ∧ ∃ z, M.evalFrom q z ∈ M.accept}.ncard
  exact ⟨k * (Fintype.card α + 1) ^ k, fun n =>
    density_acceptsFrom_le M (not_exists_loops_of_polynomiallyBounded M h) k [] le_rfl n⟩

/-- **Theorem 3.7** [Yu1997, §3.5, p. 81] for a complete DFA with `k` states: a polynomially
bounded density is `O(n ^ (k - 1))`. -/
theorem exists_density_accepts_le_card_of_polynomiallyBounded [Finite α] [Finite σ]
    (h : PolynomiallyBounded (density M.accepts)) :
    ∃ C, ∀ n, density M.accepts n ≤ C * (n + 1) ^ (Nat.card σ - 1) := by
  obtain ⟨C, hC⟩ := exists_density_accepts_le_of_polynomiallyBounded M h
  refine ⟨C, fun n => (hC n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_))⟩
  have := Set.ncard_le_ncard
    (Set.subset_univ {q | (∃ x, M.eval x = q) ∧ ∃ z, M.evalFrom q z ∈ M.accept})
  rw [Set.ncard_univ] at this
  omega

end DFA

namespace Language

variable {α : Type*}

/-- **Theorem 3.11** [Yu1997, §3.5, p. 82]: the density of a regular language over a finite
alphabet is polynomially bounded or exponential. In the exponential case there are `d` and
`p > 0` with `2 ^ m ≤ ρ_L(d + p * m)` for every `m`; the bound need not hold at every large length
(`exists_isRegular_not_polynomiallyBounded_density_odd`). -/
theorem IsRegular.polynomiallyBounded_density_or_exists_two_pow_le [Finite α]
    {L : _root_.Language α} (hL : L.IsRegular) :
    PolynomiallyBounded (density L) ∨ ∃ d p, 0 < p ∧ ∀ m, 2 ^ m ≤ density L (d + p * m) := by
  obtain ⟨σ, _, M, rfl⟩ := hL
  have := Fintype.ofFinite α
  by_cases h : ∃ (x z y₁ y₂ : List α) (a b : α), a ≠ b ∧ M.evalFrom (M.eval x) z ∈ M.accept ∧
      M.evalFrom (M.eval x) (a :: y₁) = M.eval x ∧ M.evalFrom (M.eval x) (b :: y₂) = M.eval x
  · obtain ⟨x, z, y₁, y₂, a, b, hab, hz, h₁, h₂⟩ := h
    exact .inr (DFA.exists_two_pow_le_density_accepts M hab hz h₁ h₂)
  · set k := Nat.card σ
    exact .inl <| PolynomiallyBounded.of_forall_le _ _ fun n =>
      DFA.density_acceptsFrom_le M h k [] (Set.ncard_le_card _) n

/-- The parity automaton: it flips its state on every letter and accepts in its start state. -/
private def parityDFA : _root_.DFA Bool Bool where
  step s _ := !s
  start := false
  accept := {false}

private theorem parityDFA_evalFrom (s : Bool) (w : List Bool) :
    parityDFA.evalFrom s w = if Even w.length then s else !s := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih]
    by_cases hw : Even w.length <;> simp [parityDFA, hw, Nat.even_add_one]

/-- The exponential lower bound of Theorem 3.11 [Yu1997, §3.5, p. 82] holds along an arithmetic
progression of lengths but not at every large length: the even-length binary words form a regular
language whose density is not polynomially bounded and vanishes at every odd length. -/
theorem exists_isRegular_not_polynomiallyBounded_density_odd :
    ∃ L : _root_.Language Bool, L.IsRegular ∧ ¬PolynomiallyBounded (density L) ∧
      ∀ n, density L (2 * n + 1) = 0 := by
  refine ⟨parityDFA.accepts, ⟨Bool, inferInstance, parityDFA, rfl⟩, fun h => ?_, fun n => ?_⟩
  · obtain ⟨d, p, -, hdp⟩ := DFA.exists_two_pow_le_density_accepts parityDFA (x := [])
      (z := []) (y₁ := [false]) (y₂ := [true]) Bool.false_ne_true rfl rfl rfl
    obtain ⟨m, hm⟩ := h.exists_lt_two_pow_add_mul d p
    exact (hdp m).not_gt hm
  · refine (Set.ncard_eq_zero (finite_setOf_mem_length_eq _ _)).2
      (Set.eq_empty_of_forall_notMem fun w ⟨hw, hl⟩ => ?_)
    have hodd : ¬Even w.length := by rw [hl]; exact Nat.not_even_iff_odd.2 (odd_two_mul_add_one n)
    change parityDFA.evalFrom false w ∈ ({false} : Set Bool) at hw
    simp [parityDFA_evalFrom, hodd] at hw

end Language

end Cslib.ForMathlib
