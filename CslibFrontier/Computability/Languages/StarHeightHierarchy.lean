/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.StarHeight
public import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regular languages of every star height

Yu [Yu1997, §3.4, Theorem 3.2, p. 77] states that for each `i ≥ 0` there is a regular language
`Rᵢ` over a two-letter alphabet of star height exactly `i`, and on p. 78 gives `Rᵢ` by the
expressions `e₀ = λ` and `eᵢ₊₁ = (a^(2^i) eᵢ b^(2^i) eᵢ)*`. Yu observes that `H(eᵢ) = i` and
refers to the literature for the lower bound. We prove the lower bound for these languages over
any alphabet containing two distinct letters `a ≠ b`.

The lower-bound proof is original (Yu gives none). Write `bal w = |w|_a - |w|_b`. Every word of
`Rᵢ₊₁` has all prefix balances in `[0, 2^(i+1) - 1]`, so for an expression `r` denoting `Rᵢ₊₁`
every word that `r` repeats under a star has balance `0`: otherwise pumping it would leave the
bounded range. Hence `r` still denotes its language when every star is restricted to balanced
words. Induction on `r` then puts every word of `r` of star height `≤ h` into a class `D h C`:
`D 0 C` holds the words of length `≤ C`, and `D (h+1) C` holds the concatenations of at most `C`
words that are each in `D h C` or a product of balanced words of `D h C`. Finally the words
`Wᵢ₊₁(N) = (a^(2^i) Wᵢ(N) b^(2^i) Wᵢ(N))^N` of `Rᵢ₊₁` are not factors of words of `D i C` when
`C < N`: a product of balanced pieces returns to one balance at every piece boundary, and the two
copies of `Wᵢ(N)` in `a^(2^i) Wᵢ(N) b^(2^i) Wᵢ(N)` lie in disjoint balance ranges, so one of them
lies inside a single piece.

## Main definitions

* `Cslib.ForMathlib.RegularExpression.starHeightWitness`: Yu's expressions `eᵢ`.

## Main results

* `Cslib.ForMathlib.RegularExpression.starHeight_starHeightWitness`: `H(eᵢ) = i`.
* `Cslib.Language.IsRegular.starHeight_starHeightWitness`: the language of `eᵢ` has star
  height exactly `i` whenever `a ≠ b`.
* `Cslib.Language.exists_isRegular_starHeight_eq`: Theorem 3.2 over the alphabet `Bool`.
-/

public section

open scoped Computability

namespace Cslib.ForMathlib.RegularExpression

variable {α : Type*}

/-- Yu's expressions for languages of every star height [Yu1997, §3.4, p. 78]:
`e₀ = λ` and `eᵢ₊₁ = (a^(2^i) eᵢ b^(2^i) eᵢ)*`. -/
@[expose] def starHeightWitness (a b : α) : ℕ → RegularExpression α
  | 0 => 1
  | i + 1 => (RegularExpression.char a ^ 2 ^ i * starHeightWitness a b i *
      RegularExpression.char b ^ 2 ^ i * starHeightWitness a b i).star

private theorem starHeight_char_pow (a : α) :
    ∀ n, starHeight (RegularExpression.char a ^ n) = 0
  | 0 => rfl
  | n + 1 => by
    change max (starHeight (RegularExpression.char a ^ n)) 0 = 0
    rw [starHeight_char_pow a n, max_self]

/-- The expression `eᵢ` has star height `i` [Yu1997, §3.4, p. 78]. -/
theorem starHeight_starHeightWitness (a b : α) :
    ∀ i, starHeight (starHeightWitness a b i) = i
  | 0 => rfl
  | i + 1 => by
    change max (max (max (starHeight (RegularExpression.char a ^ 2 ^ i))
      (starHeight (starHeightWitness a b i))) (starHeight (RegularExpression.char b ^ 2 ^ i)))
      (starHeight (starHeightWitness a b i)) + 1 = i + 1
    rw [starHeight_char_pow, starHeight_char_pow, starHeight_starHeightWitness a b i]
    simp only [zero_le, max_eq_right, max_eq_left, max_self]

end Cslib.ForMathlib.RegularExpression

namespace Cslib.Language

open Cslib.ForMathlib.RegularExpression

variable {α : Type*}

private theorem mem_singleton_pow {c : α} {x : List α} :
    ∀ {k : ℕ}, x ∈ ({[c]} : Language α) ^ k ↔ x = List.replicate k c
  | 0 => by rw [pow_zero, Language.mem_one, List.replicate_zero]
  | k + 1 => by
    rw [pow_succ, Language.mem_mul, List.replicate_succ']
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [mem_singleton_pow.mp hu, hv]
    · rintro rfl
      exact ⟨_, mem_singleton_pow.mpr rfl, [c], rfl, rfl⟩

private theorem matches'_starHeightWitness_succ (a b : α) (i : ℕ) :
    (starHeightWitness a b (i + 1)).matches' =
      (({[a]} : Language α) ^ 2 ^ i * (starHeightWitness a b i).matches' *
        ({[b]} : Language α) ^ 2 ^ i * (starHeightWitness a b i).matches')∗ := by
  simp only [starHeightWitness, RegularExpression.matches'_star, RegularExpression.matches'_mul,
    RegularExpression.matches'_pow, RegularExpression.matches'_char]

section Balance

variable [DecidableEq α] (a b : α)

/-- The balance `|w|_a - |w|_b`. -/
private def bal (w : List α) : ℤ := (w.count a : ℤ) - w.count b

private theorem bal_nil : bal a b [] = 0 := by simp [bal]

private theorem bal_append (u v : List α) : bal a b (u ++ v) = bal a b u + bal a b v := by
  simp only [bal, List.count_append]
  push_cast
  ring

private theorem bal_flatten_replicate (u : List α) (k : ℕ) :
    bal a b (List.replicate k u).flatten = k * bal a b u := by
  induction k with
  | zero => simp [bal]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, bal_append, ih]
    push_cast
    ring

variable {a b}

private theorem bal_replicate_left (hab : a ≠ b) (n : ℕ) :
    bal a b (List.replicate n a) = n := by
  simp [bal, List.count_replicate, hab]

private theorem bal_replicate_right (hab : a ≠ b) (n : ℕ) :
    bal a b (List.replicate n b) = -n := by
  simp [bal, List.count_replicate, Ne.symm hab]

variable (a b)

/-- Every prefix of `w` has balance in `[lo, hi]`. -/
private def PrefBounds (lo hi : ℤ) (w : List α) : Prop :=
  ∀ n, lo ≤ bal a b (w.take n) ∧ bal a b (w.take n) ≤ hi

variable {a b}

private theorem PrefBounds.mono {lo hi lo' hi' : ℤ} {w : List α} (h : PrefBounds a b lo hi w)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : PrefBounds a b lo' hi' w := fun n =>
  ⟨hlo.trans (h n).1, (h n).2.trans hhi⟩

private theorem PrefBounds.append {lo hi : ℤ} {x y : List α} (hx : PrefBounds a b lo hi x)
    (hy : PrefBounds a b (lo - bal a b x) (hi - bal a b x) y) :
    PrefBounds a b lo hi (x ++ y) := by
  intro n
  rw [List.take_append, bal_append]
  by_cases hn : n ≤ x.length
  · rw [Nat.sub_eq_zero_of_le hn, List.take_zero, bal_nil, add_zero]
    exact hx n
  · rw [List.take_of_length_le (by omega)]
    have := hy (n - x.length)
    constructor <;> linarith [this.1, this.2]

private theorem prefBounds_replicate_left (hab : a ≠ b) (k : ℕ) :
    PrefBounds a b 0 k (List.replicate k a) := by
  intro n
  rw [List.take_replicate, bal_replicate_left hab]
  constructor <;> simp only [Nat.cast_nonneg, Nat.cast_le, min_le_right]

private theorem prefBounds_replicate_right (hab : a ≠ b) (k : ℕ) :
    PrefBounds a b (-k) 0 (List.replicate k b) := by
  intro n
  rw [List.take_replicate, bal_replicate_right hab]
  constructor
  · simp only [neg_le_neg_iff, Nat.cast_le, min_le_right]
  · simp only [Left.neg_nonpos_iff, Nat.cast_nonneg]

variable (a b)

/-- A balanced word all of whose prefixes have balance in `[0, m]`. -/
private def IsBand (m : ℤ) (w : List α) : Prop :=
  bal a b w = 0 ∧ PrefBounds a b 0 m w

variable {a b}

private theorem isBand_flatten {m : ℤ} (hm : 0 ≤ m) :
    ∀ S : List (List α), (∀ u ∈ S, IsBand a b m u) → IsBand a b m S.flatten
  | [], _ => ⟨bal_nil a b, fun n => by simp only [List.flatten_nil, List.take_nil, bal_nil,
      le_refl, true_and, hm]⟩
  | u :: S, h => by
    obtain ⟨hu0, hu⟩ := h u (by simp)
    obtain ⟨hS0, hS⟩ := isBand_flatten hm S (fun v hv => h v (by simp [hv]))
    refine ⟨by rw [List.flatten_cons, bal_append, hu0, hS0, add_zero], ?_⟩
    rw [List.flatten_cons]
    exact hu.append (by simpa only [hu0, sub_zero] using hS)

private theorem isBand_block (hab : a ≠ b) {k : ℕ} (hk : 1 ≤ k) {u v : List α}
    (hu : IsBand a b (k - 1) u) (hv : IsBand a b (k - 1) v) :
    IsBand a b (2 * k - 1)
      (List.replicate k a ++ u ++ List.replicate k b ++ v) := by
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h0 : bal a b (List.replicate k a ++ u ++ List.replicate k b) = 0 := by
    rw [bal_append, bal_append, bal_replicate_left hab, bal_replicate_right hab, hu.1]
    ring
  refine ⟨by rw [bal_append, h0, hv.1, add_zero], ?_⟩
  refine PrefBounds.append ?_ (hv.2.mono (by rw [h0]; simp) (by rw [h0]; linarith))
  refine PrefBounds.append ?_ ((prefBounds_replicate_right hab k).mono ?_ ?_)
  · refine PrefBounds.append ((prefBounds_replicate_left hab k).mono le_rfl (by linarith)) ?_
    exact hu.2.mono (by rw [bal_replicate_left hab]; linarith)
      (by rw [bal_replicate_left hab]; linarith)
  · rw [bal_append, bal_replicate_left hab, hu.1]; linarith
  · rw [bal_append, bal_replicate_left hab, hu.1]; linarith

/-- Every word of `eᵢ` is balanced with prefix balances in `[0, 2^i - 1]`. -/
private theorem isBand_of_mem_starHeightWitness (hab : a ≠ b) :
    ∀ i, ∀ w ∈ (starHeightWitness a b i).matches', IsBand a b (2 ^ i - 1) w
  | 0, w, hw => by
    have hw' : w = [] := hw
    subst hw'
    exact ⟨bal_nil a b, fun n => by simp [bal_nil]⟩
  | i + 1, w, hw => by
    rw [matches'_starHeightWitness_succ a b, Language.mem_kstar] at hw
    obtain ⟨S, rfl, hS⟩ := hw
    refine isBand_flatten (by have := one_le_pow₀ (n := i + 1) (one_le_two (α := ℤ)); linarith) S ?_
    intro y hy
    obtain ⟨_, h1, v, hv, rfl⟩ := Language.mem_mul.mp (hS y hy)
    obtain ⟨_, h2, z, hz, rfl⟩ := Language.mem_mul.mp h1
    obtain ⟨x, hx, u, hu, rfl⟩ := Language.mem_mul.mp h2
    rw [mem_singleton_pow] at hx hz
    subst hx hz
    have := isBand_block hab (Nat.one_le_two_pow (n := i))
      (isBand_of_mem_starHeightWitness hab i u hu) (isBand_of_mem_starHeightWitness hab i v hv)
    push_cast at this
    rwa [pow_succ, mul_comm]

variable (a b) in
/-- The words `W₀(N) = λ` and `Wᵢ₊₁(N) = (a^(2^i) Wᵢ(N) b^(2^i) Wᵢ(N))^N` of `eᵢ`. -/
private def pumpWord (N : ℕ) : ℕ → List α
  | 0 => []
  | i + 1 => (List.replicate N (List.replicate (2 ^ i) a ++ pumpWord N i ++
      List.replicate (2 ^ i) b ++ pumpWord N i)).flatten

omit [DecidableEq α] in
private theorem pumpWord_mem (N : ℕ) :
    ∀ i, pumpWord a b N i ∈ (starHeightWitness a b i).matches'
  | 0 => rfl
  | i + 1 => by
    rw [matches'_starHeightWitness_succ a b]
    refine Language.join_mem_kstar fun y hy => ?_
    rw [List.eq_of_mem_replicate hy]
    exact Language.append_mem_mul (Language.append_mem_mul (Language.append_mem_mul
      (mem_singleton_pow.mpr rfl) (pumpWord_mem N i)) (mem_singleton_pow.mpr rfl))
      (pumpWord_mem N i)

variable (a b) in
/-- The words all of whose factors have balance of absolute value at most `M`. -/
private def BoundedBal (M : ℕ) : Language α :=
  {w | ∀ x z y : List α, w = x ++ z ++ y → |bal a b z| ≤ M}

private theorem IsBand.boundedBal {m : ℕ} {w : List α} (h : IsBand a b m w) :
    w ∈ BoundedBal a b m := by
  rintro x z y rfl
  have h1 := h.2 x.length
  have h2 := h.2 (x.length + z.length)
  rw [List.append_assoc, List.take_left] at h1
  rw [List.append_assoc, ← List.append_assoc, List.take_left' (by simp), bal_append] at h2
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

variable (a b) in
/-- The language of `r` when every star only repeats balanced words. -/
private def balMatches : RegularExpression α → Language α
  | .zero => 0
  | .epsilon => 1
  | .char c => {[c]}
  | .plus r s => balMatches r + balMatches s
  | .comp r s => balMatches r * balMatches s
  | .star r => (balMatches r ⊓ {w | bal a b w = 0})∗

/-- If all words of `r`, in some context, have bounded factor balances, then the stars of `r` only
repeat balanced words. -/
private theorem matches'_le_balMatches {M : ℕ} :
    ∀ (r : RegularExpression α) (x y : List α),
      (∀ w ∈ r.matches', x ++ w ++ y ∈ BoundedBal a b M) → r.matches' ≤ balMatches a b r
  | .zero, _, _, _ => le_rfl
  | .epsilon, _, _, _ => le_rfl
  | .char _, _, _, _ => le_rfl
  | .plus r s, x, y, h => by
    intro w hw
    rcases (Language.mem_add _ _ _).mp hw with hw | hw
    · exact (Language.mem_add _ _ _).mpr <| Or.inl <| matches'_le_balMatches (M := M) r x y
        (fun v hv => h v ((Language.mem_add _ _ _).mpr (Or.inl hv))) hw
    · exact (Language.mem_add _ _ _).mpr <| Or.inr <| matches'_le_balMatches (M := M) s x y
        (fun v hv => h v ((Language.mem_add _ _ _).mpr (Or.inr hv))) hw
  | .comp r s, x, y, h => by
    rintro _ hw
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
    refine Language.append_mem_mul
      (matches'_le_balMatches (M := M) r x (v ++ y) (fun u' hu' => ?_) hu)
      (matches'_le_balMatches (M := M) s (x ++ u) y (fun v' hv' => ?_) hv)
    · simpa only [List.append_assoc] using h _ (Language.append_mem_mul hu' hv)
    · simpa only [List.append_assoc] using h _ (Language.append_mem_mul hu hv')
  | .star r, x, y, h => by
    intro w hw
    obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
    refine Language.join_mem_kstar fun u hu => ?_
    obtain ⟨S₁, S₂, rfl⟩ := List.append_of_mem hu
    have hctx : ∀ T : List (List α), (∀ t ∈ T, t ∈ r.matches') →
        x ++ S₁.flatten ++ T.flatten ++ (S₂.flatten ++ y) ∈ BoundedBal a b M := by
      intro T hT
      have := h (S₁ ++ T ++ S₂).flatten (Language.join_mem_kstar fun t ht => by
        simp only [List.mem_append] at ht
        rcases ht with (ht | ht) | ht
        · exact hS t (by simp [ht])
        · exact hT t ht
        · exact hS t (by simp [ht]))
      simpa only [List.flatten_append, List.append_assoc] using this
    refine Language.mem_inf.mpr ⟨matches'_le_balMatches (M := M) r (x ++ S₁.flatten)
      (S₂.flatten ++ y)
      (fun u' hu' => by simpa using hctx [u'] (by simpa using hu')) (hS u (by simp)), ?_⟩
    have hb := hctx (List.replicate (M + 1) u) (fun t ht => by
      rw [List.eq_of_mem_replicate ht]; exact hS u (by simp)) _ _ _ rfl
    rw [bal_flatten_replicate, abs_mul] at hb
    change bal a b u = 0
    by_contra hne
    have : (1 : ℤ) ≤ |bal a b u| := Int.one_le_abs hne
    rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((M + 1 : ℕ) : ℤ))] at hb
    push_cast at hb
    nlinarith

variable (a b) in
/-- `D 0 C` holds the words of length at most `C`; `D (h+1) C` holds the concatenations of at
most `C` words, each in `D h C` or a product of balanced words of `D h C`. -/
private def Dec : ℕ → ℕ → Language α
  | 0, C => {w | w.length ≤ C}
  | h + 1, C => {w | ∃ S : List (List α), S.length ≤ C ∧
      (∀ u ∈ S, u ∈ Dec h C ∨ u ∈ (Dec h C ⊓ {v | bal a b v = 0})∗) ∧ w = S.flatten}

private theorem Dec_mono_right {C C' : ℕ} (hC : C ≤ C') : ∀ h, Dec a b h C ≤ Dec a b h C'
  | 0 => fun _ hw => le_trans (show _ ≤ C from hw) hC
  | h + 1 => by
    rintro _ ⟨S, hS, hu, rfl⟩
    refine ⟨S, hS.trans hC, fun u hmem => ?_, rfl⟩
    rcases hu u hmem with hu | hu
    · exact Or.inl (Dec_mono_right hC h hu)
    · obtain ⟨T, rfl, hT⟩ := Language.mem_kstar.mp hu
      refine Or.inr (Language.join_mem_kstar fun t ht => ?_)
      obtain ⟨ht₁, ht₂⟩ := Language.mem_inf.mp (hT t ht)
      exact Language.mem_inf.mpr ⟨Dec_mono_right hC h ht₁, ht₂⟩

private theorem Dec_le_succ {C : ℕ} (hC : 1 ≤ C) (h : ℕ) : Dec a b h C ≤ Dec a b (h + 1) C :=
  fun w hw => ⟨[w], hC, fun u hu => Or.inl (List.eq_of_mem_singleton hu ▸ hw), by simp⟩

private theorem Dec_mono_left {C : ℕ} (hC : 1 ≤ C) {h h' : ℕ} (hh : h ≤ h') :
    Dec a b h C ≤ Dec a b h' C := by
  induction h', hh using Nat.le_induction with
  | base => exact le_rfl
  | succ h' _ ih => exact ih.trans (Dec_le_succ hC h')

private theorem nil_mem_Dec (C : ℕ) : ∀ h, [] ∈ Dec a b h C
  | 0 => Nat.zero_le C
  | _ + 1 => ⟨[], Nat.zero_le C, by simp, rfl⟩

private theorem append_mem_Dec {C : ℕ} : ∀ h {u v : List α}, u ∈ Dec a b h C →
    v ∈ Dec a b h C → u ++ v ∈ Dec a b h (C + C)
  | 0, u, v, hu, hv => by
    change (u ++ v).length ≤ C + C
    rw [List.length_append]
    exact Nat.add_le_add hu hv
  | h + 1, _, _, ⟨S, hS, hSu, rfl⟩, ⟨T, hT, hTu, rfl⟩ => by
    refine ⟨S ++ T, by rw [List.length_append]; omega, fun u hu => ?_, by simp⟩
    have hle := Dec_mono_right (a := a) (b := b) (Nat.le_add_right C C) h
    have key : u ∈ Dec a b h C ∨ u ∈ (Dec a b h C ⊓ {v | bal a b v = 0})∗ := by
      rcases List.mem_append.mp hu with hu | hu
      · exact hSu u hu
      · exact hTu u hu
    rcases key with hu | hu
    · exact Or.inl (hle hu)
    · obtain ⟨T', rfl, hT'⟩ := Language.mem_kstar.mp hu
      refine Or.inr (Language.join_mem_kstar fun t ht => ?_)
      obtain ⟨ht₁, ht₂⟩ := Language.mem_inf.mp (hT' t ht)
      exact Language.mem_inf.mpr ⟨hle ht₁, ht₂⟩

/-- Words of a star-restricted expression of star height at most `h` lie in some `D h C`. -/
private theorem exists_balMatches_le_Dec :
    ∀ (r : RegularExpression α) (h : ℕ), starHeight r ≤ h →
      ∃ C, 1 ≤ C ∧ balMatches a b r ≤ Dec a b h C
  | .zero, _, _ => ⟨1, le_rfl, fun _ hw => absurd hw (Set.notMem_empty _)⟩
  | .epsilon, h, _ => ⟨1, le_rfl, fun _ hw => (Language.mem_one _).mp hw ▸ nil_mem_Dec 1 h⟩
  | .char c, h, _ => ⟨1, le_rfl, fun w hw => by
      rw [show w = [c] from hw]
      exact Dec_mono_left le_rfl (Nat.zero_le h) (show [c].length ≤ 1 from le_rfl)⟩
  | .plus r s, h, hh => by
    have hh' : max (starHeight r) (starHeight s) ≤ h := hh
    obtain ⟨C₁, hC₁, hr⟩ := exists_balMatches_le_Dec r h (le_of_max_le_left hh')
    obtain ⟨C₂, _, hs⟩ := exists_balMatches_le_Dec s h (le_of_max_le_right hh')
    refine ⟨C₁ + C₂, by omega, fun w hw => ?_⟩
    rcases (Language.mem_add _ _ _).mp hw with hw | hw
    · exact Dec_mono_right (Nat.le_add_right _ _) h (hr hw)
    · exact Dec_mono_right (Nat.le_add_left _ _) h (hs hw)
  | .comp r s, h, hh => by
    have hh' : max (starHeight r) (starHeight s) ≤ h := hh
    obtain ⟨C₁, hC₁, hr⟩ := exists_balMatches_le_Dec r h (le_of_max_le_left hh')
    obtain ⟨C₂, _, hs⟩ := exists_balMatches_le_Dec s h (le_of_max_le_right hh')
    refine ⟨(C₁ + C₂) + (C₁ + C₂), by omega, fun w hw => ?_⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Language.mem_mul.mp hw
    exact append_mem_Dec h (Dec_mono_right (Nat.le_add_right _ _) h (hr hu))
      (Dec_mono_right (Nat.le_add_left _ _) h (hs hv))
  | .star r, h, hh => by
    obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by
      have : starHeight r + 1 ≤ h := hh
      omega⟩
    obtain ⟨C, hC, hr⟩ := exists_balMatches_le_Dec r h' (by
      have : starHeight r + 1 ≤ h' + 1 := hh
      omega)
    refine ⟨C, hC, fun w hw => ⟨[w], hC, fun u hu => Or.inr ?_, by simp⟩⟩
    rw [List.eq_of_mem_singleton hu]
    obtain ⟨T, rfl, hT⟩ := Language.mem_kstar.mp hw
    refine Language.join_mem_kstar fun t ht => ?_
    obtain ⟨ht₁, ht₂⟩ := Language.mem_inf.mp (hT t ht)
    exact Language.mem_inf.mpr ⟨hr ht₁, ht₂⟩

/-- In a product of balanced words, a factor `V` none of whose prefix positions has balance `0`
(relative to the start of the product) lies inside a single piece. -/
private theorem exists_infix_of_balanced_pieces :
    ∀ (T : List (List α)), (∀ t ∈ T, bal a b t = 0) → ∀ x V y : List α,
      x ++ V ++ y = T.flatten → (∀ n ≤ V.length, bal a b x + bal a b (V.take n) ≠ 0) →
      ∃ t ∈ T, V <:+: t
  | [], _, x, V, y, hxy, hV => by
    obtain ⟨rfl, rfl, -⟩ : x = [] ∧ V = [] ∧ y = [] := by simpa using hxy
    exact absurd (by simp [bal_nil]) (hV 0 le_rfl)
  | t :: T, hT, x, V, y, hxy, hV => by
    rw [List.flatten_cons, List.append_assoc, List.append_eq_append_iff] at hxy
    rcases hxy with ⟨x', rfl, hx'⟩ | ⟨c, rfl, hc⟩
    · rcases List.append_eq_append_iff.mp hx' with ⟨d, rfl, -⟩ | ⟨d, rfl, -⟩
      · exact ⟨_, List.mem_cons_self, ⟨x, d, by simp⟩⟩
      · refine absurd ?_ (hV x'.length (by simp))
        have := hT _ List.mem_cons_self
        rwa [List.take_left, ← bal_append]
    · obtain ⟨t', ht', hV'⟩ := exists_infix_of_balanced_pieces T
        (fun s hs => hT s (List.mem_cons_of_mem _ hs)) c V y (by simp [hc]) (fun n hn => by
          have := hV n hn
          rwa [bal_append, hT t List.mem_cons_self, zero_add] at this)
      exact ⟨t', List.mem_cons_of_mem _ ht', hV'⟩

omit [DecidableEq α] in
/-- If `Z^N` is a factor of `u₁ ⋯ uₖ` and no `uᵢ` has `Z` as a factor, then `N ≤ k`. -/
private theorem le_length_of_replicate_infix {Z : List α} (hZ : Z ≠ []) :
    ∀ (S : List (List α)) (N : ℕ), (List.replicate N Z).flatten <:+: S.flatten →
      (∀ u ∈ S, ¬ Z <:+: u) → N ≤ S.length
  | _, 0, _, _ => Nat.zero_le _
  | [], N + 1, hinf, _ => by
    have h0 := List.eq_nil_of_infix_nil hinf
    rw [List.replicate_succ, List.flatten_cons, List.append_eq_nil_iff] at h0
    exact absurd h0.1 hZ
  | u :: S, N + 1, ⟨s, t, hst⟩, hS => by
    rw [List.replicate_succ, List.flatten_cons, List.flatten_cons] at hst
    have hst' : (s ++ Z) ++ ((List.replicate N Z).flatten ++ t) = u ++ S.flatten := by
      simpa only [List.append_assoc] using hst
    rcases List.append_eq_append_iff.mp hst' with ⟨d, rfl, -⟩ | ⟨c, -, hc⟩
    · exact absurd ⟨s, d, by simp⟩ (hS _ List.mem_cons_self)
    · have := le_length_of_replicate_infix hZ S N ⟨c, t, by simp [hc]⟩
        (fun v hv => hS v (List.mem_cons_of_mem _ hv))
      simp only [List.length_cons]
      omega

/-- The word `Wₕ₊₁(N)` is not a factor of any word of `D h C` when `C < N`. -/
private theorem not_pumpWord_infix (hab : a ≠ b) {C N : ℕ} (hCN : C < N) :
    ∀ h, ∀ w ∈ Dec a b h C, ¬ pumpWord a b N (h + 1) <:+: w
  | 0, w, hw, hinf => by
    have hlen := hinf.length_le
    have hw' : w.length ≤ C := hw
    simp only [pumpWord, List.length_flatten, List.map_replicate, List.sum_replicate_nat,
      List.length_append, List.length_replicate, List.length_nil] at hlen
    omega
  | h + 1, _, ⟨S, hS, hSu, rfl⟩, hinf => by
    set V := pumpWord a b N (h + 1)
    set k := 2 ^ (h + 1)
    have hV := isBand_of_mem_starHeightWitness hab (h + 1) V (pumpWord_mem N (h + 1))
    have IH := not_pumpWord_infix hab hCN h
    refine absurd (le_length_of_replicate_infix (Z := List.replicate k a ++ V ++
      List.replicate k b ++ V) (by simp [k]) S N hinf fun u hu hZ => ?_) (by omega)
    rcases hSu u hu with hu | hu
    · exact IH u hu ((List.suffix_append _ _).isInfix.trans hZ)
    obtain ⟨T, rfl, hT⟩ := Language.mem_kstar.mp hu
    have hT₁ : ∀ t ∈ T, t ∈ Dec a b h C := fun t ht => (Language.mem_inf.mp (hT t ht)).1
    have hT₂ : ∀ t ∈ T, bal a b t = 0 := fun t ht => (Language.mem_inf.mp (hT t ht)).2
    obtain ⟨x, y, hxy⟩ := hZ
    have hVb : ∀ n, 0 ≤ bal a b (V.take n) ∧ bal a b (V.take n) ≤ k - 1 := by
      have := hV.2; push_cast [k] at this ⊢; exact this
    by_cases hfirst : ∀ n ≤ V.length, bal a b (x ++ List.replicate k a) + bal a b (V.take n) ≠ 0
    · obtain ⟨t, ht, hVt⟩ := exists_infix_of_balanced_pieces T hT₂ _ V
        (List.replicate k b ++ V ++ y) (by rw [← hxy]; simp only [List.append_assoc]) hfirst
      exact IH t (hT₁ t ht) hVt
    simp only [not_forall, not_not] at hfirst
    obtain ⟨n, -, hn⟩ := hfirst
    obtain ⟨t, ht, hVt⟩ := exists_infix_of_balanced_pieces T hT₂
      (x ++ List.replicate k a ++ V ++ List.replicate k b) V y
      (by rw [← hxy]; simp only [List.append_assoc]) (fun n' _ => by
        rw [bal_append, bal_append, hV.1, bal_replicate_right hab]
        have h1 := hVb n
        have h2 := hVb n'
        intro h0
        linarith)
    exact IH t (hT₁ t ht) hVt

end Balance

/-- Yu's language `L(eᵢ)` has star height exactly `i` whenever `a ≠ b` [Yu1997, §3.4, p. 78];
the lower bound is proved in this module (original proof). -/
theorem IsRegular.starHeight_starHeightWitness [Finite α] {a b : α} (hab : a ≠ b) (i : ℕ) :
    IsRegular.starHeight (IsRegular.regex (starHeightWitness a b i)) = i := by
  classical
  refine le_antisymm ((IsRegular.starHeight_le_iff _ i).mpr
    ⟨_, rfl, (Cslib.ForMathlib.RegularExpression.starHeight_starHeightWitness a b i).le⟩)
    (Nat.le_of_not_lt fun hlt => ?_)
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨r, hr, hrj⟩ := (IsRegular.starHeight_le_iff _ j).mp (by omega)
  have hle : r.matches' ≤ balMatches a b r := matches'_le_balMatches (M := 2 ^ (j + 1) - 1)
    r [] [] fun w hw => by
      have hcast : ((2 ^ (j + 1) - 1 : ℕ) : ℤ) = 2 ^ (j + 1) - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]
        push_cast
        rfl
      have := isBand_of_mem_starHeightWitness hab (j + 1) w (hr ▸ hw)
      rw [← hcast] at this
      simpa using this.boundedBal
  obtain ⟨C, -, hC⟩ := exists_balMatches_le_Dec (a := a) (b := b) r j hrj
  exact not_pumpWord_infix hab (Nat.lt_succ_self C) j _
    (hC (hle (hr ▸ pumpWord_mem (C + 1) (j + 1)))) (List.infix_refl _)

/-- Yu [Yu1997, §3.4, Theorem 3.2, p. 77]: for each `i ≥ 0` there is a regular language over a
two-letter alphabet of star height exactly `i`. -/
theorem exists_isRegular_starHeight_eq (i : ℕ) :
    ∃ (L : _root_.Language Bool) (h : L.IsRegular), IsRegular.starHeight h = i :=
  ⟨_, _, IsRegular.starHeight_starHeightWitness (by decide : true ≠ false) i⟩

end Cslib.Language
