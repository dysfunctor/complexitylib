/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Closure
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Binary arithmetic forced by exact-one triples

Each bit is a predicate on the view of one vertex. A real relaxation assigns
a value to each predicate. Exact-one rows encode half adders so that the
decoded word still satisfies the sum identity at fractional solutions.

## Main definitions

* `Force` bounds the number of local triples needed for a linear identity.
* `read` decodes a word from the values of its bit predicates.

## Main results

* `read_balance` lifts an arbitrary local flow equation to an identity
  over the reals with an integer linear form for the quotient.
  The number of rows is linear in the word width times the number of summands.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {B : Type} {legal : (Fin 3 → B) → Prop} {zeros : (B → ℝ) → Prop}
    {n m : ℕ} {P Q : (B → ℝ) → Prop}

/-- A budget of legal ternary equations entailing a fact about real
assignments with the specified zero indicators. -/
@[expose] public def Forces (legal : (Fin 3 → B) → Prop) (zeros : (B → ℝ) → Prop)
    (n : ℕ) (P : (B → ℝ) → Prop) :=
  ∃ F : Finset (Fin 3 → B), #F ≤ n ∧ (∀ t ∈ F, legal t) ∧
    ∀ a : B → ℝ, zeros a → (∀ t ∈ F, a (t 0) + a (t 1) + a (t 2) = 1) → P a

public theorem Forces.imp (h : Forces legal zeros n P) (le : n ≤ m)
    (imp : ∀ a, zeros a → P a → Q a) : Forces legal zeros m Q := by
  obtain ⟨F, hF, hv, hp⟩ := h
  exact ⟨F, hF.trans le, hv, fun a hz ha => imp a hz (hp a hz ha)⟩

open scoped Classical in
public theorem Forces.pair (h : Forces legal zeros n P) (k : Forces legal zeros m Q) :
    Forces legal zeros (n + m) (fun a => P a ∧ Q a) := by
  obtain ⟨F, hF, hv, hp⟩ := h
  obtain ⟨G, hG, hw, hq⟩ := k
  exact ⟨F ∪ G, (card_union_le _ _).trans (Nat.add_le_add hF hG),
    fun s hs => (mem_union.mp hs).elim (hv s) (hw s), fun a hz ha =>
    ⟨hp a hz (fun s hs => ha s (mem_union_left _ hs)),
      hq a hz (fun s hs => ha s (mem_union_right _ hs))⟩⟩

end Cslib.Logic.PL.CoupledFlow

namespace Cslib.Logic.PL.CoupledFlow.Binary

open Finset

variable {Ω : Type}

/-- Real values of local indicator columns. -/
public abbrev Val (Ω : Type) := (Ω → Prop) → ℝ

open scoped Classical in
/-- At most n triples of predicates, each one-hot on the admissible views,
force P for any real assignment satisfying the row equations with false fixed to zero. -/
public abbrev Force (S : Set Ω) :=
  Forces (fun t : Fin 3 → Ω → Prop => ∀ w ∈ S, (decide (t 0 w)).toNat +
    (decide (t 1 w)).toNat + (decide (t 2 w)).toNat = 1)
    (fun a => a (fun _ => False) = 0)

/-- Weighted value of the low n bits of a natural-valued local observation. -/
@[expose] public noncomputable def read (n : ℕ) (x : Ω → ℕ) (a : Val Ω) : ℝ :=
  match n with
  | 0 => 0
  | k + 1 => a (fun w => x w % 2 = 1) + 2 * read k (fun w => x w / 2) a

variable {S : Set Ω}

open scoped Classical in
private noncomputable def bit (p : Prop) := (decide p).toNat

private theorem clause (p q r : Ω → Prop)
    (h : ∀ w ∈ S, bit (p w) + bit (q w) + bit (r w) = 1) :
    Force S 1 (fun a => a p + a q + a r = 1) := by
  let t (i : Fin 3) := if i = 0 then p else if i = 1 then q else r
  exact ⟨{t}, by simp, fun t' ht => mem_singleton.mp ht ▸ h,
    fun a _ ha => ha t (mem_singleton_self t)⟩

private theorem split_sum (p q r : Ω → Prop)
    (h : ∀ w ∈ S, bit (p w) + bit (q w) = bit (r w)) :
    Force S 2 (fun a => a p + a q = a r) := by
  let z w := ¬ r w
  have inv (w : Ω) : bit (r w) + bit (z w) = 1 := by
    by_cases hw : r w <;> simp [bit, z, hw]
  have first := clause p q z (S := S) (fun w hw => by rw [h w hw, inv])
  have last := clause r (fun _ => False) z (S := S) (fun w _ => by
    rw [show bit False = 0 by simp [bit], add_zero, inv])
  refine (first.pair last).imp le_rfl ?_
  rintro a hz ⟨h₁, h₂⟩
  linarith

private theorem agree (p q : Ω → Prop) (h : ∀ w ∈ S, bit (p w) = bit (q w)) :
    Force S 2 (fun a => a p = a q) := by
  refine (split_sum p (fun _ => False) q (S := S) ?_).imp le_rfl ?_
  · intro w hw
    rw [show bit False = 0 by simp [bit], add_zero, h w hw]
  · intro a hz he
    rwa [hz, add_zero] at he

private def parity (x y : Ω → Prop) (w : Ω) : Prop := ¬ (x w ↔ y w)

/-- Split the inputs into left-only, right-only and common parts.
The parity is the disjoint sum of the first two parts. -/
private theorem half (S : Set Ω) (x y : Ω → Prop) :
    Force S 6 (fun a => a x + a y = a (parity x y) + 2 * a (fun w => x w ∧ y w)) := by
  let l w := x w ∧ ¬ y w
  let r w := ¬ x w ∧ y w
  let b w := x w ∧ y w
  have h₁ := split_sum l b x (S := S) (by
    intro w _
    by_cases hx : x w <;> by_cases hy : y w <;> simp [bit, l, b, hx, hy])
  have h₂ := split_sum r b y (S := S) (by
    intro w _
    by_cases hx : x w <;> by_cases hy : y w <;> simp [bit, r, b, hx, hy])
  have h₃ := split_sum l r (parity x y) (S := S) (by
    intro w _
    by_cases hx : x w <;> by_cases hy : y w <;> simp [bit, l, r, parity, hx, hy])
  refine ((h₁.pair h₂).pair h₃).imp le_rfl ?_
  rintro a _ ⟨⟨ha, hb⟩, hc⟩
  rw [← ha, ← hb, ← hc]
  change a l + a b + (a r + a b) = a l + a r + 2 * a b
  linarith

private theorem bit_le (p : Prop) : bit p ≤ 1 := by
  by_cases hp : p <;> simp [bit, hp]

private theorem parity_val (x y : Ω → Prop) (w : Ω) :
    bit (parity x y w) + 2 * bit (x w ∧ y w) = bit (x w) + bit (y w) := by
  by_cases hx : x w <;> by_cases hy : y w <;> simp [bit, parity, hx, hy]

/-- Cascade two half adders. Their carry predicates are disjoint. -/
private theorem full (x y c z t : Ω → Prop)
    (h : ∀ w ∈ S, bit (x w) + bit (y w) + bit (c w) = bit (z w) + 2 * bit (t w)) :
    Force S 16 (fun a => a x + a y + a c = a z + 2 * a t) := by
  have spec (w) (hw : w ∈ S) :
      bit (parity (parity x y) c w) = bit (z w) ∧
      bit (x w ∧ y w) + bit (parity x y w ∧ c w) = bit (t w) := by
    have := parity_val x y w
    have := parity_val (parity x y) c w
    have := h w hw
    have := bit_le (z w)
    have := bit_le (parity (parity x y) c w)
    omega
  have h₁ := agree (parity (parity x y) c) z (S := S) fun w hw => (spec w hw).1
  have h₂ := split_sum (fun w => x w ∧ y w) (fun w => parity x y w ∧ c w) t (S := S)
    fun w hw => (spec w hw).2
  refine (((half S x y).pair (half S (parity x y) c)).pair (h₁.pair h₂)).imp le_rfl ?_
  rintro a _ ⟨⟨ha, hb⟩, hc, hd⟩
  linarith

private theorem low_bit (n : ℕ) : bit (n % 2 = 1) = n % 2 := by
  by_cases he : n % 2 = 1
  · simp [bit, he]
  · simp [bit, show n % 2 = 0 by omega]

/-- Process the low bit and pass one carry predicate to the high bits. -/
private theorem read_carry (n : ℕ) (x y z : Ω → ℕ) (c : Ω → Prop)
    (hz : ∀ w ∈ S, z w < 2 ^ n) (h : ∀ w ∈ S, x w + y w + bit (c w) = z w) :
    Force S (16 * n + 2) (fun a => read n x a + read n y a + a c = read n z a) := by
  induction n generalizing x y z c with
  | zero =>
    refine (agree c (fun _ => False) (S := S) ?_).imp (by decide) ?_
    · intro w hw
      have := hz w hw
      have := h w hw
      rw [show bit False = 0 by simp [bit]]
      omega
    · intro a ha he
      simp only [read, he, ha, add_zero]
  | succ n ih =>
    let t w := 2 ≤ x w % 2 + y w % 2 + bit (c w)
    have et (w) : bit (t w) = if 2 ≤ x w % 2 + y w % 2 + bit (c w) then 1 else 0 := by
      unfold t
      split <;> simp_all only [bit, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false]
    have first := full (fun w => x w % 2 = 1) (fun w => y w % 2 = 1) c
      (fun w => z w % 2 = 1) t (S := S) (by
        intro w hw
        have := h w hw
        have := bit_le (c w)
        rw [low_bit, low_bit, low_bit, et]
        split <;> omega)
    have next := ih (fun w => x w / 2) (fun w => y w / 2) (fun w => z w / 2) t
      (by
        intro w hw
        have hh := hz w hw
        rw [pow_succ] at hh
        omega)
      (by
        intro w hw
        have := h w hw
        have := bit_le (c w)
        rw [et]
        split <;> omega)
    refine (first.pair next).imp (by omega) ?_
    rintro a _ ⟨ha, hb⟩
    rw [read, read, read]
    linarith

open scoped Classical in
private theorem read_scaled (S : Set Ω) (n : ℕ) (x : Ω → ℕ) (p : Ω → Prop) (c : ℕ)
    (hc : c < 2 ^ n) (h : ∀ w ∈ S, x w = if p w then c else 0) :
    Force S (2 * n) (fun a => read n x a = (c : ℝ) * a p) := by
  induction n generalizing x c with
  | zero =>
    have he : c = 0 := by omega
    exact ⟨∅, by simp, by simp, fun a _ _ => by simp [read, he]⟩
  | succ n ih =>
    let q := if c % 2 = 1 then p else (fun _ => False)
    have first := agree (fun w => x w % 2 = 1) q (S := S) (by
      intro w hw
      rw [h w hw]
      by_cases hp : p w <;> by_cases ht : c % 2 = 1 <;> simp [q, hp, ht])
    have next := ih (fun w => x w / 2) (c / 2) (by rw [pow_succ] at hc; omega)
      (by intro w hw; rw [h w hw]; split <;> rfl)
    refine (first.pair next).imp (by omega) ?_
    rintro a hz ⟨ha, hb⟩
    rw [read, ha, hb]
    have eq : (c : ℝ) = (c % 2 : ℕ) + 2 * ((c / 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div c 2).symm
    rw [eq]
    by_cases ht : c % 2 = 1
    · simp [q, ht, add_mul, mul_assoc]
    · simp [q, show c % 2 = 0 by omega, hz, mul_assoc]

/-- Force a constant word from the value on the admissible views. -/
private theorem read_const (S : Set Ω) (n : ℕ) (x : Ω → ℕ) (c : ℕ) (hc : c < 2 ^ n)
    (h : ∀ w ∈ S, x w = c) : Force S (64 * (n + 1)) (fun a => read n x a = (c : ℝ)) := by
  have t := clause (fun _ => True) (fun _ => False) (fun _ => False) (S := S)
    (by simp [bit])
  have u := read_scaled S n x (fun _ => True) c hc (by simpa using h)
  refine (t.pair u).imp (by omega) ?_
  rintro a hz ⟨ha, hb⟩
  rw [hz, add_zero, add_zero] at ha
  rw [hb, ha, mul_one]

/-- An integer lift of modular addition. The quotient is represented by a single bit,
and the cost grows linearly with the number of bits in the word. -/
private theorem read_add (S : Set Ω) {r : ℕ} [NeZero r] (n : ℕ) (hr : 2 * r < 2 ^ n)
    (x y : Ω → ZMod r) :
    Force S (64 * (n + 1)) (fun a =>
      read n (fun w => (x w).val) a + read n (fun w => (y w).val) a =
        read n (fun w => (x w + y w).val) a +
          (r : ℝ) * a (fun w => r ≤ (x w).val + (y w).val)) := by
  let z w := (x w).val + (y w).val
  let p w := r ≤ z w
  let u w := if p w then r else 0
  have hz (w) (_ : w ∈ S) : z w < 2 ^ n := by
    have := (x w).val_lt
    have := (y w).val_lt
    unfold z
    omega
  have left := read_carry n (fun w => (x w).val) (fun w => (y w).val) z
    (fun _ => False) hz (by simp [bit, z])
  have right := read_carry n (fun w => (x w + y w).val) u z (fun _ => False) hz (by
    intro w _
    rw [show bit False = 0 by simp [bit], add_zero]
    unfold u p z
    split
    · exact (ZMod.val_add_val_of_le (by assumption)).symm
    · rw [ZMod.val_add_of_lt (by omega), add_zero])
  have multiple := read_scaled S n u p r (by omega) (by
    intro w _
    by_cases hp : p w <;> simp [u, hp])
  refine ((left.pair right).pair multiple).imp (by omega) ?_
  rintro a hz' ⟨⟨hl, hr'⟩, hm⟩
  rw [hz', add_zero] at hl hr'
  rw [hl, ← hr', hm]

private theorem read_eq (S : Set Ω) (n : ℕ) (x y : Ω → ℕ) (h : ∀ w ∈ S, x w = y w) :
    Force S (2 * n) (fun a => read n x a = read n y a) := by
  induction n generalizing x y with
  | zero => exact ⟨∅, by simp, by simp, fun a _ _ => rfl⟩
  | succ n ih =>
    have step := agree (fun w => x w % 2 = 1) (fun w => y w % 2 = 1)
      (S := S) (by intro w hw; rw [h w hw])
    have rest := ih (fun w => x w / 2) (fun w => y w / 2) (by intro w hw; rw [h w hw])
    refine (step.pair rest).imp (by omega) ?_
    rintro a _ ⟨ha, hb⟩
    rw [read, read, ha, hb]

variable {r : ℕ} [NeZero r] {ι : Type}

/-- Quotient predicate for one modular addition. -/
private def overflow (x y : Ω → ZMod r) (w : Ω) : Prop := r ≤ (x w).val + (y w).val

private theorem read_sum (S : Set Ω) (n : ℕ) (hr : 2 * r < 2 ^ n) (s : Finset ι)
    (x : ι → Ω → ZMod r) :
    ∃ f : Val Ω → ℝ, LinearZ f ∧ Force S ((#s + 1) * (64 * (n + 1))) (fun a =>
      ∑ i ∈ s, read n (fun w => (x i w).val) a =
        read n (fun w => (∑ i ∈ s, x i w).val) a + (r : ℝ) * f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨_, .zero, ?_⟩
    have hz := read_const S n (fun _ => 0) 0 (by omega) (by simp)
    exact hz.imp (by simp) (by intro a _ ha; simp [ha])
  | @insert i s hi ih =>
    obtain ⟨f, hf, hs⟩ := ih
    let y w := ∑ j ∈ s, x j w
    refine ⟨_, hf.add (.coord (overflow (x i) y)), ?_⟩
    refine (hs.pair (read_add S n hr (x i) y)).imp ?_ ?_
    · rw [card_insert_of_notMem hi, add_mul (#s + 1) 1, one_mul]
    · rintro a _ ⟨h₁, h₂⟩
      unfold overflow
      simp only [sum_insert hi, h₁, y] at h₂ ⊢
      linarith

omit [NeZero r] in
open scoped Classical in
/-- Enforce the integer lift of a local flow equation. The extra switch and
the single unit of sink charge cost a bounded number of word additions.
The real-valued quotient is an integer linear form in predicate columns. -/
public theorem read_balance (S : Set Ω) (hr1 : 1 < r) (n : ℕ) (hr : 2 * r < 2 ^ n)
    (s t : Finset ι) (x y : ι → Ω → ZMod r) (p : Ω → Prop) (b : ℕ) (hb : b ≤ 1)
    (h : ∀ w ∈ S, (∑ i ∈ s, x i w) = (∑ i ∈ t, y i w) +
      (if p w then 1 else 0) + (b : ZMod r)) :
    ∃ f : Val Ω → ℝ, LinearZ f ∧ Force S ((#s + #t + 10) * (128 * (n + 1))) (fun a =>
      (∑ i ∈ s, read n (fun w => (x i w).val) a) -
      (∑ i ∈ t, read n (fun w => (y i w).val) a) - a p - b = (r : ℝ) * f a) := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨f, hf, hs⟩ := read_sum S n hr s x
  obtain ⟨g, hg, ht⟩ := read_sum S n hr t y
  let z w := ∑ i ∈ t, y i w
  let c (w : Ω) : ZMod r := if p w then 1 else 0
  let d (w : Ω) : ZMod r := z w + c w
  let e (_ : Ω) : ZMod r := b
  have hc := read_scaled S n (fun w => (c w).val) p 1 (by omega) (by
      have : Fact (1 < r) := ⟨hr1⟩
      intro w _
      by_cases hw : p w <;> simp [c, hw, ZMod.val_one])
  have he := read_const S n (fun w => (e w).val) b (by omega) (by
    intro w _
    exact (ZMod.val_natCast r b).trans (Nat.mod_eq_of_lt (by omega)))
  have heq := read_eq S n (fun w => (∑ i ∈ s, x i w).val) (fun w => (d w + e w).val)
    (fun w hw => congrArg ZMod.val (h w hw))
  refine ⟨_, ((hf.sub hg).sub (.coord (overflow z c))).sub (.coord (overflow d e)), ?_⟩
  refine (((hs.pair ht).pair (hc.pair he)).pair
    (((read_add S n hr z c).pair (read_add S n hr d e)).pair heq)).imp ?_ ?_
  · rw [show 128 * (n + 1) = 64 * (n + 1) + 64 * (n + 1) by omega]
    simp only [add_mul, mul_add, mul_one]
    omega
  · rintro a _ ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, ⟨h₅, h₆⟩, h₇⟩
    rw [Nat.cast_one, one_mul] at h₃
    rw [h₁, h₂, h₇, ← h₃, ← h₄]
    unfold overflow
    linarith only [h₅, h₆]

end Cslib.Logic.PL.CoupledFlow.Binary
