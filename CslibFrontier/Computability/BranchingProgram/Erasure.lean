/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Foundations.Data.Nat.CeilDiv.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Tracking a layered computation with bounded erasure

A simulator has to recover the original state at every layer. For each fixed input letter,
its transition must be invertible given the next machine state and one discarded symbol.
The number of possible discarded symbols bounds how many predecessors can merge.

The transition table has the shape of `ReadOnceProgram.stepAt`. We charge for retaining
the state at every layer, even when two states have the same accepting continuations.
The width bounds concern one specified layer. Other layers may need more states.
A finite computation can be extended with identity steps and unit capacities.

## Main definitions

* `Tracks` specifies the simulator. Its physical states may use any encoding.
* `copies` and `width` round up the largest incoming load at each state separately.
* `interval` measures reversible load after restarting at a cut with one copy of each
  reachable state. `increment` gives the weight of a cut in the upper bound.
* `batch` reads independent streams in lockstep.

## Main results

* `isLeast_width` gives the simultaneous minimum at all layers.
* `batch_width_bounds` determines the exponential growth in the batch size. Each cut
  supplies a lower bound. Charging each rounding loss to the cut where it occurs gives
  a weighted sum as an upper bound. The reversible loads factor across coordinates,
  even when the optimal tracker uses a joint encoding.
* `exists_batch_lt_pow_iff` decides strict savings at some batch size from finitely many
  single-stream counts. It suffices to test all cuts against the target width.
* `exists_delayed_savings` shows that testing a fixed number of small batches can miss
  a saving, even with three logical states, binary letters and unit or binary tags.

## Interpreting the bounds

Write `D j = ∏ i < j, d i` and `R j = ∑ y, interval δ start j t y` at a fixed layer `t`.
The bounds on the optimal width times `D t` are the maximum of `D j * (R j)^k` and the
sum of `(D j - D (j-1)) * (R j)^k`, with previous volume zero at the initial cut.
In particular, if each capacity is the `k`th power of a single-stream budget, the width
lies between `B^k` and `(t+1) * B^k`, where `B` is the maximum over cuts of `R j` divided
by the product of the single-stream budgets from `j` through `t-1`.
-/

public section

namespace Cslib.BranchingPrograms.Erasure

open Finset

variable {S A : Type*} (δ : ℕ → S → A → S) (start : S) (d : ℕ → ℕ)

/-- A state decoder at each layer and a simulation step for every letter. The discarded
coordinate has `d t` values. The next step receives only the first coordinate. -/
@[expose] def Tracks (w : ℕ → ℕ) : Prop :=
  ∃ read : ∀ t, Fin (w t) → S, (∃ q, read 0 q = start) ∧
    ∀ t a, ∃ step : Fin (w t) ↪ Fin (w (t + 1)) × Fin (d t),
      ∀ q, read (t + 1) (step q).1 = δ t (read t q) a

variable [Fintype S] [DecidableEq S] [Fintype A]

/-- The most copies arriving at `y` under any one letter, when state `x` has `m x` copies. -/
@[expose] def incoming (f : S → A → S) (m : S → ℕ) (y : S) : ℕ :=
  univ.sup fun a => ∑ x, if f x a = y then m x else 0

/-- Optimal multiplicities for positive erasure capacities. Round separately at each state. -/
@[expose] def copies : ℕ → S → ℕ
  | 0 => fun x => if x = start then 1 else 0
  | t + 1 => fun y => incoming (δ t) (copies t) y ⌈/⌉ d t

/-- Sum of the layer multiplicities. This is the optimal simulator width for positive
capacities. For a zero capacity it is only a totalized recurrence. Ceiling division by
zero returns zero even when the required embedding is impossible. -/
@[expose] def width (t : ℕ) : ℕ := ∑ y, copies δ start d t y

omit [Fintype S] in
private theorem embedding_iff {U V : Type*} [Fintype U] [Fintype V]
    (f : U → S) (g : V → S) :
    (∃ e : U ↪ V, ∀ x, g (e x) = f x) ↔
      ∀ y, Fintype.card {x // f x = y} ≤ Fintype.card {z // g z = y} := by
  constructor
  · rintro ⟨e, he⟩ y
    exact Fintype.card_le_of_injective
      (fun x : {x // f x = y} => (⟨e x.val, (he x.val).trans x.property⟩ : {z // g z = y}))
      (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))
  · intro h
    let e := fun y => (Function.Embedding.nonempty_of_card_le (h y)).some
    let L := Function.Embedding.sigmaMap
      (β := fun y => {x // f x = y}) (β' := fun y => {z // g z = y})
      (Function.Embedding.refl S) e
    exact ⟨(Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans
      (L.trans (Equiv.sigmaFiberEquiv g).toEmbedding), fun x => (e (f x) ⟨x, rfl⟩).property⟩

private theorem step_iff {u v c : ℕ} (p : Fin u → S) (q : Fin v → S) (f : S → A → S) :
    (∀ a, ∃ e : Fin u ↪ Fin v × Fin c, ∀ x, q (e x).1 = f (p x) a) ↔
      ∀ y, incoming f (fun x => Fintype.card {i // p i = x}) y ≤
        c * Fintype.card {i // q i = y} := by
  have he (a : A) := embedding_iff (fun i => f (p i) a) (fun z : Fin v × Fin c => q z.1)
  simp only [he, incoming, Finset.sup_le_iff, mem_univ, forall_true_left]
  rw [forall_comm]
  refine forall_congr' fun y => forall_congr' fun a => ?_
  have h := Fintype.sum_fiberwise' p (fun x => if f x a = y then 1 else 0 : S → ℕ)
  simp only [sum_const, card_univ, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  have count {T : Type} [Fintype T] (l : T → S) :
      Fintype.card {i // l i = y} = ∑ i, if l i = y then 1 else 0 := by
    simp [Fintype.card_subtype]
  rw [h, count, count, count, Fintype.sum_prod_type_right]
  simp

/-- A single tracker attains all the minima. The competing decoders and transition
embeddings may be arbitrary functions of the entire simulator state. -/
theorem isLeast_width (hd : ∀ t, 0 < d t) :
    IsLeast {w | Tracks δ start d w} (width δ start d) := by
  constructor
  · let code (t : ℕ) : (Σ x, Fin (copies δ start d t x)) ≃ Fin (width δ start d t) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, width])
    let read (t : ℕ) := fun i => ((code t).symm i).1
    have count (t : ℕ) (y : S) :
        Fintype.card {i // read t i = y} = copies δ start d t y := by
      trans ∑ i, if read t i = y then 1 else 0
      · simp [Fintype.card_subtype]
      rw [← Equiv.sum_comp (code t), Fintype.sum_sigma]
      simp [read]
    refine ⟨read, ⟨code 0 ⟨start, ⟨0, by simp [copies]⟩⟩, by simp [read]⟩, fun t => ?_⟩
    rw [step_iff]
    intro y
    simp only [count, copies]
    exact (ceilDiv_le_iff_le_mul (hd t)).mp le_rfl
  · rintro w ⟨read, ⟨q, hq⟩, step⟩
    have hb (t : ℕ) (y : S) :
        copies δ start d t y ≤ Fintype.card {i // read t i = y} := by
      induction t generalizing y with
      | zero =>
        simp only [copies]
        split
        · subst y
          exact Fintype.card_pos_iff.mpr ⟨⟨q, hq⟩⟩
        · exact Nat.zero_le _
      | succ t ih =>
        rw [copies, ceilDiv_le_iff_le_mul (hd t)]
        refine le_trans ?_ ((step_iff (c := d t) (read t) (read (t + 1)) (δ t)).mp (step t) y)
        apply Finset.sup_le
        intro a ha
        refine le_trans ?_ (Finset.le_sup ha)
        exact sum_le_sum fun x _ => by split <;> simp [ih]
    intro t
    have h := Fintype.sum_fiberwise (read t) (fun _ => (1 : ℕ))
    simp only [sum_const, card_univ, smul_eq_mul, mul_one, Fintype.card_fin] at h
    exact (sum_le_sum fun y _ => hb t y).trans_eq h

/-- Keep just one copy per reachable state up through layer `j`. From then on, allow
no erasure. At a layer `t ≥ j`, this counts the reversible copies needed on `[j,t]`. -/
@[expose] def interval (j : ℕ) : ℕ → S → ℕ
  | 0 => fun x => if x = start then 1 else 0
  | t + 1 => fun y =>
    let n := incoming (δ t) (interval j t) y
    if t < j then min 1 n else n

/-- Increase in the number of possible discard transcripts when reaching a cut,
counting the empty transcript at cut zero. Unit capacity contributes no increase. -/
@[expose] def increment : ℕ → ℕ
  | 0 => 1
  | j + 1 => (∏ i ∈ range j, d i) * (d j - 1)

private theorem interval_start (t : ℕ) (hd : ∀ i < t, 0 < d i) (y : S) :
    interval δ start t t y = min 1 (copies δ start d t y) := by
  have pos (j n : ℕ) (hn : n ≤ t) (z : S) :
      0 < interval δ start j n z ↔ 0 < copies δ start d n z := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih =>
      have hc (k : ℕ) : 0 < k ⌈/⌉ d n ↔ 0 < k := by
        rw [← not_le, ceilDiv_le_iff_le_mul (hd n hn), mul_zero, not_le]
      have hp (m : S → ℕ) : 0 < incoming (δ n) m z ↔
          ∃ a x, δ n x a = z ∧ 0 < m x := by
        have hi (p : Prop) [Decidable p] (r : ℕ) : 0 < (if p then r else 0) ↔ p ∧ 0 < r := by
          by_cases h : p <;> simp [h]
        simp only [incoming, Finset.lt_sup_iff, Finset.sum_pos_iff, mem_univ, true_and, hi]
      simp only [interval, copies, hc]
      split <;> simp [lt_min_iff, hp, ih (Nat.le_of_succ_le hn)]
  have h := pos t t le_rfl y
  have hle : interval δ start t t y ≤ 1 := by
    cases t with
    | zero =>
      simp only [interval]
      split <;> omega
    | succ t => simp [interval]
  omega

private theorem incoming_sum {f : S → A → S} {m : S → ℕ} {b : ℕ}
    {I : Finset ℕ} {c : ℕ → ℕ} {n : ℕ → S → ℕ}
    (h : ∀ x, b * m x ≤ ∑ j ∈ I, c j * n j x) (y : S) :
    b * incoming f m y ≤ ∑ j ∈ I, c j * incoming f (n j) y := by
  unfold incoming
  rw [apply_sup_eq_sup_comp_of_linearOrder (fun n => b * n)
    (fun _ _ hle => Nat.mul_le_mul_left b hle) (mul_zero b)]
  refine Finset.sup_le fun a ha => ?_
  simp only [Function.comp_apply]
  refine le_trans ?_ (sum_le_sum fun j _ => Nat.mul_le_mul_left (c j) (Finset.le_sup ha))
  simp only [mul_sum]
  rw [sum_comm (s := I)]
  exact sum_le_sum fun x _ => by by_cases hx : f x a = y <;> simp [hx, h]

private theorem interval_lower {j t : ℕ} (hd : ∀ i < t, 0 < d i) (hj : j ≤ t) (y : S) :
    (∏ i ∈ range j, d i) * interval δ start j t y ≤
      (∏ i ∈ range t, d i) * copies δ start d t y := by
  induction t, hj using Nat.le_induction generalizing y with
  | base =>
    rw [interval_start δ start d j hd]
    exact Nat.mul_le_mul_left _ (min_le_right _ _)
  | succ t hj ih =>
    have hd' : ∀ i < t, 0 < d i := fun i hi => hd i (Nat.lt_succ_of_lt hi)
    simp only [interval, ite_eq_right (not_lt.mpr hj), copies, prod_range_succ, mul_assoc]
    have h := incoming_sum (f := δ t) (I := {0}) (m := interval δ start j t)
      (b := ∏ i ∈ range j, d i) (c := fun _ => ∏ i ∈ range t, d i)
      (n := fun _ => copies δ start d t)
      (fun x => by simpa only [sum_singleton] using ih hd' x) y
    rw [sum_singleton] at h
    exact h.trans (Nat.mul_le_mul_left _
      ((ceilDiv_le_iff_le_mul (hd t (Nat.lt_succ_self t))).mp le_rfl))

private theorem interval_upper (t : ℕ) (hd : ∀ i < t, 0 < d i) (y : S) :
    (∏ i ∈ range t, d i) * copies δ start d t y ≤
      ∑ j ∈ range (t + 1), increment d j * interval δ start j t y := by
  induction t generalizing y with
  | zero => simp [copies, interval, increment]
  | succ t ih =>
    have hd' : ∀ i < t, 0 < d i := fun i hi => hd i (Nat.lt_succ_of_lt hi)
    rw [sum_range_succ, interval_start δ start d (t + 1) hd, increment, prod_range_succ,
      mul_assoc, mul_assoc]
    have hp := incoming_sum (f := δ t) (I := range (t + 1)) (c := increment d)
      (n := fun j => interval δ start j t) (ih hd') y
    refine le_trans ?_ (Nat.add_le_add (hp.trans ?_) le_rfl)
    · rw [← Nat.left_distrib]
      apply Nat.mul_le_mul_left
      simp only [copies]
      generalize incoming (δ t) (copies δ start d t) y = m
      by_cases h : m ⌈/⌉ d t = 0
      · simp [h]
      rw [min_eq_left (Nat.one_le_iff_ne_zero.mpr h), mul_one, Nat.ceilDiv_eq_add_pred_div,
        mul_comm, Nat.add_sub_assoc (hd t (Nat.lt_succ_self t))]
      exact Nat.div_mul_le_self _ _
    · refine sum_le_sum fun j hj => le_of_eq ?_
      simp only [interval, ite_eq_right (not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp hj)))]

/-- Independent inputs read in lockstep. Simulators of this table may encode the whole
tuple jointly and may pool the discarded symbols across coordinates. -/
@[expose] def batch (k : ℕ) (t : ℕ) (x : Fin k → S) (a : Fin k → A) : Fin k → S :=
  fun i => δ t (x i) (a i)

private theorem incoming_batch (f : S → A → S) (m : S → ℕ) (k : ℕ) (y : Fin k → S) :
    incoming (fun (x : Fin k → S) (a : Fin k → A) i => f (x i) (a i))
      (fun x => ∏ i, m (x i)) y = ∏ i, incoming f m (y i) := by
  let g := fun i (a : A) => ∑ x, if f x a = y i then m x else 0
  have expand (a : Fin k → A) :
      (∑ x : Fin k → S, if (fun i => f (x i) (a i)) = y then ∏ i, m (x i) else 0) =
        ∏ i, g i (a i) := by
    unfold g
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [Fintype.prod_ite_zero, funext_iff]
    congr 1
  unfold incoming
  change _ = ∏ i, (univ.sup (g i))
  refine le_antisymm (Finset.sup_le fun a _ => ?_) ?_
  · rw [expand]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => Finset.le_sup (mem_univ _)
  · by_cases hz : (∏ i, univ.sup (g i)) = 0
    · rw [hz]
      exact Nat.zero_le _
    have hn (i : Fin k) : (univ : Finset A).Nonempty := by
      by_contra he
      apply hz
      exact prod_eq_zero (mem_univ i) (by rw [not_nonempty_iff_eq_empty.mp he]; rfl)
    choose a _ ha using fun i => exists_mem_eq_sup univ (hn i) (g i)
    simp only [ha]
    rw [← expand]
    exact Finset.le_sup_of_le (mem_univ a) le_rfl

private theorem interval_batch (k j t : ℕ) (y : Fin k → S) :
    interval (batch δ k) (fun _ => start) j t y = ∏ i, interval δ start j t (y i) := by
  induction t generalizing y with
  | zero =>
    simp only [interval, Fintype.prod_boole, funext_iff]
    congr 1
  | succ t ih =>
    have step := incoming_batch (δ t) (interval δ start j t) k y
    rw [interval, funext ih]
    simp only [show incoming (batch δ k t) (fun x => ∏ i, interval δ start j t (x i)) y =
        ∏ i, incoming (δ t) (interval δ start j t) (y i) from step]
    by_cases h : t < j
    · simp only [interval, ite_eq_left h]
      generalize incoming (δ t) (interval δ start j t) = m
      have hmin (n : ℕ) : min 1 n = if n ≠ 0 then 1 else 0 := by split <;> omega
      simp only [hmin]
      rw [Fintype.prod_boole]
      simp [Finset.prod_eq_zero_iff]
    · simp only [interval, ite_eq_right h]

/-- Bound the optimal joint width of `k` streams with arbitrary shared capacities `d`
using only the reversible intervals of one stream. The lower bound maximizes over all
cuts and the upper bound charges each cut only for its increase in discard volume. -/
theorem batch_width_bounds (k t : ℕ) (hd : ∀ i < t, 0 < d i) :
    let cost := fun j => (∑ y, interval δ start j t y) ^ k
    let scaled := (∏ i ∈ range t, d i) * width (batch δ k) (fun _ => start) d t
    (range (t + 1)).sup (fun j => (∏ i ∈ range j, d i) * cost j) ≤ scaled ∧
      scaled ≤ ∑ j ∈ range (t + 1), increment d j * cost j := by
  have expand (b j : ℕ) :
      (∑ y, b * interval (batch δ k) (fun _ => start) j t y) =
        b * (∑ y, interval δ start j t y) ^ k := by
    rw [← mul_sum, Fintype.sum_pow]
    simp only [interval_batch]
  dsimp only [width]
  rw [mul_sum]
  constructor
  · refine Finset.sup_le fun j hj => ?_
    rw [← expand]
    exact sum_le_sum fun y _ => interval_lower (batch δ k) (fun _ => start) d hd
      (Nat.le_of_lt_succ (mem_range.mp hj)) y
  · refine (sum_le_sum fun y _ => interval_upper (batch δ k) (fun _ => start) d t hd y).trans ?_
    rw [sum_comm]
    exact le_of_eq (sum_congr rfl fun j _ => expand (increment d j) j)

-- The first two terms of the binomial expansion already suffice to overcome
-- the factor t + 1 in the width bound.
private theorem pow_gap (n t : ℕ) :
    (t + 1) * n ^ (t * n + 1) < (n + 1) ^ (t * n + 1) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  have aux (k : ℕ) : (n + k + 1) * n ^ k ≤ (n + 1) ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := Nat.add_le_add (Nat.mul_le_mul_right n ih)
        (Nat.pow_le_pow_left (Nat.le_succ n) (k + 1))
      rw [← Nat.mul_succ, Nat.mul_assoc, ← pow_succ, ← pow_succ, ← Nat.succ_mul] at h
      exact h
  refine lt_of_lt_of_le ?_ (aux (t * n))
  rw [pow_succ' n, ← mul_assoc, Nat.succ_mul t, Nat.add_comm (t * n) n]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos hn)

/-- A finite test for whether some batch beats a per-stream target. Use the optimal
single-stream width as `w` to test for a strict saving over separate simulations.
One tight cut prevents savings at every batch size. -/
theorem exists_batch_lt_pow_iff (t w : ℕ) (hd : ∀ i < t, 0 < d i) :
    (∃ k : ℕ, 0 < k ∧ width (batch δ k) (fun _ => start) (fun i => d i ^ k) t < w ^ k) ↔
      ∀ j ≤ t, (∏ i ∈ range j, d i) * (∑ y, interval δ start j t y) <
        (∏ i ∈ range t, d i) * w := by
  let cost := fun j => (∏ i ∈ range j, d i) * (∑ y, interval δ start j t y)
  let D := ∏ i ∈ range t, d i
  have bounds (k : ℕ) :=
    batch_width_bounds δ start (fun i => d i ^ k) k t (fun i hi => Nat.pow_pos (hd i hi))
  constructor
  · rintro ⟨k, _, hk⟩ j hj
    have lo := Finset.le_sup (f := fun j => (∏ i ∈ range j, d i ^ k) *
      (∑ y, interval δ start j t y) ^ k) (mem_range.mpr (Nat.lt_succ_of_le hj))
    have h := lo.trans (bounds k).1
    rw [prod_pow, prod_pow, ← mul_pow] at h
    have hD : 0 < D :=
      Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun i hi => (hd i (mem_range.mp hi)).ne')
    have hlt := h.trans_lt (Nat.mul_lt_mul_of_pos_left hk (Nat.pow_pos hD))
    rw [← mul_pow] at hlt
    exact lt_of_not_ge fun hge => hlt.not_ge (Nat.pow_le_pow_left hge k)
  · intro h
    let n := (range (t + 1)).sup cost
    have hn : n < D * w := by
      obtain ⟨j, hj, he⟩ := exists_mem_eq_sup (range (t + 1))
        ⟨t, mem_range.mpr (Nat.lt_succ_self _)⟩ cost
      exact he.trans_lt (h j (Nat.le_of_lt_succ (mem_range.mp hj)))
    let k := t * n + 1
    refine ⟨k, Nat.succ_pos _, ?_⟩
    have hi := (bounds k).2
    rw [prod_pow] at hi
    refine Nat.lt_of_mul_lt_mul_left (hi.trans_lt ?_)
    rw [← mul_pow]
    refine lt_of_le_of_lt ?_ ((pow_gap n t).trans_le (Nat.pow_le_pow_left hn k))
    have hsum : (∑ _j ∈ range (t + 1), n ^ k) = (t + 1) * n ^ k := by simp
    rw [← hsum]
    refine sum_le_sum fun j hj => ?_
    have hinc : increment (fun i => d i ^ k) j ≤ ∏ i ∈ range j, d i ^ k := by
      cases j with
      | zero => simp [increment]
      | succ j =>
        rw [increment, prod_range_succ]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    refine (Nat.mul_le_mul_right _ hinc).trans ?_
    rw [prod_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (Finset.le_sup (f := cost) hj) k

-- In two successive overwrites, each output needs a block large enough to receive
-- every state of the previous layer under the same letter.
private theorem overwrite_width (x : S) (c : ℕ) (hc : 0 < c) :
    width (fun _ (_ a : S) => a) x (fun _ => c) 2 =
      Fintype.card S * (Fintype.card S ⌈/⌉ c) := by
  have load (m : S → ℕ) (y : S) : incoming (fun (_ a : S) => a) m y = ∑ i, m i := by
    unfold incoming
    refine le_antisymm (Finset.sup_le fun a _ => sum_le_sum fun i _ => ?_) ?_
    · split <;> simp
    · exact Finset.le_sup_of_le (mem_univ y) (by simp)
  have one : 1 ⌈/⌉ c = 1 := by
    rw [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel_left, Nat.div_self hc]
  simp [width, copies, load, one]

-- A pair need not detect the saving. Here the first saving occurs with three streams.
private example :
    let f := fun (_ : ℕ) (_ a : Fin 7) => a
    let W := fun k => width (batch f k) (fun _ => 0) (fun _ => 4 ^ k) 2
    W 1 = 14 ∧ W 2 = 14 ^ 2 ∧ W 3 = 2058 ∧ W 3 < 14 ^ 3 := by
  have h (k : ℕ) :
      width (batch (fun _ (_ a : Fin 7) => a) k) (fun _ => 0) (fun _ => 4 ^ k) 2 =
        7 ^ k * (7 ^ k ⌈/⌉ 4 ^ k) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using!
      overwrite_width (fun _ : Fin k => (0 : Fin 7)) (4 ^ k) (Nat.pow_pos (by decide))
  dsimp only
  rw [h, h, h]
  decide

/-! ## Savings can first occur arbitrarily late

Three logical states suffice with binary inputs and at most one bit of erasure per step.
Use `r` steps that double the total load, one that doubles it minus one, and `r` resets
that divide by two. State 2 holds the one copy responsible for the subtraction. -/

private def grow (last : Bool) (x : Fin 3) (a : Bool) : Fin 3 :=
  if x = 2 ∧ (a = false ∨ last = true) then 2 else if a then 1 else 0

private def table (r t : ℕ) : Fin 3 → Bool → Fin 3 :=
  if t ≤ r then grow (decide (t = r)) else fun _ _ => 0

private def capacity (r t : ℕ) : ℕ := if t ≤ r then 1 else 2

private theorem grow_load (m : Fin 3 → ℕ) (h : m 2 = 1) (last : Bool) :
    (∑ y, incoming (grow last) m y) = 2 * (∑ x, m x) - (if last then 1 else 0) ∧
      incoming (grow last) m 2 = 1 := by
  have states : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have letters : (univ : Finset Bool) = {false, true} := by decide
  cases last <;> simp [incoming, states, letters, grow, h] <;> omega

private theorem prefix_width (r : ℕ) :
    width (table r) 2 (capacity r) (r + 1) = 2 ^ (r + 1) - 1 := by
  let m := copies (table r) 2 (capacity r)
  have step (t : ℕ) (ht : t ≤ r) :
      m (t + 1) = incoming (grow (decide (t = r))) (m t) := by
    funext y
    simp [m, copies, table, capacity, ht]
  have first (t : ℕ) (ht : t ≤ r) : (∑ x, m t x) = 2 ^ t ∧ m t 2 = 1 := by
    induction t with
    | zero => simp [m, copies]
    | succ t ih =>
      have lt : t < r := ht
      obtain ⟨sum, one⟩ := ih lt.le
      rw [step t lt.le]
      simpa [lt.ne, sum, pow_succ'] using grow_load (m t) one (decide (t = r))
  obtain ⟨sum, one⟩ := first r le_rfl
  change (∑ x, m (r + 1) x) = _
  rw [step r le_rfl, (grow_load _ one _).1, sum, pow_succ']
  simp

private theorem reversible_batch_width (k t : ℕ) (h : ∀ i < t, d i = 1) :
    width (batch δ k) (fun _ => start) (fun i => d i ^ k) t = width δ start d t ^ k := by
  have fact (y : Fin k → S) :
      copies (batch δ k) (fun _ => start) (fun i => d i ^ k) t y =
        ∏ i, copies δ start d t (y i) := by
    induction t generalizing y with
    | zero =>
      simp only [copies, Fintype.prod_boole, funext_iff]
      congr 1
    | succ t ih =>
      have prev := funext (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
      simp only [copies, prev, h t (Nat.lt_succ_self _), one_pow, ceilDiv_one]
      exact incoming_batch (δ t) (copies δ start d t) k y
  simp only [width, Fintype.sum_pow, fact]

private theorem reset_width [Nonempty A] (t : ℕ) (z : S) (hz : ∀ x a, δ t x a = z) :
    width δ start d (t + 1) = width δ start d t ⌈/⌉ d t := by
  unfold width
  rw [sum_eq_single z]
  · simp [copies, incoming, sup_const univ_nonempty, hz]
  · intro y _ hy
    simp [copies, incoming, sup_const univ_nonempty, hz, Ne.symm hy]
  · simp

private theorem resets [Nonempty A] (t c : ℕ) (z : S) (hc : 0 < c)
    (hz : ∀ i ≥ t, ∀ x a, δ i x a = z) (hd : ∀ i ≥ t, d i = c) (u : ℕ) :
    width δ start d (t + u) = width δ start d t ⌈/⌉ c ^ u := by
  induction u with
  | zero => rw [Nat.add_zero, pow_zero, ceilDiv_one]
  | succ u ih =>
    rw [← Nat.add_assoc, reset_width δ start d _ z (hz _ (Nat.le_add_right t u)), ih,
      hd _ (Nat.le_add_right t u), Nat.ceilDiv_ceilDiv (Nat.pow_pos hc) hc, ← pow_succ]

private theorem delay_width (r k : ℕ) :
    width (batch (table r) k) (fun _ => 2) (fun i => capacity r i ^ k) (r + 1 + r) =
      (2 * 2 ^ r - 1) ^ k ⌈/⌉ (2 ^ r) ^ k := by
  have hz (i : ℕ) (hi : r + 1 ≤ i) (x : Fin k → Fin 3) (a : Fin k → Bool) :
      batch (table r) k i x a = fun _ => 0 := by
    funext j
    simp [batch, table, not_le.mpr (show r < i from hi)]
  have hd (i : ℕ) (hi : r + 1 ≤ i) : capacity r i ^ k = 2 ^ k := by
    simp [capacity, not_le.mpr (show r < i from hi)]
  have pre (i : ℕ) (hi : i < r + 1) : capacity r i = 1 := by
    simp [capacity, Nat.le_of_lt_succ hi]
  rw [resets _ _ _ _ _ _ (Nat.two_pow_pos k) hz hd, reversible_batch_width _ _ _ _ _ pre,
    prefix_width, pow_succ' 2 r, ← pow_mul 2 k r, ← pow_mul 2 r k, Nat.mul_comm k r]

-- For small k the loss from lowering the numerator by one is less than
-- the denominator. Rounding up therefore restores the full power of two.
private theorem small_batches {b k : ℕ} (hb : k * 2 ^ k < b) :
    (2 * b - 1) ^ k ⌈/⌉ b ^ k = 2 ^ k := by
  have pos : 0 < b := Nat.zero_lt_of_lt hb
  let n := 2 * b - 1
  have he : n + 1 = b * 2 := by
    dsimp [n]
    omega
  have diff (i : ℕ) : (n + 1) ^ (i + 1) ≤ n ^ (i + 1) + (i + 1) * (n + 1) ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := Nat.mul_le_mul_right (n + 1) ih
      rw [← pow_succ, add_mul, Nat.mul_succ (n ^ (i + 1)), ← pow_succ n, Nat.mul_assoc,
        ← pow_succ] at h
      rw [Nat.succ_mul (i + 1)]
      have hle : n ^ (i + 1) ≤ (n + 1) ^ (i + 1) := Nat.pow_le_pow_left (Nat.le_succ n) _
      omega
  change n ^ k ⌈/⌉ b ^ k = _
  refine le_antisymm ((ceilDiv_le_iff_le_mul (Nat.pow_pos pos)).mpr ?_) ?_
  · rw [← mul_pow, ← he]
    exact Nat.pow_le_pow_left (Nat.le_succ n) k
  cases k with
  | zero => simp
  | succ k =>
    have h := diff k
    rw [he, mul_pow, mul_pow] at h
    have he' : (k + 1) * 2 ^ k < b :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))) hb
    have loss := Nat.mul_lt_mul_of_pos_left he' (Nat.pow_pos pos (n := k))
    rw [← mul_assoc, mul_comm (b ^ k) (k + 1), mul_assoc, ← pow_succ] at loss
    apply Nat.le_of_not_lt
    intro hlt
    have hgap := (ceilDiv_le_iff_le_mul (Nat.pow_pos pos)).mp (Nat.le_sub_one_of_lt hlt)
    rw [Nat.mul_sub, mul_one] at hgap
    have total := Nat.mul_le_mul_left (b ^ (k + 1)) (show 1 ≤ 2 ^ (k + 1) from Nat.two_pow_pos _)
    rw [mul_one] at total
    omega

-- At k = r + 1 just one factor below two saves a whole state.
private theorem large_batch (r : ℕ) :
    (2 * 2 ^ r - 1) ^ (r + 1) ⌈/⌉ (2 ^ r) ^ (r + 1) < 2 ^ (r + 1) := by
  have pos := Nat.two_pow_pos (r + 1)
  suffices (2 * 2 ^ r - 1) ^ (r + 1) ⌈/⌉ (2 ^ r) ^ (r + 1) ≤ 2 ^ (r + 1) - 1 by omega
  rw [ceilDiv_le_iff_le_mul (Nat.pow_pos (Nat.two_pow_pos r)), pow_succ (2 * 2 ^ r - 1),
    pow_succ' 2 r]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ (2 ^ r * 2) ^ r := Nat.pow_le_pow_left (by omega) r
    _ = _ := by rw [mul_pow, pow_succ (2 ^ r) r]

/-- No finite batch-size cutoff tests for a strict improvement over separate encodings,
even for three states, Boolean letters and at most one discarded bit per step. For every
`K` there is a layer where the minimum width equals `2^k` for all `k ≤ K` and is
strictly smaller for `2 * K + 3` streams. The test layer is `4 * K + 5`. -/
theorem exists_delayed_savings (K : ℕ) :
    ∃ (f : ℕ → Fin 3 → Bool → Fin 3) (d : ℕ → ℕ),
      let t := 4 * K + 5
      let j := 2 * K + 3
      (∀ i, d i = 1 ∨ d i = 2) ∧ width f 2 d t = 2 ∧
      (∀ k ≤ K, width (batch f k) (fun _ => 2) (fun i => d i ^ k) t = 2 ^ k) ∧
      width (batch f j) (fun _ => 2) (fun i => d i ^ j) t < 2 ^ j := by
  let r := K + 1 + (K + 1)
  have bound (k : ℕ) (hk : k ≤ K + 1) : k * 2 ^ k < 2 ^ r := by
    unfold r
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_lt hk Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right Nat.zero_lt_two hk) (Nat.two_pow_pos _)
  refine ⟨table r, capacity r, ?_⟩
  dsimp only
  rw [show 4 * K + 5 = r + 1 + r by omega, show 2 * K + 3 = r + 1 by omega]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold capacity
    split <;> simp
  · have hz (i : ℕ) (hi : r + 1 ≤ i) (x : Fin 3) (a : Bool) : table r i x a = 0 := by
      simp [table, not_le.mpr (show r < i from hi)]
    have hd (i : ℕ) (hi : r + 1 ≤ i) : capacity r i = 2 := by
      simp [capacity, not_le.mpr (show r < i from hi)]
    rw [resets _ _ _ _ _ _ Nat.zero_lt_two hz hd, prefix_width, pow_succ']
    simpa only [pow_one] using small_batches (bound 1 (by omega))
  · intro k hk
    rw [delay_width, small_batches (bound k (by omega))]
  · rw [delay_width]
    exact large_batch r
end Cslib.BranchingPrograms.Erasure
