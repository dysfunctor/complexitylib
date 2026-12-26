/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Mechanism.Approximation.RelatedScheduling

/-!
# Canonical Descending Sort and Makespan Lower Bound (NRTV Ch. 12, Lemma 12.3)

Canonical descending-order equivalence `descOrderEquiv` (breaking equal-score ties by
`LinearOrder`), sorted prefix sums (`jobPrefix`, `jobBefore`, `speedPrefix`, `speedBefore`),
makespan lower-bound estimates `jobLB`, `makespanLB`, `makespanLBOf` ([Lavi2007], (12.2)–(12.3),
Lemma 12.3, p. 306), and shared allocation, monotonicity, and large-cost helpers used across the
fractional, coupled-rounding, and Andelman–Azar–Sorani mechanisms.

## Main definitions

* `Cslib.GameTheory.Mechanism.RelatedScheduling.descOrderEquiv`: canonical descending-order
  equivalence `Fin (Fintype.card α) ≃ α` breaking ties by `LinearOrder α`.
* `Cslib.GameTheory.Mechanism.RelatedScheduling.jobPrefix`, `jobBefore`, `speedPrefix`,
  `speedBefore`, `jobLB`, `makespanLB`, `makespanLBOf`: sorted prefix sums and lower-bound
  estimates `T_j` and `T_LB` ([Lavi2007], (12.2)–(12.3), p. 306).

## Main results

* `antitone_comp_descOrderEquiv`, `descOrderEquiv_eq_iff`, `descOrderEquiv_zero_eq_iff`,
  `descOrderEquiv_mono_of_le`, `descOrderEquiv_comp_equiv`, `descOrderEquiv_const_mul`,
  `descOrderEquiv_update_prefix_eq`: canonical descending sort properties.
* `makespanLB_le_of_workFeasible`, `makespanLB_le_of_fracFeasible`,
  `makespanLBOf_le_optRelatedMakespan`: **Lemma 12.3** ([Lavi2007], p. 306).
* `makespanLB_const_mul`, `makespanLB_anti_of_le`, `makespanLB_le_div_of_mul_le`,
  `sum_jobs_le_makespanLB_mul_sum_speeds`,
  `exists_largeCost_sum_jobs_le_makespanLB_mul_speedBefore`: scaling, antitonicity, capacity
  coverage, and shared large-cost threshold.
-/

open Finset

public section

namespace Cslib.GameTheory.Mechanism.RelatedScheduling

/-! ### Canonical Descending Sort with Index Tie-Breaking -/

section DescSort

variable {α : Type*} [Fintype α] [LinearOrder α]

private def descRel (f : α → ℝ) (a b : α) : Prop :=
  f b < f a ∨ (f b = f a ∧ a ≤ b)

private instance (f : α → ℝ) : IsTrans α (descRel f) :=
  ⟨fun _ _ _ _ _ => by grind [descRel]⟩

private instance (f : α → ℝ) : Std.Antisymm (descRel f) :=
  ⟨fun _ _ _ _ => by grind [descRel]⟩

private instance (f : α → ℝ) : Std.Total (descRel f) :=
  ⟨fun _ _ => by grind [descRel]⟩

private noncomputable def descList (f : α → ℝ) : List α :=
  open Classical in (Finset.univ : Finset α).sort (descRel f)

private theorem length_descList (f : α → ℝ) : (descList f).length = Fintype.card α := by
  classical
  simpa only [descList, Finset.card_univ] using (Finset.univ : Finset α).length_sort (descRel f)

/-- Canonical descending-order equivalence `Fin (Fintype.card α) ≃ α` sorting `f` nonincreasingly
and breaking ties in favor of smaller elements of `α`. -/
noncomputable def descOrderEquiv (f : α → ℝ) : Fin (Fintype.card α) ≃ α :=
  Equiv.ofBijective (fun k => (descList f).get (k.cast (length_descList f).symm))
    ⟨fun _ _ hij => Fin.ext <| by
      classical
      simpa using congrArg Fin.val
        (List.nodup_iff_injective_get.1 ((Finset.univ : Finset α).sort_nodup (descRel f)) hij),
     fun x => by
      classical
      obtain ⟨k, hk⟩ := List.mem_iff_get.1
        (show x ∈ descList f from (Finset.mem_sort (descRel f)).2 (Finset.mem_univ x))
      exact ⟨k.cast (length_descList f), by simpa using hk⟩⟩

private theorem descRel_of_le (f : α → ℝ) {i j : Fin (Fintype.card α)} (hij : i ≤ j) :
    descRel f (descOrderEquiv f i) (descOrderEquiv f j) :=
  hij.eq_or_lt.elim (fun h => h ▸ Or.inr ⟨rfl, le_rfl⟩) fun hlt => by
    classical
    exact List.pairwise_iff_getElem.mp ((Finset.univ : Finset α).pairwise_sort (descRel f))
      i.val j.val (by simpa only [Finset.length_sort, Finset.card_univ] using i.isLt)
      (by simpa only [Finset.length_sort, Finset.card_univ] using j.isLt) hlt

private theorem le_iff_descRel (f : α → ℝ) (i j : Fin (Fintype.card α)) :
    i ≤ j ↔ descRel f (descOrderEquiv f i) (descOrderEquiv f j) :=
  ⟨descRel_of_le f, fun h => (le_total i j).elim id fun hji =>
    ((descOrderEquiv f).injective (Std.Antisymm.antisymm _ _ h (descRel_of_le f hji))).le⟩

open Classical in
private theorem symm_val_eq_card_pred {R : α → α → Prop} (e : Fin (Fintype.card α) ≃ α)
    (hR : ∀ a b : α, R a b ↔ e.symm a ≤ e.symm b) (x : α) :
    (e.symm x).val = (Finset.univ.filter fun y => R y x ∧ y ≠ x).card := by
  rw [← Fin.card_Iio, ← Finset.card_image_of_injective _ e.injective]
  refine congrArg Finset.card (Finset.ext fun y => ?_)
  simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨k, hk, hky⟩ => hky ▸ ⟨(hR _ _).2 (by simpa only [Equiv.symm_apply_apply] using hk.le),
      fun h => hk.ne (by rw [← h, Equiv.symm_apply_apply])⟩,
    fun ⟨hrel, hne⟩ => ⟨e.symm y, ((hR y x).1 hrel).lt_of_ne (mt e.symm.injective.eq_iff.1 hne),
      e.apply_symm_apply y⟩⟩

open Classical in
private theorem descOrderEquiv_symm_val (f : α → ℝ) (x : α) :
    ((descOrderEquiv f).symm x).val =
      (Finset.univ.filter fun y => descRel f y x ∧ y ≠ x).card :=
  symm_val_eq_card_pred (descOrderEquiv f) (fun a b => by
    simpa only [Equiv.apply_symm_apply] using
      (le_iff_descRel f ((descOrderEquiv f).symm a) ((descOrderEquiv f).symm b)).symm) x

/-- `f ∘ descOrderEquiv f` is antitone (nonincreasing). -/
theorem antitone_comp_descOrderEquiv (f : α → ℝ) : Antitone (f ∘ descOrderEquiv f) := fun _ _ hij =>
  (descRel_of_le f hij).elim le_of_lt fun ⟨heq, _⟩ => heq.le

/-- Strict tie-breaking for `descOrderEquiv`: if two ranks `i < j` have equal score, the
earlier rank holds the strictly smaller element in `LinearOrder α`. -/
theorem descOrderEquiv_lt_of_eq (f : α → ℝ) {i j : Fin (Fintype.card α)} (hij : i < j)
    (heq : f (descOrderEquiv f i) = f (descOrderEquiv f j)) :
    descOrderEquiv f i < descOrderEquiv f j :=
  (descRel_of_le f hij.le).elim (fun hlt => absurd heq hlt.ne') fun ⟨_, hle⟩ =>
    hle.lt_of_ne fun h => hij.ne ((descOrderEquiv f).injective h)

/-- Characterization of `descOrderEquiv f`: it is the unique equivalence
`e : Fin (Fintype.card α) ≃ α` sorting `f ∘ e` antitonely and breaking equal-score ties in
increasing `LinearOrder α` order. -/
theorem descOrderEquiv_eq_iff (f : α → ℝ) (e : Fin (Fintype.card α) ≃ α) :
    descOrderEquiv f = e ↔
      Antitone (f ∘ e) ∧
        ∀ i j : Fin (Fintype.card α), i < j → f (e i) = f (e j) → e i < e j := by
  refine ⟨fun h => h ▸ ⟨antitone_comp_descOrderEquiv f, fun _ _ => descOrderEquiv_lt_of_eq f⟩,
    fun ⟨hanti, htie⟩ => ?_⟩
  classical
  have hrel_iff (a b : α) : descRel f a b ↔ e.symm a ≤ e.symm b :=
    have hle {x y : α} (h : e.symm x ≤ e.symm y) : f y ≤ f x := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hanti h
    have hti {x y : α} (h : e.symm x < e.symm y) (heq : f x = f y) : x < y := by
      simpa only [Equiv.apply_symm_apply] using
        htie _ _ h (by simpa only [Equiv.apply_symm_apply] using heq)
    ⟨fun hrel => not_lt.1 fun hba =>
        hrel.elim (not_lt.2 (hle hba.le)) fun ⟨heq, h⟩ => not_lt.2 h (hti hba heq),
      fun h => h.eq_or_lt.elim (fun heq => e.symm.injective heq ▸ Or.inr ⟨rfl, le_rfl⟩)
        fun hlt => (hle hlt.le).lt_or_eq.elim Or.inl fun heq => Or.inr ⟨heq, (hti hlt heq.symm).le⟩⟩
  refine Equiv.ext fun i => by
    simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] using (congrArg e (Fin.ext <|
      (descOrderEquiv_symm_val f (descOrderEquiv f i)).trans
        (symm_val_eq_card_pred e hrel_iff (descOrderEquiv f i)).symm)).symm

/-- If `f : Fin k → ℝ` is already antitone, then `descOrderEquiv f` is the canonical identity
`finCongr (Fintype.card_fin k)` (breaking equal-value ties in increasing index order). -/
theorem descOrderEquiv_of_antitone {k : ℕ} {f : Fin k → ℝ} (hf : Antitone f) :
    descOrderEquiv f = finCongr (Fintype.card_fin k) :=
  (descOrderEquiv_eq_iff f (finCongr (Fintype.card_fin k))).mpr
    ⟨fun _ _ hij => hf (Fin.le_def.mpr (Fin.le_def.mp hij)),
      fun _ _ hij _ => Fin.lt_def.mpr (Fin.lt_def.mp hij)⟩

/-- The top-ranked element `descOrderEquiv f ⟨0, Fintype.card_pos⟩` achieves the maximum value of
`f` over `α`. -/
theorem descOrderEquiv_zero_max [Nonempty α] (f : α → ℝ) (x : α) :
    f x ≤ f (descOrderEquiv f ⟨0, Fintype.card_pos⟩) := by
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    antitone_comp_descOrderEquiv f
      (Fin.le_def.2 (Nat.zero_le _) : ⟨0, Fintype.card_pos⟩ ≤ (descOrderEquiv f).symm x)

/-- Any element attaining the maximum score of `f` has `LinearOrder α` index at least
`descOrderEquiv f ⟨0, Fintype.card_pos⟩`. -/
theorem descOrderEquiv_zero_tie [Nonempty α] (f : α → ℝ) {x : α}
    (hx : f x = f (descOrderEquiv f ⟨0, Fintype.card_pos⟩)) :
    descOrderEquiv f ⟨0, Fintype.card_pos⟩ ≤ x :=
  (Equiv.apply_symm_apply (descOrderEquiv f) x ▸
    descRel_of_le f (Fin.zero_le ((descOrderEquiv f).symm x))).elim (fun h => absurd hx h.ne)
    And.right

/-- Characterization of the top-ranked element `descOrderEquiv f ⟨0, Fintype.card_pos⟩`:
it maximizes `f` over `α`, breaking ties in favor of the smallest element under
`LinearOrder α`. -/
theorem descOrderEquiv_zero_eq_iff [Nonempty α] (f : α → ℝ) (i₀ : α) :
    descOrderEquiv f ⟨0, Fintype.card_pos⟩ = i₀ ↔
      (∀ x, f x ≤ f i₀) ∧ (∀ x, f x = f i₀ → i₀ ≤ x) :=
  ⟨fun h => h ▸ ⟨descOrderEquiv_zero_max f, fun _ => descOrderEquiv_zero_tie f⟩,
    fun ⟨hmax, htie⟩ =>
      let hfk := le_antisymm (hmax _) (descOrderEquiv_zero_max f i₀)
      le_antisymm (descOrderEquiv_zero_tie f hfk.symm) (htie _ hfk)⟩

private theorem descOrderEquiv_le_of_le_comp_equiv {f g : α → ℝ} (τ : α ≃ α)
    (hfg : ∀ x, f x ≤ g (τ x)) (k : Fin (Fintype.card α)) :
    f (descOrderEquiv f k) ≤ g (descOrderEquiv g k) := by
  by_contra hlt
  let S : Finset α := Finset.univ.filter fun x => f (descOrderEquiv f k) ≤ f x
  have hS_ge : k.val + 1 ≤ S.card :=
    (Fin.card_Iic k).symm.trans_le <|
      (Finset.card_image_of_injective _ (descOrderEquiv f).injective).symm.trans_le <|
      Finset.card_le_card fun x hx =>
        let ⟨i, hi, hix⟩ := Finset.mem_image.1 hx
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hix ▸ antitone_comp_descOrderEquiv f
          (Finset.mem_Iic.1 hi)⟩
  have hS_le : S.card ≤ k.val :=
    (Finset.card_image_of_injective _ (τ.trans (descOrderEquiv g).symm).injective).symm.trans_le <|
      (Finset.card_le_card (t := Finset.Iio k) fun i hi => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
        refine Finset.mem_Iio.2 (not_le.1 fun hge => ?_)
        have := antitone_comp_descOrderEquiv g hge
        simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] at this
        linarith [(Finset.mem_filter.1 hx).2, hfg x]).trans_eq (Fin.card_Iio k)
  omega

/-- Order-statistic monotonicity: if `f ≤ g` pointwise, then the sorted descending values satisfy
`f (descOrderEquiv f k) ≤ g (descOrderEquiv g k)` for every rank `k`. -/
theorem descOrderEquiv_mono_of_le {f g : α → ℝ} (hfg : ∀ x, f x ≤ g x)
    (k : Fin (Fintype.card α)) :
    f (descOrderEquiv f k) ≤ g (descOrderEquiv g k) :=
  descOrderEquiv_le_of_le_comp_equiv (Equiv.refl α) hfg k

/-- Sorted descending scores are invariant under permuting the domain by any equivalence `σ`. -/
theorem descOrderEquiv_comp_equiv (f : α → ℝ) (σ : α ≃ α) (k : Fin (Fintype.card α)) :
    (f ∘ σ) (descOrderEquiv (f ∘ σ) k) = f (descOrderEquiv f k) :=
  le_antisymm
    (descOrderEquiv_le_of_le_comp_equiv σ (fun _ => le_rfl) k)
    (descOrderEquiv_le_of_le_comp_equiv σ.symm (fun x => by simp) k)

/-- Scaling a score function by `c > 0` leaves the canonical descending order unchanged. -/
theorem descOrderEquiv_const_mul (f : α → ℝ) {c : ℝ} (hc : 0 < c) :
    descOrderEquiv (fun x => c * f x) = descOrderEquiv f :=
  (descOrderEquiv_eq_iff _ _).mpr
    ⟨fun _ _ hij => mul_le_mul_of_nonneg_left (antitone_comp_descOrderEquiv f hij) hc.le,
     fun _ _ hij heq => descOrderEquiv_lt_of_eq f hij (mul_left_cancel₀ hc.ne' heq)⟩

/-- Prefix stability under lowering one coordinate: if `f' = update f i x` with `x < f i`, then
every rank `k` strictly before `i`'s original rank holds the exact same element under `f'`, and
`i`'s new rank is at least its original rank. -/
theorem descOrderEquiv_update_prefix_eq {f : α → ℝ} {i : α} {x : ℝ} (hxi : x < f i) :
    let e := descOrderEquiv f
    let e' := descOrderEquiv (Function.update f i x)
    (∀ k : Fin (Fintype.card α), k < e.symm i → e' k = e k) ∧
      e.symm i ≤ e'.symm i := by
  classical
  intro e e'
  set f' := Function.update f i x
  have hprefix (k : Fin (Fintype.card α)) (hk : k < e.symm i) : e' k = e k := by
    have ha_ne : e k ≠ i := fun h => hk.ne (h ▸ (e.symm_apply_apply k).symm)
    have hfa_ge : f i ≤ f (e k) := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, e] using
        antitone_comp_descOrderEquiv f hk.le
    have hrank : e'.symm (e k) = k := Fin.ext <| (descOrderEquiv_symm_val f' (e k)).trans <|
      (congrArg Finset.card (Finset.filter_congr fun y _ => by
        rcases eq_or_ne y i with rfl | hyi
        · have hnot' : ¬ descRel f' y (e k) := by
            rintro (hlt | ⟨heq, _⟩) <;>
              simp only [f', Function.update_self, Function.update_of_ne ha_ne] at * <;> linarith
          have hnot : ¬ descRel f y (e k) := fun hrel =>
            not_le.2 hk (by simpa only [le_iff_descRel f, e, Equiv.apply_symm_apply] using hrel)
          simp only [hnot', hnot, false_and]
        · simp only [descRel, f', Function.update_of_ne hyi, Function.update_of_ne ha_ne])).trans <|
      (descOrderEquiv_symm_val f (e k)).symm.trans (by simp only [e, Equiv.symm_apply_apply])
    simpa only [Equiv.apply_symm_apply] using congrArg e' hrank.symm
  exact ⟨hprefix, not_lt.1 fun hlt => hlt.ne <|
    (e.symm_apply_apply _).symm.trans
      (congrArg e.symm ((hprefix (e'.symm i) hlt).symm.trans (e'.apply_symm_apply i)))⟩

/-- Lowering one coordinate `f i` to `x < f i` preserves the sorted score at every rank strictly
before `i`'s original rank. -/
theorem descOrderEquiv_update_prefix_apply {f : α → ℝ} {i : α} {x : ℝ} (hxi : x < f i)
    {k : Fin (Fintype.card α)} (hk : k < (descOrderEquiv f).symm i) :
    (Function.update f i x ∘ descOrderEquiv (Function.update f i x)) k =
      (f ∘ descOrderEquiv f) k := by
  have hne : descOrderEquiv f k ≠ i := fun h =>
    hk.ne (by rw [← h, (descOrderEquiv f).symm_apply_apply])
  simp only [Function.comp_apply, (descOrderEquiv_update_prefix_eq hxi).1 k hk,
    Function.update_of_ne hne]

end DescSort

/-! ### Makespan Lower Bound `T_j` and `T_LB` (Lemma 12.3, p. 306) -/

section SortedLowerBound

variable {m n : ℕ}

/-- Prefix sum of sorted job weights `∑_{k ≤ j} p k`. -/
@[expose] def jobPrefix (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ k : Fin n with k ≤ j, p k

/-- Strict prefix sum of sorted job weights `∑_{k < j} p k`. -/
@[expose] def jobBefore (p : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ k : Fin n with k < j, p k

/-- Prefix sum of sorted machine speeds `∑_{l ≤ i} s l`. -/
@[expose] def speedPrefix (s : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ l : Fin m with l ≤ i, s l

/-- Strict prefix sum of sorted machine speeds `∑_{l < i} s l`. -/
@[expose] def speedBefore (s : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ l : Fin m with l < i, s l

private theorem sum_le_eq_sum_lt_add {k : ℕ} (f : Fin k → ℝ) (a : Fin k) :
    (∑ r : Fin k with r ≤ a, f r) = (∑ r : Fin k with r < a, f r) + f a := by
  rw [show (Finset.univ.filter fun r : Fin k => r ≤ a) =
      insert a (Finset.univ.filter fun r : Fin k => r < a) from Finset.ext fun r => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          le_iff_eq_or_lt],
    Finset.sum_insert (by simp), add_comm]

/-- Closed job prefix sum splits as the strict prefix sum plus `p j`. -/
theorem jobPrefix_eq_jobBefore_add (p : Fin n → ℝ) (j : Fin n) :
    jobPrefix p j = jobBefore p j + p j :=
  sum_le_eq_sum_lt_add p j

/-- Closed speed prefix sum splits as the strict prefix sum plus `s i`. -/
theorem speedPrefix_eq_speedBefore_add (s : Fin m → ℝ) (i : Fin m) :
    speedPrefix s i = speedBefore s i + s i :=
  sum_le_eq_sum_lt_add s i

/-- Strict job prefix sum is nonnegative when all job weights are nonnegative. -/
theorem jobBefore_nonneg {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) (j : Fin n) :
    0 ≤ jobBefore p j :=
  Finset.sum_nonneg fun k _ => hp k

/-- Closed speed prefix sum is strictly positive when all speeds are positive. -/
theorem speedPrefix_pos {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) (i : Fin m) :
    0 < speedPrefix s i :=
  Finset.sum_pos (fun l _ => hs l) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩

/-- Strict speed prefix sum is nonnegative when all speeds are nonnegative. -/
theorem speedBefore_nonneg {s : Fin m → ℝ} (hs : ∀ i, 0 ≤ s i) (i : Fin m) :
    0 ≤ speedBefore s i :=
  Finset.sum_nonneg fun l _ => hs l

private theorem sum_le_le_sum_lt_of_lt {k : ℕ} {f : Fin k → ℝ} (hf : ∀ r, 0 ≤ f r)
    {a b : Fin k} (h : a < b) :
    (∑ r : Fin k with r ≤ a, f r) ≤ ∑ r : Fin k with r < b, f r :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun r hr => Finset.mem_filter.mpr
      ⟨Finset.mem_univ r, lt_of_le_of_lt (Finset.mem_filter.mp hr).2 h⟩)
    fun r _ _ => hf r

/-- For `j₁ < j₂`, `jobPrefix p j₁ ≤ jobBefore p j₂`. -/
theorem jobPrefix_le_jobBefore_of_lt {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {j₁ j₂ : Fin n} (h : j₁ < j₂) : jobPrefix p j₁ ≤ jobBefore p j₂ :=
  sum_le_le_sum_lt_of_lt hp h

/-- For `i₁ < i₂`, `speedPrefix s i₁ ≤ speedBefore s i₂`. -/
theorem speedPrefix_le_speedBefore_of_lt {s : Fin m → ℝ} (hs : ∀ i, 0 ≤ s i)
    {i₁ i₂ : Fin m} (h : i₁ < i₂) : speedPrefix s i₁ ≤ speedBefore s i₂ :=
  sum_le_le_sum_lt_of_lt hs h

/-- Per-job lower bound estimate `T_j = min_i max (p j / s i) (jobPrefix p j / speedPrefix s i)`
([Lavi2007], §12.2.1, equation (12.2), p. 306). -/
@[expose] noncomputable def jobLB [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) (j : Fin n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i : Fin m =>
    max (p j / s i) (jobPrefix p j / speedPrefix s i)

/-- Overall makespan lower bound estimate `T_LB = max_j T_j` (`0` when `n = 0`)
([Lavi2007], §12.2.1, equation (12.3), p. 306). -/
@[expose] noncomputable def makespanLB [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then Finset.univ.sup' h (jobLB p s) else 0

/-- Per-job makespan lower bound `jobLB` is nonnegative for nonnegative jobs and positive speeds. -/
theorem jobLB_nonneg [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) {s : Fin m → ℝ}
    (hs : ∀ i, 0 < s i) (j : Fin n) : 0 ≤ jobLB p s j :=
  (Finset.le_inf'_iff _ _).mpr fun i _ => le_max_of_le_left (div_nonneg (hp j) (hs i).le)

/-- Overall makespan lower bound `makespanLB` is nonnegative. -/
theorem makespanLB_nonneg [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) {s : Fin m → ℝ}
    (hs : ∀ i, 0 < s i) : 0 ≤ makespanLB p s := by
  unfold makespanLB
  split_ifs with h
  exacts [(jobLB_nonneg hp hs h.choose).trans (Finset.le_sup' (jobLB p s) h.choose_spec), le_rfl]

/-- Every per-job estimate `jobLB p s j` is at most `makespanLB p s`. -/
theorem jobLB_le_makespanLB [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) (j : Fin n) :
    jobLB p s j ≤ makespanLB p s := by
  rw [makespanLB, dite_eq_left ⟨j, Finset.mem_univ j⟩]
  exact Finset.le_sup' (jobLB p s) (Finset.mem_univ j)

/-- Every job `j` attains `jobLB p s j ≤ makespanLB p s` at some sorted machine `i`. -/
theorem exists_jobLB_minimizer [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) (j : Fin n) :
    ∃ i : Fin m, p j / s i ≤ makespanLB p s ∧ jobPrefix p j / speedPrefix s i ≤ makespanLB p s := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun k : Fin m => max (p j / s k) (jobPrefix p j / speedPrefix s k))
  have hle := hi.symm.trans_le (jobLB_le_makespanLB p s j)
  exact ⟨i, (le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩

/-- **Lemma 12.5 (part 1: total capacity suffices)** ([Lavi2007], §12.2.1, p. 307):
there is enough space to fractionally assign all jobs: `∑ j, p j ≤ T_LB * ∑ i, s i`. -/
theorem sum_jobs_le_makespanLB_mul_sum_speeds [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s : Fin m → ℝ} (hs : ∀ i, 0 < s i) :
    ∑ j : Fin n, p j ≤ makespanLB p s * ∑ i : Fin m, s i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa only [Finset.univ_eq_empty, Finset.sum_empty] using
      mul_nonneg (makespanLB_nonneg hp hs) (Finset.sum_nonneg fun i _ => (hs i).le)
  · obtain ⟨i, _, hi⟩ := exists_jobLB_minimizer p s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    have hlast : jobPrefix p ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = ∑ k : Fin n, p k :=
      Finset.sum_congr (Finset.filter_true_of_mem fun k _ => Nat.le_sub_one_of_lt k.isLt)
        fun _ _ => rfl
    exact (hlast ▸ (div_le_iff₀ (speedPrefix_pos hs i)).1 hi).trans
      (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun l _ _ => (hs l).le)
        (makespanLB_nonneg hp hs))

/-- Work form of the fractional **Lemma 12.3** ([Lavi2007], §12.2.1, p. 306): if `y j i ≥ 0`
assigns each sorted job `j` (`∑ i, y j i = p j`) only to machines with `p j / s i ≤ T` and loads
every machine `i` by at most `T * s i`, then `makespanLB p s ≤ T`. -/
theorem makespanLB_le_of_workFeasible [NeZero m] {p : Fin n → ℝ}
    (hp_anti : Antitone p) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {T : ℝ} (y : Fin n → Fin m → ℝ)
    (hy_nonneg : ∀ j i, 0 ≤ y j i) (hy_sum : ∀ j, ∑ i, y j i = p j)
    (hy_job : ∀ j i, 0 < y j i → p j / s i ≤ T)
    (hy_load : ∀ i, ∑ j, y j i ≤ T * s i) :
    makespanLB p s ≤ T := by
  have hp (j : Fin n) : 0 ≤ p j := hy_sum j ▸ Finset.sum_nonneg fun i _ => hy_nonneg j i
  have hT0 : 0 ≤ T := nonneg_of_mul_nonneg_left
    ((Finset.sum_nonneg fun j _ => hy_nonneg j 0).trans (hy_load 0)) (hs 0)
  unfold makespanLB
  split_ifs with hne
  swap
  · exact hT0
  refine Finset.sup'_le _ _ fun j _ => by_contra fun hlt => ?_
  let S : Finset (Fin m) := Finset.univ.filter fun i => p j / s i ≤ T
  have hS_ne : S.Nonempty := (hp j).eq_or_lt.elim
    (fun h0 => ⟨0, Finset.mem_filter.2
      ⟨Finset.mem_univ 0, by simpa only [← h0, zero_div] using hT0⟩⟩)
    fun hpos =>
      let ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
        (g := y j) (by simpa only [Finset.sum_const_zero, hy_sum j] using hpos)
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hy_job j i hi⟩⟩
  let i₀ : Fin m := S.max' hS_ne
  have hpref_gt : T < jobPrefix p j / speedPrefix s i₀ :=
    (lt_max_iff.1 ((lt_of_not_ge hlt).trans_le (Finset.inf'_le _ (Finset.mem_univ i₀))))
      |>.resolve_left (not_lt.2 (Finset.mem_filter.1 (S.max'_mem hS_ne)).2)
  exact hpref_gt.not_ge ((div_le_iff₀ (speedPrefix_pos hs i₀)).2 <|
    (Finset.sum_congr rfl fun k hk => (hy_sum k).symm.trans
      (Finset.sum_subset (Finset.filter_subset (fun i => i ≤ i₀) Finset.univ)
        fun i _ hi => by_contra fun hne0 =>
        (lt_of_lt_of_le (not_le.1 fun hle => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hle⟩))
          (S.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_univ i,
            (div_le_div_of_nonneg_right (hp_anti (Finset.mem_filter.1 hk).2) (hs i).le).trans
              (hy_job k i ((hy_nonneg k i).lt_of_ne' hne0))⟩))).ne rfl).symm).trans_le <|
    Finset.sum_comm.trans_le <|
    (Finset.sum_le_sum fun i _ => (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun k _ _ => hy_nonneg k i).trans (hy_load i)).trans_eq
      (Finset.mul_sum ..).symm)

/-- **Fractional Lemma 12.3** ([Lavi2007], §12.2.1, p. 306): for sorted nonnegative job weights
`p` and sorted positive speeds `s`, any feasible fractional schedule `x` with makespan at most `T`
and per-job ratio `p j / s i ≤ T` on its support satisfies `makespanLB p s ≤ T`. -/
theorem makespanLB_le_of_fracFeasible [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hp_anti : Antitone p) {s : Fin m → ℝ} (hs : ∀ i, 0 < s i)
    {T : ℝ} (hT0 : 0 ≤ T) (x : Fin n → Fin m → ℝ)
    (hx_nonneg : ∀ j i, 0 ≤ x j i) (hx_sum : ∀ j, ∑ i, x j i = 1)
    (hx_job : ∀ j i, 0 < x j i → p j / s i ≤ T)
    (hx_load : ∀ i, (∑ j, x j i * p j) / s i ≤ T) :
    makespanLB p s ≤ T :=
  let _ := hT0
  makespanLB_le_of_workFeasible hp_anti hs (fun j i => x j i * p j)
    (fun j i => mul_nonneg (hx_nonneg j i) (hp j))
    (fun j => by rw [← Finset.sum_mul, hx_sum j, one_mul])
    (fun j i h => hx_job j i (pos_of_mul_pos_left h (hp j)))
    (fun i => (div_le_iff₀ (hs i)).mp (hx_load i))

/-- Homogeneity of `makespanLB`: scaling all speeds by `α > 0` divides `makespanLB` by `α`. -/
theorem makespanLB_const_mul [NeZero m] (p : Fin n → ℝ) (s : Fin m → ℝ) {α : ℝ} (hα : 0 < α) :
    makespanLB p (fun i => α * s i) = makespanLB p s / α := by
  have hmono : Monotone (· / α) := fun _ _ h => div_le_div_of_nonneg_right h hα.le
  have hjob (j : Fin n) : jobLB p (fun i => α * s i) j = jobLB p s j / α := by
    simpa only [jobLB, Function.comp_def,
      show ∀ i, speedPrefix (fun l => α * s l) i = α * speedPrefix s i from
        fun _ => (Finset.mul_sum ..).symm,
      div_mul_eq_div_div_swap, ← hmono.map_max] using
      (Finset.apply_inf'_eq_inf'_comp Finset.univ_nonempty (· / α)
        fun _ _ => hmono.map_min).symm
  dsimp only [makespanLB]
  split_ifs with hne
  · simpa only [Function.comp_def, hjob] using
      (Finset.apply_sup'_eq_sup'_comp hne (· / α) (fun _ _ => hmono.map_max) (f := jobLB p s)).symm
  · exact (zero_div α).symm

/-- Antitonicity of `makespanLB` in speeds: decreasing speeds pointwise cannot decrease
`makespanLB`. -/
theorem makespanLB_anti_of_le [NeZero m] {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j)
    {s₁ s₂ : Fin m → ℝ} (hs₁ : ∀ i, 0 < s₁ i) (hle : ∀ i, s₁ i ≤ s₂ i) :
    makespanLB p s₂ ≤ makespanLB p s₁ := by
  dsimp only [makespanLB]
  split_ifs with hne
  exacts [Finset.sup'_le _ _ fun j _ =>
      (Finset.le_inf' Finset.univ_nonempty _ fun i _ =>
        (Finset.inf'_le _ (Finset.mem_univ i)).trans <|
          max_le_max (div_le_div_of_nonneg_left (hp j) (hs₁ i) (hle i))
            (div_le_div_of_nonneg_left (Finset.sum_nonneg fun k _ => hp k) (speedPrefix_pos hs₁ i)
              (Finset.sum_le_sum fun l _ => hle l)) : jobLB p s₂ j ≤ jobLB p s₁ j).trans
        (Finset.le_sup' (jobLB p s₁) (Finset.mem_univ j)), le_rfl]

private theorem eq_zero_or_exists_max_pos {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) :
    (∀ j, p j = 0) ∨ ∃ jStar : Fin n, 0 < p jStar ∧ ∑ j : Fin n, p j = jobPrefix p jStar := by
  let posJobs : Finset (Fin n) := Finset.univ.filter fun j => 0 < p j
  by_cases hne : posJobs.Nonempty
  · exact Or.inr ⟨posJobs.max' hne, (Finset.mem_filter.1 (posJobs.max'_mem hne)).2,
      (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => by_contra fun hne0 =>
        (lt_of_lt_of_le (not_le.1 fun hle => hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hle⟩))
          (posJobs.le_max' j
            (Finset.mem_filter.2 ⟨Finset.mem_univ j, (hp j).lt_of_ne' hne0⟩))).ne rfl).symm⟩
  · exact Or.inl fun j => le_antisymm
      (not_lt.1 fun hpos => hne ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hpos⟩⟩) (hp j)

end SortedLowerBound

section UnsortedLowerBound

/-- Reducing `IsAntitoneWork` in positive unit costs `c` to monotonicity in positive speeds
`s = fun k => (c k)⁻¹` under lowering a single machine's speed. -/
theorem isAntitoneWork_of_inv_mono {M : Type*} [DecidableEq M] {g : (M → ℝ) → M → ℝ}
    (hmono : ∀ ⦃s : M → ℝ⦄, (∀ m, 0 < s m) → ∀ (i : M) {x : ℝ}, 0 < x → x < s i →
      g (Function.update s i x) i ≤ g s i) :
    IsAntitoneWork (fun c => g fun k => (c k)⁻¹) := fun c hc i a ha b hb hab =>
  hab.eq_or_lt.elim (fun h => h ▸ le_rfl) fun hlt => by
    have hsb : (fun k => (Function.update c i b k)⁻¹) =
        Function.update (fun k => (Function.update c i a k)⁻¹) i b⁻¹ := funext fun k => by
      rcases eq_or_ne k i with rfl | hne <;> simp [Function.update_of_ne, *]
    simpa only [hsb] using hmono (fun k => inv_pos.2 (update_mem_posCosts hc i ha k)) i
      (inv_pos.2 hb) (by simpa only [Function.update_self] using inv_strictAnti₀ ha hlt)

/-- Reindexing machine work under job and machine sorting equivalences `eJ` and `eM`. -/
theorem work_comp_equiv {M J : Type*} [DecidableEq M] [Fintype M] [Fintype J]
    (w : J → ℝ) (eJ : Fin (Fintype.card J) ≃ J) (eM : Fin (Fintype.card M) ≃ M)
    (f : Fin (Fintype.card J) → Fin (Fintype.card M)) (i : M) :
    work w (fun j => eM (f (eJ.symm j))) i =
      ∑ j : Fin (Fintype.card J) with f j = eM.symm i, (w ∘ eJ) j := by
  rw [work]
  refine (Finset.sum_equiv eJ (fun j => ?_) fun _ _ => rfl).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eJ.symm_apply_apply]
  exact ⟨fun h => by rw [h, eM.apply_symm_apply], fun h => by rw [← h, eM.symm_apply_apply]⟩

/-- Scaling comparison for unsorted speed profiles: if `γ * f ≤ g` pointwise (`γ > 0`), then
`makespanLB` on sorted `g` is at most `makespanLB` on sorted `f` divided by `γ`. -/
theorem makespanLB_le_div_of_mul_le {M : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    {n : ℕ} {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) {f g : M → ℝ}
    (hf : ∀ m, 0 < f m) {γ : ℝ} (hγ : 0 < γ) (hfg : ∀ m, γ * f m ≤ g m) :
    haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    makespanLB p (g ∘ descOrderEquiv g) ≤ makespanLB p (f ∘ descOrderEquiv f) / γ := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  rw [← makespanLB_const_mul p (f ∘ descOrderEquiv f) hγ]
  refine makespanLB_anti_of_le hp (fun k => mul_pos hγ (hf (descOrderEquiv f k))) fun k => ?_
  simpa only [Function.comp_apply, descOrderEquiv_const_mul f hγ] using
    descOrderEquiv_mono_of_le hfg k

/-- Unsorted makespan lower bound `T_LB(w, c)` for arbitrary finite linearly ordered machine and
job types, computed on the canonical descending orderings of `w` and `s i = (c i)⁻¹`. -/
@[expose] noncomputable def makespanLBOf {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] (w : J → ℝ) (c : M → ℝ) : ℝ :=
  haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  makespanLB (w ∘ descOrderEquiv w) (fun i => (c (descOrderEquiv (fun k => (c k)⁻¹) i))⁻¹)

/-- **Lemma 12.3** ([Lavi2007], §12.2.1, p. 306): for any nonnegative job weights `w` and positive
unit costs `c`, `makespanLBOf w c ≤ optRelatedMakespan w c`. -/
theorem makespanLBOf_le_optRelatedMakespan {M J : Type*} [Fintype M] [LinearOrder M] [Nonempty M]
    [Fintype J] [LinearOrder J] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {c : M → ℝ} (hc : c ∈ posCosts) :
    makespanLBOf w c ≤ optRelatedMakespan w c := by
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty (α := J → M)) (fun a => relatedMakespan w c a)
  rw [optRelatedMakespan, ha]
  set eM := descOrderEquiv fun k => (c k)⁻¹
  set eJ := descOrderEquiv w
  refine makespanLB_le_of_workFeasible (antitone_comp_descOrderEquiv w)
    (fun i => inv_pos.2 (hc (eM i))) (fun j i => if a (eJ j) = eM i then w (eJ j) else 0)
    (fun j _ => by
      split_ifs
      exacts [hw (eJ j), le_rfl])
    (fun j => (Equiv.sum_comp eM fun m => if a (eJ j) = m then w (eJ j) else 0).trans (by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Function.comp_apply, eJ]))
    (fun j i hpos => by
      have heq : a (eJ j) = eM i := by_contra fun hne => (ite_eq_right hne ▸ hpos).false
      rw [Function.comp_apply, div_inv_eq_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => hw k)
        (Finset.mem_filter.2 ⟨Finset.mem_univ (eJ j), heq⟩)) (hc (eM i)).le).trans
        (cost_mul_work_le_relatedMakespan w c a (eM i)))
    fun i => by
      rw [← Finset.sum_filter,
        Finset.sum_equiv eJ (t := Finset.univ.filter fun j => a j = eM i)
          (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) fun _ _ => rfl,
        ← div_eq_mul_inv, le_div_iff₀' (hc (eM i))]
      exact cost_mul_work_le_relatedMakespan w c a (eM i)

/-- Shared large-cost threshold bound for both `fracWork` (`α = 1`) and `aasWork` (`α = 2 / 5`):
with at least two machines, there is a finite threshold `C` such that for any `x > C`, we have
`0 < x`, `α⁻¹ * c r < x` for all `r`, and any positive virtual speed vector `v` with `v i ≤ x⁻¹`
and `α * (c r)⁻¹ ≤ v r` (`r ≠ i`) places all job weight before machine `i`. -/
theorem exists_largeCost_sum_jobs_le_makespanLB_mul_speedBefore
    {M : Type*} [Fintype M] [LinearOrder M] [Nontrivial M] {n : ℕ}
    {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) {c : M → ℝ} (hc : c ∈ posCosts) (i : M)
    {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, ∀ x : ℝ, C < x → 0 < x ∧ (∀ r : M, α⁻¹ * c r < x) ∧
      ∀ v : M → ℝ, (∀ m, 0 < v m) → v i ≤ x⁻¹ →
        (∀ r, r ≠ i → α * (c r)⁻¹ ≤ v r) →
        haveI : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
        ∑ j, p j ≤ makespanLB p (v ∘ descOrderEquiv v) *
          speedBefore (v ∘ descOrderEquiv v) ((descOrderEquiv v).symm i) := by
  set cMax := Finset.univ.sup' Finset.univ_nonempty c
  have hxr_of {x : ℝ} (hx : α⁻¹ * cMax < x) (r : M) : α⁻¹ * c r < x :=
    (mul_le_mul_of_nonneg_left (Finset.le_sup' c (Finset.mem_univ r)) (inv_pos.2 hα).le).trans_lt hx
  rcases eq_zero_or_exists_max_pos hp with hp0 | ⟨jStar, hjStar_pos, hP_eq⟩
  · refine ⟨α⁻¹ * cMax, fun x hx =>
      ⟨(mul_pos (inv_pos.2 hα) (hc i)).trans (hxr_of hx i), hxr_of hx, fun v hv _ _ => ?_⟩⟩
    have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
    rw [Finset.sum_eq_zero fun j _ => hp0 j]
    exact mul_nonneg (makespanLB_nonneg hp fun r => hv (descOrderEquiv v r))
      (speedBefore_nonneg (fun r => (hv (descOrderEquiv v r)).le) _)
  obtain ⟨k₀, hk₀⟩ := exists_ne i
  set T0 := (∑ j, p j) * (α⁻¹ * c k₀)
  refine ⟨max (α⁻¹ * cMax) (T0 / p jStar), fun x hx => ?_⟩
  have hx_r : ∀ r : M, α⁻¹ * c r < x := hxr_of ((le_max_left _ _).trans_lt hx)
  refine ⟨(mul_pos (inv_pos.2 hα) (hc i)).trans (hx_r i), hx_r, fun v hv hvi hvr => ?_⟩
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  set ev := descOrderEquiv v
  have hjobLB : jobLB p (v ∘ ev) jStar ≤ T0 := by
    have hpos_vk : 0 < α * (c k₀)⁻¹ := mul_pos hα (inv_pos.2 (hc k₀))
    have hdiv (a : ℝ) : a / (α * (c k₀)⁻¹) = a * (α⁻¹ * c k₀) := by
      rw [div_eq_mul_inv, mul_inv, inv_inv]
    refine (Finset.inf'_le _ (Finset.mem_univ (ev.symm k₀))).trans (max_le
      (by simpa only [Function.comp_apply, Equiv.apply_symm_apply, hdiv] using
          (div_le_div_of_nonneg_left hjStar_pos.le hpos_vk (hvr k₀ hk₀)).trans <|
            (hdiv _).trans_le <| mul_le_mul_of_nonneg_right
              (by linarith [hP_eq, jobPrefix_eq_jobBefore_add p jStar, jobBefore_nonneg hp jStar])
              (mul_pos (inv_pos.2 hα) (hc k₀)).le)
      (hP_eq ▸ (div_le_div_of_nonneg_left (Finset.sum_nonneg fun j _ => hp j) hpos_vk (by
          rw [speedPrefix_eq_speedBefore_add, Function.comp_apply, ev.apply_symm_apply]
          linarith [hvr k₀ hk₀,
            speedBefore_nonneg (s := v ∘ ev) (fun l => (hv (ev l)).le) (ev.symm k₀)])).trans_eq
        (hdiv _)))
  obtain ⟨rMin, -, hrMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    fun r : Fin (Fintype.card M) =>
      max (p jStar / (v ∘ ev) r) (jobPrefix p jStar / speedPrefix (v ∘ ev) r)
  have hrMin_lt : rMin < ev.symm i := not_le.1 fun hge =>
    not_lt.2 ((div_le_div_of_nonneg_left hjStar_pos.le (hv (ev rMin)) (by
      simpa only [Function.comp_apply, ev, Equiv.apply_symm_apply] using
        antitone_comp_descOrderEquiv v hge)).trans
      ((le_max_left _ _).trans (hrMin.symm.trans_le hjobLB))) <|
      ((div_lt_iff₀ hjStar_pos).1 ((le_max_right _ _).trans_lt hx)).trans_le <| by
        rw [mul_comm, ← div_inv_eq_mul]
        exact div_le_div_of_nonneg_left hjStar_pos.le (hv i) hvi
  exact (hP_eq ▸ (div_le_iff₀ (speedPrefix_pos (fun r => hv (ev r)) rMin)).1
      ((le_max_right _ _).trans (hrMin.symm.trans_le (jobLB_le_makespanLB p (v ∘ ev) jStar)))).trans
    (mul_le_mul_of_nonneg_left (speedPrefix_le_speedBefore_of_lt (fun r => (hv (ev r)).le) hrMin_lt)
      (makespanLB_nonneg hp fun r => hv (ev r)))

end UnsortedLowerBound

end Cslib.GameTheory.Mechanism.RelatedScheduling
