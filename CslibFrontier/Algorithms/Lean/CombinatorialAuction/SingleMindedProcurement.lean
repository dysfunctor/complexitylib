/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.SetCover.Greedy
public import CslibFrontier.GameTheory.Mechanism.Frugality
public import Mathlib.Data.Finset.Sort
import CslibFrontier.Foundations.Data.List.ArgMin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Greedy set-cover procurement mechanism for single-minded suppliers

This module formalizes the mechanism-design and approximation step of Exercise 11.9(b) of
[BlumrosenNisan2007] (Chapter 11, p. 299); it is **not** a machine-level polynomial-time theorem
(the polynomial-time clause of Exercise 11.9(b) remains open under issue `#7789`). It builds
directly on the weighted set-cover greedy algorithm in `Cslib.Algorithms.Lean.SetCover` (which
covers part (a), the `(1 + log m)`-approximation bound) and the procurement mechanism framework in
`Cslib.GameTheory.Mechanism.Frugality`.

## Precision notes on the printed source

1. **Printed `argmax` typo in Exercise 11.9(a) (p. 299):** [BlumrosenNisan2007] prints
   `j ∈ argmax_k v_k / |R ∩ S_k|` in the greedy loop for minimizing total procurement cost; this
   should be `argmin_k v_k / |R ∩ S_k|` (minimizing cost per newly covered item, as implemented by
   `SetCover.bestSet` and `SetCover.greedy`).
2. **No-monopoly assumption for finite critical payments:** if some supplier `i` is the unique
   supplier covering some element `a ∈ U`, then `i` is selected by `SetCover.greedy` for every
   cost bid `z ≥ 0` and no finite critical payment exists. Under the monopoly-free condition
   `IsMonopolyFree (setCoverFamily S U)` (every `N \ {i}` still covers `U`), every winning
   supplier has a finite, explicitly computable critical payment `greedyCriticalValue`.
3. **No machine-level running-time claim:** the greedy allocation and critical-payment rules are
   pure Lean functions; machine polynomial-time complexity remains open under issue `#7789`.

## Main definitions

* `Cslib.Algorithms.Lean.CombinatorialAuction.setCoverFamily`: the feasible family of subsets
  `C ⊆ N` covering `U` via `S`.
* `Cslib.Algorithms.Lean.CombinatorialAuction.greedyCriticalValueLoop`,
  `Cslib.Algorithms.Lean.CombinatorialAuction.greedyCriticalValue`: explicit critical-value payment
  for supplier `i`, computed as the maximum of `|S i ∩ R| * (w j / |S j ∩ R|)` over rounds `(R, j)`
  of `SetCover.greedy` run without supplier `i`.
* `Cslib.Algorithms.Lean.CombinatorialAuction.greedyProcurementMechanism`: the greedy
  `ProcurementMechanism N (setCoverFamily S U)` paying `greedyCriticalValue` to winning suppliers
  and `0` to losers.

## Main results

* `Cslib.Algorithms.Lean.CombinatorialAuction.mem_greedy_of_le_of_subset`,
  `Cslib.Algorithms.Lean.CombinatorialAuction.mem_greedy_of_le`: bundle-and-cost monotonicity and
  cost monotonicity of `SetCover.greedy`.
* `Cslib.Algorithms.Lean.CombinatorialAuction.mem_greedy_of_lt_greedyCriticalValue`,
  `Cslib.Algorithms.Lean.CombinatorialAuction.notMem_greedy_of_greedyCriticalValue_lt`,
  `Cslib.Algorithms.Lean.CombinatorialAuction.sSup_winningBids_eq_greedyCriticalValue`: exact
  threshold and supremum characterization of `greedyCriticalValue`.
* `Cslib.Algorithms.Lean.CombinatorialAuction.greedyProcurementMechanism_isDSIC`,
  `Cslib.Algorithms.Lean.CombinatorialAuction.greedyProcurementMechanism_isIR`,
  `Cslib.Algorithms.Lean.CombinatorialAuction.greedyProcurementMechanism_losersPaidZero`:
  truthfulness, individual rationality, and loser-zero-payment normalization (**Exercise 11.9(b)**,
  [BlumrosenNisan2007], p. 299).
* `Cslib.Algorithms.Lean.CombinatorialAuction.greedyProcurementMechanism_isDSIC_bundle`:
  truthfulness extends to single-minded suppliers that may also under-report any deliverable
  sub-bundle `S' ⊆ S i`.
* `Cslib.Algorithms.Lean.CombinatorialAuction.greedyProcurementMechanism_cost_le_harmonic_mul`,
  `Cslib.Algorithms.Lean.CombinatorialAuction.greedyProcurementMechanism_cost_le_one_add_log_mul`:
  `H(|U|)` and `(1 + log |U|)` cost-approximation guarantees reused from `SetCover.Greedy`.

## References

* [L. Blumrosen and N. Nisan, *Combinatorial Auctions*][BlumrosenNisan2007], Chapter 11,
  Exercise 11.9, p. 299.
-/

public section

namespace Cslib.Algorithms.Lean.CombinatorialAuction

open Finset
open Cslib.Algorithms.Lean.SetCover
open Cslib.GameTheory.Mechanism.Frugality

/-! ### List `argmin` perturbation lemmas -/

section ArgminHelpers

private theorem idxOf_filter_le_iff {α : Type*} [DecidableEq α] {l : List α} {p : α → Bool}
    {a b : α} (hpa : p a = true) (hpb : p b = true) :
    (l.filter p).idxOf a ≤ (l.filter p).idxOf b ↔ l.idxOf a ≤ l.idxOf b := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases hpx : p x
    · have hxa : x ≠ a := fun h => by simp [h, hpa] at hpx
      have hxb : x ≠ b := fun h => by simp [h, hpb] at hpx
      simp [hpx, hxa, hxb, ih]
    · simp only [List.filter_cons, hpx, ↓reduceIte]
      rcases eq_or_ne x a with rfl | hxa
      · simp
      · rcases eq_or_ne x b with rfl | hxb
        · simp [hxa]
        · simp [hxa, hxb, ih]

/-- When candidate `i` becomes at least as eligible and no costlier, while all other candidates
keep identical eligibility and cost, `i` winning implies `i` still wins. -/
private theorem argmin_filter_update_eq_self {α β : Type*} [LinearOrder β]
    {J : List α} {p₁ p₂ : α → Bool} {f₁ f₂ : α → β} {i : α}
    (hp_ne : ∀ k ≠ i, p₁ k = p₂ k) (hf_ne : ∀ k ≠ i, f₁ k = f₂ k)
    (hp_i : p₁ i = true → p₂ i = true) (hf_i : p₁ i = true → f₂ i ≤ f₁ i)
    (h1 : (J.filter p₁).argmin f₁ = some i) :
    (J.filter p₂).argmin f₂ = some i := by
  classical
  obtain ⟨hi1, hmin1, hidx1⟩ := List.argmin_eq_some_iff.mp h1
  obtain ⟨hiJ, hpi1⟩ := List.mem_filter.mp hi1
  have hpi2 : p₂ i = true := hp_i hpi1
  have hfi : f₂ i ≤ f₁ i := hf_i hpi1
  refine List.argmin_eq_some_iff.mpr ⟨List.mem_filter.mpr ⟨hiJ, hpi2⟩, ?_, ?_⟩
  · intro a ha2
    by_cases hai : a = i
    · exact hai ▸ le_rfl
    · obtain ⟨haJ, hpa2⟩ := List.mem_filter.mp ha2
      have ha1 : a ∈ J.filter p₁ := List.mem_filter.mpr ⟨haJ, (hp_ne a hai).trans hpa2⟩
      exact hfi.trans ((hmin1 a ha1).trans_eq (hf_ne a hai))
  · intro a ha2 hle
    by_cases hai : a = i
    · exact hai ▸ le_rfl
    · obtain ⟨haJ, hpa2⟩ := List.mem_filter.mp ha2
      have hpa1 : p₁ a = true := (hp_ne a hai).trans hpa2
      have ha1 : a ∈ J.filter p₁ := List.mem_filter.mpr ⟨haJ, hpa1⟩
      have hle1 : f₁ a ≤ f₁ i := (hf_ne a hai).le.trans (hle.trans hfi)
      exact (idxOf_filter_le_iff hpi2 hpa2).mpr
        ((idxOf_filter_le_iff hpi1 hpa1).mp (hidx1 a ha1 hle1))

/-- When all candidates other than `i` keep identical eligibility and cost, another candidate
`j ≠ i` winning implies either `i` or `j` wins after the update. -/
private theorem argmin_filter_update_eq_self_or_of_ne {α β : Type*} [LinearOrder β]
    {J : List α} {p₁ p₂ : α → Bool} {f₁ f₂ : α → β} {i j : α}
    (hp_ne : ∀ k ≠ i, p₁ k = p₂ k) (hf_ne : ∀ k ≠ i, f₁ k = f₂ k)
    (hji : j ≠ i) (h1 : (J.filter p₁).argmin f₁ = some j) :
    (J.filter p₂).argmin f₂ = some i ∨ (J.filter p₂).argmin f₂ = some j := by
  classical
  obtain ⟨hj1, hmin1, hidx1⟩ := List.argmin_eq_some_iff.mp h1
  obtain ⟨hjJ, hpj1⟩ := List.mem_filter.mp hj1
  have hpj2 : p₂ j = true := (hp_ne j hji).symm.trans hpj1
  have hj2 : j ∈ J.filter p₂ := List.mem_filter.mpr ⟨hjJ, hpj2⟩
  cases h2 : (J.filter p₂).argmin f₂ with
  | none => exact absurd (List.argmin_eq_none.mp h2 ▸ hj2) List.not_mem_nil
  | some m =>
    by_cases hmi : m = i
    · exact Or.inl (congrArg some hmi)
    · refine Or.inr (congrArg some ?_)
      obtain ⟨hm2, hmin2, hidx2⟩ := List.argmin_eq_some_iff.mp h2
      obtain ⟨hmJ, hpm2⟩ := List.mem_filter.mp hm2
      have hpm1 : p₁ m = true := (hp_ne m hmi).trans hpm2
      have hm1 : m ∈ J.filter p₁ := List.mem_filter.mpr ⟨hmJ, hpm1⟩
      have hle1 : f₁ m ≤ f₁ j :=
        (hf_ne m hmi).le.trans ((hmin2 j hj2).trans_eq (hf_ne j hji).symm)
      have hle2 : f₂ j ≤ f₂ m :=
        (hf_ne j hji).symm.le.trans ((hmin1 m hm1).trans_eq (hf_ne m hmi))
      have h1' : J.idxOf j ≤ J.idxOf m :=
        (idxOf_filter_le_iff hpj1 hpm1).mp (hidx1 m hm1 hle1)
      have h2' : J.idxOf m ≤ J.idxOf j :=
        (idxOf_filter_le_iff hpm2 hpj2).mp (hidx2 j hj2 hle2)
      exact (List.idxOf_inj hmJ).mp (le_antisymm h2' h1')

end ArgminHelpers

/-! ### Monotonicity of greedy set cover -/

section Monotonicity

variable {N M : Type*} [DecidableEq N] [DecidableEq M]

/-- **Bundle-and-cost monotonicity of `greedyLoop`** ([BlumrosenNisan2007], Exercise 11.9(b),
p. 299): if candidate `i` is selected by `SetCover.greedyLoop`, then weakly decreasing `i`'s cost
(while keeping it nonnegative) and weakly enlarging `i`'s bundle `S i ⊆ S'` preserves `i`'s
selection. -/
private theorem mem_greedyLoop_of_le_of_subset {S : N → Finset M} {w : N → ℝ} {J : List N}
    {i : N} {S' : Finset M} {c' : ℝ}
    (hc' : 0 ≤ c') (hle : c' ≤ w i) (hsub : S i ⊆ S') :
    ∀ {k : ℕ} {R : Finset M},
      i ∈ greedyLoop S w J k R →
      i ∈ greedyLoop (Function.update S i S') (Function.update w i c') J k R := by
  intro k
  set S₂ := Function.update S i S'
  set w₂ := Function.update w i c'
  induction k with
  | zero => intro R h; simp [greedyLoop] at h
  | succ k ih =>
    intro R h
    unfold greedyLoop at h ⊢
    cases hbest : bestSet S w J R with
    | none => rw [hbest] at h; simp at h
    | some j =>
      rw [hbest] at h
      have hp_ne : ∀ x ≠ i, decide (S x ∩ R).Nonempty = decide (S₂ x ∩ R).Nonempty :=
        fun x hx => by simp [S₂, Function.update_of_ne hx]
      have hf_ne : ∀ x ≠ i, costPerUncovered S w R x = costPerUncovered S₂ w₂ R x :=
        fun x hx => by simp [costPerUncovered, S₂, w₂, Function.update_of_ne hx]
      by_cases hji : j = i
      · subst hji
        have hbest2 : bestSet S₂ w₂ J R = some j :=
          argmin_filter_update_eq_self hp_ne hf_ne
            (fun h1 => decide_eq_true (by
              simpa [S₂] using (of_decide_eq_true h1).mono (Finset.inter_subset_inter_right hsub)))
            (fun h1 => by
              have hne : (S j ∩ R).Nonempty := of_decide_eq_true h1
              have hpos₁ : (0 : ℝ) < (S j ∩ R).card := by exact_mod_cast hne.card_pos
              have hcard_le : ((S j ∩ R).card : ℝ) ≤ (S' ∩ R).card := by
                exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hsub)
              simp only [costPerUncovered, S₂, w₂, Function.update_self]
              exact (div_le_div_of_nonneg_left hc' hpos₁ hcard_le).trans
                (div_le_div_of_nonneg_right hle hpos₁.le))
            hbest
        rw [hbest2]
        exact List.mem_cons_self
      · rcases argmin_filter_update_eq_self_or_of_ne hp_ne hf_ne hji hbest with hbest2 | hbest2
        · change bestSet S₂ w₂ J R = some i at hbest2
          rw [hbest2]
          exact List.mem_cons_self
        · change bestSet S₂ w₂ J R = some j at hbest2
          rw [hbest2]
          rcases List.mem_cons.mp h with rfl | htail
          · exact (hji rfl).elim
          · refine List.mem_cons_of_mem j ?_
            rw [show S₂ j = S j from Function.update_of_ne hji _ _]
            exact ih htail

/-- **Bundle-and-cost monotonicity of `SetCover.greedy`** ([BlumrosenNisan2007], Exercise 11.9(b),
p. 299). -/
theorem mem_greedy_of_le_of_subset {S : N → Finset M} {w : N → ℝ} {J : List N} {U : Finset M}
    {i : N} {S' : Finset M} {c' : ℝ}
    (hc' : 0 ≤ c') (hle : c' ≤ w i) (hsub : S i ⊆ S')
    (hi : i ∈ greedy S w J U) :
    i ∈ greedy (Function.update S i S') (Function.update w i c') J U :=
  mem_greedyLoop_of_le_of_subset hc' hle hsub hi

/-- **Cost monotonicity of `SetCover.greedy`** ([BlumrosenNisan2007], Exercise 11.9(b), p. 299):
for fixed bundles `S`, lowering supplier `i`'s nonnegative bid preserves winning. -/
theorem mem_greedy_of_le {S : N → Finset M} {w : N → ℝ} {J : List N} {U : Finset M}
    {i : N} {c' : ℝ} (hc' : 0 ≤ c') (hle : c' ≤ w i)
    (hi : i ∈ greedy S w J U) :
    i ∈ greedy S (Function.update w i c') J U := by
  simpa only [Function.update_eq_self] using
    mem_greedy_of_le_of_subset hc' hle Finset.Subset.rfl hi

end Monotonicity

/-! ### Explicit critical-value formula for greedy set-cover procurement -/

section CriticalValue

variable {N M : Type*} [DecidableEq N] [DecidableEq M]

private theorem bestSet_filter_ne_update_cost (S : N → Finset M) (w : N → ℝ) (J : List N)
    (R : Finset M) (i : N) (z : ℝ) :
    bestSet S (Function.update w i z) (J.filter (· ≠ i)) R =
      bestSet S w (J.filter (· ≠ i)) R := by
  unfold bestSet
  exact List.argmin_congr_mem (J.filter (· ≠ i)) _ (fun _ hx => (List.mem_filter.mp hx).1)
    fun x hx => by
      simp [costPerUncovered, Function.update_of_ne (of_decide_eq_true (List.mem_filter.mp hx).2)]

private theorem bestSet_filter_ne_update_bundle (S : N → Finset M) (w : N → ℝ) (J : List N)
    (R : Finset M) (i : N) (S' : Finset M) :
    bestSet (Function.update S i S') w (J.filter (· ≠ i)) R =
      bestSet S w (J.filter (· ≠ i)) R := by
  unfold bestSet
  rw [List.filter_congr (q := fun x => decide (S x ∩ R).Nonempty) fun x hx => by
    simp [Function.update_of_ne (of_decide_eq_true (List.mem_filter.mp hx).2)]]
  exact List.argmin_congr_mem (J.filter (· ≠ i)) _ (fun _ hx => (List.mem_filter.mp hx).1)
    fun x hx => by
      simp [costPerUncovered, Function.update_of_ne (of_decide_eq_true (List.mem_filter.mp hx).2)]

/-- Recursive computation of supplier `i`'s critical value along `k` rounds of `SetCover.greedy`
run without supplier `i` (`J.filter (· ≠ i)`): takes the maximum over every round `(R, j)` of
`|S i ∩ R| * costPerUncovered S w R j` ([BlumrosenNisan2007], Exercise 11.9(b), p. 299). -/
@[expose] noncomputable def greedyCriticalValueLoop (S : N → Finset M) (w : N → ℝ) (J : List N)
    (i : N) : ℕ → Finset M → ℝ
  | 0, _ => 0
  | k + 1, R =>
    match bestSet S w (J.filter (· ≠ i)) R with
    | none => 0
    | some j =>
      max ((S i ∩ R).card * costPerUncovered S w R j)
        (greedyCriticalValueLoop S w J i k (R \ S j))

/-- The **critical value** of supplier `i` in greedy set-cover procurement
([BlumrosenNisan2007], Exercise 11.9(b), p. 299): the highest cost bid at which `i` can beat the
greedy run without `i` in some round before all of `S i` is covered. -/
@[expose] noncomputable def greedyCriticalValue (S : N → Finset M) (w : N → ℝ) (J : List N)
    (U : Finset M) (i : N) : ℝ :=
  greedyCriticalValueLoop S w J i U.card U

/-- `greedyCriticalValueLoop` does not depend on supplier `i`'s own cost bid `w i`. -/
private theorem greedyCriticalValueLoop_update_cost (S : N → Finset M) (w : N → ℝ) (J : List N)
    (i : N) (z : ℝ) :
    ∀ k R, greedyCriticalValueLoop S (Function.update w i z) J i k R =
      greedyCriticalValueLoop S w J i k R := by
  intro k
  induction k with
  | zero => intro R; rfl
  | succ k ih =>
    intro R
    unfold greedyCriticalValueLoop
    rw [bestSet_filter_ne_update_cost]
    cases h : bestSet S w (J.filter (· ≠ i)) R with
    | none => rfl
    | some j =>
      have hj : j ≠ i := of_decide_eq_true (List.mem_filter.mp (bestSet_spec h).1).2
      simp only [costPerUncovered, Function.update_of_ne hj, ih]

/-- `greedyCriticalValue` is independent of supplier `i`'s own cost bid. -/
@[simp]
theorem greedyCriticalValue_update_cost (S : N → Finset M) (w : N → ℝ) (J : List N)
    (U : Finset M) (i : N) (z : ℝ) :
    greedyCriticalValue S (Function.update w i z) J U i = greedyCriticalValue S w J U i :=
  greedyCriticalValueLoop_update_cost S w J i z U.card U

/-- `greedyCriticalValueLoop` is nonnegative whenever all other candidates have nonnegative cost. -/
private theorem greedyCriticalValueLoop_nonneg {S : N → Finset M} {w : N → ℝ} {J : List N} {i : N}
    (hw : ∀ j ∈ J, j ≠ i → 0 ≤ w j) (k : ℕ) (R : Finset M) :
    0 ≤ greedyCriticalValueLoop S w J i k R := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    unfold greedyCriticalValueLoop
    cases h : bestSet S w (J.filter (· ≠ i)) R with
    | none => exact le_rfl
    | some j =>
      obtain ⟨hjJ, hji⟩ := List.mem_filter.mp (bestSet_spec h).1
      have hwj : 0 ≤ w j := hw j hjJ (of_decide_eq_true hji)
      have hterm : 0 ≤ (S i ∩ R).card * costPerUncovered S w R j := by
        unfold costPerUncovered
        positivity
      exact le_max_of_le_left hterm

/-- `greedyCriticalValue` is nonnegative on nonnegative cost profiles. -/
theorem greedyCriticalValue_nonneg {S : N → Finset M} {w : N → ℝ} {J : List N} {U : Finset M}
    {i : N} (hw : ∀ j ∈ J, j ≠ i → 0 ≤ w j) :
    0 ≤ greedyCriticalValue S w J U i :=
  greedyCriticalValueLoop_nonneg hw U.card U

/-- `greedyCriticalValueLoop` is monotone in supplier `i`'s declared bundle `S i`. -/
private theorem greedyCriticalValueLoop_mono_bundle {S : N → Finset M} {w : N → ℝ} {J : List N}
    {i : N}
    (hw : ∀ j ∈ J, j ≠ i → 0 ≤ w j) {S' : Finset M} (hsub : S' ⊆ S i) :
    ∀ k R, greedyCriticalValueLoop (Function.update S i S') w J i k R ≤
      greedyCriticalValueLoop S w J i k R := by
  intro k
  set S₂ := Function.update S i S'
  induction k with
  | zero => intro R; exact le_rfl
  | succ k ih =>
    intro R
    unfold greedyCriticalValueLoop
    rw [bestSet_filter_ne_update_bundle]
    cases h : bestSet S w (J.filter (· ≠ i)) R with
    | none => exact le_rfl
    | some j =>
      obtain ⟨hj_filt, _, _⟩ := bestSet_spec h
      obtain ⟨hjJ, hji⟩ := List.mem_filter.mp hj_filt
      have hjne : j ≠ i := of_decide_eq_true hji
      have hSj : S₂ j = S j := Function.update_of_ne hjne _ _
      have hwj : 0 ≤ w j := hw j hjJ hjne
      have hcost_eq : costPerUncovered S₂ w R j = costPerUncovered S w R j := by
        simp [costPerUncovered, hSj]
      have hcost_nonneg : 0 ≤ costPerUncovered S w R j := by
        unfold costPerUncovered; positivity
      have hcard_le : ((S₂ i ∩ R).card : ℝ) ≤ (S i ∩ R).card := by
        simp only [S₂, Function.update_self]
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_right hsub)
      dsimp only
      rw [hSj, hcost_eq]
      exact max_le_max (mul_le_mul_of_nonneg_right hcard_le hcost_nonneg) (ih (R \ S j))

/-- `greedyCriticalValue` is monotone in supplier `i`'s declared bundle `S i`. -/
theorem greedyCriticalValue_mono_bundle {S : N → Finset M} {w : N → ℝ} {J : List N} {U : Finset M}
    {i : N} (hw : ∀ j ∈ J, j ≠ i → 0 ≤ w j) {S' : Finset M} (hsub : S' ⊆ S i) :
    greedyCriticalValue (Function.update S i S') w J U i ≤ greedyCriticalValue S w J U i :=
  greedyCriticalValueLoop_mono_bundle hw hsub U.card U

/-- Helper: `bestSet` with `i` updated to `z` either picks `i` or agrees with `bestSet` without
`i`. -/
private theorem bestSet_update_eq_self_or_filter_ne (S : N → Finset M) (w : N → ℝ) (J : List N)
    (R : Finset M) (i : N) (z : ℝ) :
    bestSet S (Function.update w i z) J R = some i ∨
      bestSet S (Function.update w i z) J R = bestSet S w (J.filter (· ≠ i)) R := by
  cases h : bestSet S (Function.update w i z) J R with
  | none =>
    rw [bestSet_eq_none_iff] at h
    exact Or.inr (bestSet_eq_none_iff.mpr fun j hj => h j (List.mem_filter.mp hj).1).symm
  | some j =>
    by_cases hji : j = i
    · exact Or.inl (congrArg some hji)
    · refine Or.inr ?_
      have hupd := argmin_filter_update_eq_self_or_of_ne (i := i)
        (p₁ := fun x => decide (S x ∩ R).Nonempty)
        (p₂ := fun x => decide (S x ∩ R).Nonempty && decide (x ≠ i))
        (f₁ := costPerUncovered S (Function.update w i z) R)
        (f₂ := costPerUncovered S w R)
        (fun k hk => by simp [hk])
        (fun k hk => by simp [costPerUncovered, Function.update_of_ne hk])
        hji h
      rw [← List.filter_filter] at hupd
      rcases hupd with hi | hj
      · exact absurd (List.mem_filter.mp (List.mem_filter.mp (List.argmin_mem hi)).1).2 (by simp)
      · exact hj.symm

/-- Helper: if `bestSet` without `i` chooses `j` and `i` has strictly better ratio at `z`, then
`bestSet` with `i` chooses `i`. -/
private theorem bestSet_update_eq_self_of_lt {S : N → Finset M} {w : N → ℝ} {J : List N}
    {R : Finset M} {i j : N} {z : ℝ}
    (hiJ : i ∈ J) (hbest : bestSet S w (J.filter (· ≠ i)) R = some j)
    (hiR : (S i ∩ R).Nonempty)
    (hlt : costPerUncovered S (Function.update w i z) R i < costPerUncovered S w R j) :
    bestSet S (Function.update w i z) J R = some i := by
  rcases bestSet_update_eq_self_or_filter_ne S w J R i z with h_i | h_eq
  · exact h_i
  · exfalso
    have hji : j ≠ i := of_decide_eq_true (List.mem_filter.mp (bestSet_spec hbest).1).2
    have hle := (bestSet_spec (h_eq.trans hbest)).2.2 i hiJ hiR
    have hcj : costPerUncovered S (Function.update w i z) R j = costPerUncovered S w R j := by
      simp [costPerUncovered, Function.update_of_ne hji]
    linarith

/-- Helper: if `bestSet` without `i` chooses `j` and `i` is either ineligible or strictly worse
than `j` at `z`, then `bestSet` with `i` still chooses `j`. -/
private theorem bestSet_update_eq_of_gt {S : N → Finset M} {w : N → ℝ} {J : List N}
    {R : Finset M} {i j : N} {z : ℝ}
    (hbest : bestSet S w (J.filter (· ≠ i)) R = some j)
    (hgt : (S i ∩ R).Nonempty →
      costPerUncovered S w R j < costPerUncovered S (Function.update w i z) R i) :
    bestSet S (Function.update w i z) J R = some j := by
  set w' := Function.update w i z
  rcases bestSet_update_eq_self_or_filter_ne S w J R i z with h_i | h_eq
  · exfalso
    obtain ⟨_, hiR, hi_min⟩ := bestSet_spec h_i
    obtain ⟨hj_filt, hjR, _⟩ := bestSet_spec hbest
    obtain ⟨hjJ, hji⟩ := List.mem_filter.mp hj_filt
    have hle : costPerUncovered S w' R i ≤ costPerUncovered S w' R j := hi_min j hjJ hjR
    have hcj : costPerUncovered S w' R j = costPerUncovered S w R j := by
      simp [costPerUncovered, w', Function.update_of_ne (of_decide_eq_true hji)]
    linarith [hgt hiR]
  · exact h_eq.trans hbest

/-- Below-threshold winning for `greedyLoop`. -/
private theorem mem_greedyLoop_of_lt_greedyCriticalValueLoop {S : N → Finset M} {w : N → ℝ}
    {J : List N}
    {i : N} (hiJ : i ∈ J) {z : ℝ} (hz : 0 ≤ z) :
    ∀ {k : ℕ} {R : Finset M},
      z < greedyCriticalValueLoop S w J i k R →
      i ∈ greedyLoop S (Function.update w i z) J k R := by
  intro k
  induction k with
  | zero => intro R h; simp [greedyCriticalValueLoop] at h; linarith
  | succ k ih =>
    intro R h
    unfold greedyCriticalValueLoop at h
    cases hno : bestSet S w (J.filter (· ≠ i)) R with
    | none => rw [hno] at h; linarith
    | some j =>
      rw [hno] at h
      unfold greedyLoop
      rcases lt_max_iff.mp h with hlt_here | hlt_later
      · have hiR : (S i ∩ R).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hlt_here
          simp at hlt_here
          linarith
        have hpos : (0 : ℝ) < (S i ∩ R).card := by exact_mod_cast hiR.card_pos
        have hratio : costPerUncovered S (Function.update w i z) R i <
            costPerUncovered S w R j := by
          rw [costPerUncovered, Function.update_self, div_lt_iff₀ hpos]
          linarith
        rw [bestSet_update_eq_self_of_lt hiJ hno hiR hratio]
        exact List.mem_cons_self
      · rcases bestSet_update_eq_self_or_filter_ne S w J R i z with h_i | h_eq
        · rw [h_i]
          exact List.mem_cons_self
        · rw [h_eq.trans hno]
          exact List.mem_cons_of_mem j (ih hlt_later)

/-- Above-threshold losing for `greedyLoop`. -/
private theorem notMem_greedyLoop_of_greedyCriticalValueLoop_lt {S : N → Finset M} {w : N → ℝ}
    {J : List N}
    {i : N} {z : ℝ} :
    ∀ {k : ℕ} {R : Finset M},
      R.card ≤ k →
      (∀ a ∈ R, ∃ j ∈ J, j ≠ i ∧ a ∈ S j) →
      greedyCriticalValueLoop S w J i k R < z →
      i ∉ greedyLoop S (Function.update w i z) J k R := by
  intro k
  induction k with
  | zero => intro R _ _ _; simp [greedyLoop]
  | succ k ih =>
    intro R hRk hcov hlt
    unfold greedyCriticalValueLoop at hlt
    unfold greedyLoop
    cases hno : bestSet S w (J.filter (· ≠ i)) R with
    | none =>
      rw [bestSet_eq_none_iff] at hno
      have hRe : R = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
        obtain ⟨j, hjJ, hji, haj⟩ := hcov a ha
        have hj_empty := hno j (List.mem_filter.mpr ⟨hjJ, decide_eq_true hji⟩)
        exact Finset.notMem_empty a (hj_empty ▸ Finset.mem_inter.mpr ⟨haj, ha⟩)
      have hbest_none : bestSet S (Function.update w i z) J R = none := by
        rw [bestSet_eq_none_iff]
        intro j _
        simp [hRe]
      rw [hbest_none]
      simp
    | some j =>
      rw [hno] at hlt
      obtain ⟨hlt_here, hlt_later⟩ := max_lt_iff.mp hlt
      obtain ⟨hj_filt, hjR, _⟩ := bestSet_spec hno
      have hji : j ≠ i := of_decide_eq_true (List.mem_filter.mp hj_filt).2
      have hbest_j : bestSet S (Function.update w i z) J R = some j := by
        refine bestSet_update_eq_of_gt hno fun hiR => ?_
        have hpos : (0 : ℝ) < (S i ∩ R).card := by exact_mod_cast hiR.card_pos
        change costPerUncovered S w R j < (Function.update w i z i) / ((S i ∩ R).card : ℝ)
        rw [Function.update_self, lt_div_iff₀ hpos]
        linarith
      rw [hbest_j]
      have hcard_sdiff : (R \ S j).card ≤ k := by
        have h1 := Finset.card_sdiff_add_card_inter R (S j)
        have h2 := (Finset.inter_comm R (S j) ▸ hjR).card_pos
        omega
      have htail := ih hcard_sdiff (fun a ha => hcov a (Finset.mem_sdiff.mp ha).1) hlt_later
      simp [hji.symm, htail]

/-- **Below-threshold winning for `SetCover.greedy`**. -/
theorem mem_greedy_of_lt_greedyCriticalValue {S : N → Finset M} {w : N → ℝ} {J : List N}
    {U : Finset M} {i : N} (hiJ : i ∈ J) {z : ℝ} (hz : 0 ≤ z)
    (hlt : z < greedyCriticalValue S w J U i) :
    i ∈ greedy S (Function.update w i z) J U :=
  mem_greedyLoop_of_lt_greedyCriticalValueLoop hiJ hz hlt

/-- **Above-threshold losing for `SetCover.greedy`**. -/
theorem notMem_greedy_of_greedyCriticalValue_lt {S : N → Finset M} {w : N → ℝ} {J : List N}
    {U : Finset M} {i : N} (hcov : ∀ a ∈ U, ∃ j ∈ J, j ≠ i ∧ a ∈ S j) {z : ℝ}
    (hlt : greedyCriticalValue S w J U i < z) :
    i ∉ greedy S (Function.update w i z) J U :=
  notMem_greedyLoop_of_greedyCriticalValueLoop_lt le_rfl hcov hlt

/-- **Critical value as supremum of winning bids** ([BlumrosenNisan2007], Exercise 11.9(b),
p. 299): under the no-monopoly coverage assumption, `greedyCriticalValue S w J U i` equals
`sSup {z : ℝ | 0 ≤ z ∧ i ∈ greedy S (Function.update w i z) J U}`. -/
theorem sSup_winningBids_eq_greedyCriticalValue {S : N → Finset M} {w : N → ℝ} {J : List N}
    {U : Finset M} {i : N} (hiJ : i ∈ J)
    (hw : ∀ j ∈ J, j ≠ i → 0 ≤ w j) (hcov : ∀ a ∈ U, ∃ j ∈ J, j ≠ i ∧ a ∈ S j) :
    sSup {z : ℝ | 0 ≤ z ∧ i ∈ greedy S (Function.update w i z) J U} =
      greedyCriticalValue S w J U i := by
  set c := greedyCriticalValue S w J U i
  set W := {z : ℝ | 0 ≤ z ∧ i ∈ greedy S (Function.update w i z) J U}
  have hc0 : 0 ≤ c := greedyCriticalValue_nonneg hw
  have hle_c : ∀ z ∈ W, z ≤ c := fun z hz =>
    le_of_not_gt fun hlt => notMem_greedy_of_greedyCriticalValue_lt hcov hlt hz.2
  rcases hc0.eq_or_lt with hc_zero | hc_pos
  · rw [← hc_zero]
    rcases W.eq_empty_or_nonempty with hW | hW
    · rw [hW, Real.sSup_empty]
    · refine le_antisymm (csSup_le hW fun z hz => by simpa [← hc_zero] using hle_c z hz) ?_
      obtain ⟨z, hz⟩ := hW
      exact hz.1.trans (le_csSup ⟨0, fun x hx => by simpa [← hc_zero] using hle_c x hx⟩ hz)
  · refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, le_rfl, mem_greedy_of_lt_greedyCriticalValue hiJ le_rfl hc_pos⟩ hle_c
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      set z := max 0 (c - ε)
      have hz0 : 0 ≤ z := le_max_left _ _
      have hz_lt : z < c := max_lt hc_pos (by linarith)
      have hz_mem : z ∈ W := ⟨hz0, mem_greedy_of_lt_greedyCriticalValue hiJ hz0 hz_lt⟩
      have hzs : z ≤ sSup W := le_csSup ⟨c, hle_c⟩ hz_mem
      have hce : c - ε ≤ z := le_max_right _ _
      linarith

end CriticalValue

/-! ### Greedy set-cover procurement mechanism -/

section ProcurementMechanism

variable {N M : Type*} [Fintype N] [LinearOrder N] [DecidableEq M]

/-- The feasible family of supplier subsets `C ⊆ N` covering all items in `U`. -/
@[expose] def setCoverFamily (S : N → Finset M) (U : Finset M) : Finset (Finset N) :=
  Finset.univ.filter fun C => ∀ a ∈ U, ∃ i ∈ C, a ∈ S i

/-- Canonical tie-breaking order of all suppliers `N`. -/
@[expose] def supplierList (N : Type*) [Fintype N] [LinearOrder N] : List N :=
  (Finset.univ : Finset N).sort (· ≤ ·)

private theorem mem_supplierList (i : N) : i ∈ supplierList N := by
  simp [supplierList]

/-- `IsMonopolyFree (setCoverFamily S U)` is equivalent to every `N \ {i}` covering `U`. -/
theorem isMonopolyFree_setCoverFamily_iff (S : N → Finset M) (U : Finset M) :
    IsMonopolyFree (setCoverFamily S U) ↔ ∀ i : N, ∀ a ∈ U, ∃ j : N, j ≠ i ∧ a ∈ S j := by
  constructor
  · intro hmono i a ha
    obtain ⟨C, hC_mem, hiC⟩ := hmono i
    obtain ⟨j, hjC, haj⟩ := (Finset.mem_filter.mp hC_mem).2 a ha
    exact ⟨j, fun hji => hiC (hji ▸ hjC), haj⟩
  · intro hcov i
    refine ⟨Finset.univ.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => ?_⟩,
      Finset.notMem_erase i _⟩
    obtain ⟨j, hji, haj⟩ := hcov i a ha
    exact ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, haj⟩

/-- **Greedy set-cover procurement mechanism** ([BlumrosenNisan2007], Exercise 11.9(b), p. 299):
selects the winning supplier set using `SetCover.greedy` (minimizing `w_k / |R ∩ S_k|`) and pays
each winning supplier its critical value `greedyCriticalValue` and each loser `0`. -/
noncomputable def greedyProcurementMechanism (S : N → Finset M) (U : Finset M)
    (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) :
    ProcurementMechanism N (setCoverFamily S U) where
  alloc b := (greedy S b (supplierList N) U).toFinset
  alloc_mem b := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => ?_⟩
    obtain ⟨i, hi, hai⟩ := greedy_covers (w := b) (J := supplierList N)
      (fun x hx => let ⟨j, hj⟩ := hcov x hx; ⟨j, mem_supplierList j, hj⟩) a ha
    exact ⟨i, List.mem_toFinset.mpr hi, hai⟩
  pay b i :=
    if i ∈ greedy S b (supplierList N) U then greedyCriticalValue S b (supplierList N) U i else 0

/-- Losers receive zero payment in `greedyProcurementMechanism`. -/
theorem greedyProcurementMechanism_losersPaidZero (S : N → Finset M) (U : Finset M)
    (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) :
    (greedyProcurementMechanism S U hcov).LosersPaidZero := by
  intro b _ i hi
  simp only [greedyProcurementMechanism, List.mem_toFinset] at hi ⊢
  simp [hi]

/-- **Individual rationality of `greedyProcurementMechanism`** ([BlumrosenNisan2007],
Exercise 11.9(b), p. 299) under the no-monopoly condition. -/
theorem greedyProcurementMechanism_isIR (S : N → Finset M) (U : Finset M)
    (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) (hmono : IsMonopolyFree (setCoverFamily S U)) :
    (greedyProcurementMechanism S U hcov).IsIR := by
  intro i b _
  have hcov_i : ∀ a ∈ U, ∃ j ∈ supplierList N, j ≠ i ∧ a ∈ S j := fun a ha => by
    obtain ⟨j, hji, haj⟩ := (isMonopolyFree_setCoverFamily_iff S U).mp hmono i a ha
    exact ⟨j, mem_supplierList j, hji, haj⟩
  unfold ProcurementMechanism.utility greedyProcurementMechanism
  dsimp only
  simp only [List.mem_toFinset]
  by_cases hi : i ∈ greedy S b (supplierList N) U
  · simp only [hi, ↓reduceIte]
    have hle : b i ≤ greedyCriticalValue S b (supplierList N) U i := by
      by_contra hlt
      push Not at hlt
      have hnot := notMem_greedy_of_greedyCriticalValue_lt (w := b) hcov_i hlt
      rw [Function.update_eq_self] at hnot
      exact hnot hi
    linarith
  · simp [hi]

/-- **Bundle-and-cost DSIC for single-minded suppliers** ([BlumrosenNisan2007], Exercise 11.9(b),
p. 299): if supplier `i` has true bundle `S i` and true cost `c_i ≥ 0`, and deviates by reporting
any deliverable sub-bundle `S' ⊆ S i` and cost `c' ≥ 0` (such that the profile still covers `U`),
supplier `i`'s utility never exceeds its utility from truthful reporting `(S i, c_i)`. -/
theorem greedyProcurementMechanism_isDSIC_bundle (S : N → Finset M) (U : Finset M)
    (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) (hmono : IsMonopolyFree (setCoverFamily S U))
    (i : N) (b : N → ℝ) (hb : 0 ≤ b) (c_i : ℝ) (hc_i : 0 ≤ c_i)
    (S' : Finset M) (hsub : S' ⊆ S i) (c' : ℝ)
    (hcov' : ∀ a ∈ U, ∃ j : N, a ∈ Function.update S i S' j) :
    (greedyProcurementMechanism (Function.update S i S') U hcov').utility i c_i
        (Function.update b i c') ≤
      (greedyProcurementMechanism S U hcov).utility i c_i (Function.update b i c_i) := by
  have hcov_i : ∀ a ∈ U, ∃ j ∈ supplierList N, j ≠ i ∧ a ∈ S j := fun a ha => by
    obtain ⟨j, hji, haj⟩ := (isMonopolyFree_setCoverFamily_iff S U).mp hmono i a ha
    exact ⟨j, mem_supplierList j, hji, haj⟩
  set crit := greedyCriticalValue S b (supplierList N) U i
  set crit' := greedyCriticalValue (Function.update S i S') b (supplierList N) U i
  have hcrit_le : crit' ≤ crit :=
    greedyCriticalValue_mono_bundle (fun j _ _ => hb j) hsub
  have hcrit_upd : greedyCriticalValue S (Function.update b i c_i) (supplierList N) U i = crit :=
    greedyCriticalValue_update_cost S b (supplierList N) U i c_i
  have hcrit'_upd :
      greedyCriticalValue (Function.update S i S') (Function.update b i c') (supplierList N) U i =
        crit' :=
    greedyCriticalValue_update_cost (Function.update S i S') b (supplierList N) U i c'
  unfold ProcurementMechanism.utility greedyProcurementMechanism
  dsimp only
  simp only [List.mem_toFinset, hcrit_upd, hcrit'_upd]
  by_cases hwin_d : i ∈ greedy (Function.update S i S') (Function.update b i c') (supplierList N) U
  · by_cases hwin_t : i ∈ greedy S (Function.update b i c_i) (supplierList N) U
    · simp only [hwin_d, hwin_t, ↓reduceIte]
      linarith
    · simp only [hwin_d, hwin_t, ↓reduceIte, sub_zero]
      have hle : crit ≤ c_i := by
        by_contra hlt
        push Not at hlt
        exact hwin_t (mem_greedy_of_lt_greedyCriticalValue (mem_supplierList i) hc_i hlt)
      linarith
  · by_cases hwin_t : i ∈ greedy S (Function.update b i c_i) (supplierList N) U
    · simp only [hwin_d, hwin_t, ↓reduceIte, sub_zero]
      have hle : c_i ≤ crit := by
        by_contra hlt
        push Not at hlt
        exact notMem_greedy_of_greedyCriticalValue_lt hcov_i hlt hwin_t
      linarith
    · simp [hwin_d, hwin_t]

/-- **Dominant-strategy incentive compatibility of `greedyProcurementMechanism`**
([BlumrosenNisan2007], Exercise 11.9(b), p. 299) under the no-monopoly condition. -/
theorem greedyProcurementMechanism_isDSIC (S : N → Finset M) (U : Finset M)
    (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) (hmono : IsMonopolyFree (setCoverFamily S U)) :
    (greedyProcurementMechanism S U hcov).IsDSIC := by
  intro i b c hb hc_i
  have h := greedyProcurementMechanism_isDSIC_bundle S U hcov hmono i b hb c hc_i (S i)
    Finset.Subset.rfl (b i) (by simpa only [Function.update_eq_self] using hcov)
  unfold ProcurementMechanism.utility greedyProcurementMechanism at h ⊢
  simpa only [Function.update_eq_self] using h

/-- **`H(|U|)` cost approximation of `greedyProcurementMechanism`** ([BlumrosenNisan2007],
Exercise 11.9(a)–(b), p. 299), reusing `SetCover.sum_greedy_le_harmonic_card_mul`. -/
theorem greedyProcurementMechanism_cost_le_harmonic_mul (S : N → Finset M) (U : Finset M)
    (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) {b : N → ℝ} (hb : 0 ≤ b)
    {C : Finset N} (hC : C ∈ setCoverFamily S U) :
    ∑ i ∈ (greedyProcurementMechanism S U hcov).alloc b, b i ≤
      (harmonic U.card : ℝ) * ∑ j ∈ C, b j := by
  change ∑ i ∈ (greedy S b (supplierList N) U).toFinset, b i ≤ _
  rw [List.sum_toFinset b nodup_greedy]
  exact sum_greedy_le_harmonic_card_mul (fun j _ => hb j) (fun j _ => mem_supplierList j)
    (Finset.mem_filter.mp hC).2

/-- **`(1 + log |U|)` cost approximation of `greedyProcurementMechanism`** ([BlumrosenNisan2007],
Exercise 11.9(a)–(b), p. 299) on a nonempty ground set `U`, reusing
`SetCover.sum_greedy_le_one_add_log_mul`. -/
theorem greedyProcurementMechanism_cost_le_one_add_log_mul (S : N → Finset M) (U : Finset M)
    (hU : U.Nonempty) (hcov : ∀ a ∈ U, ∃ i : N, a ∈ S i) {b : N → ℝ} (hb : 0 ≤ b)
    {C : Finset N} (hC : C ∈ setCoverFamily S U) :
    ∑ i ∈ (greedyProcurementMechanism S U hcov).alloc b, b i ≤
      (1 + Real.log U.card) * ∑ j ∈ C, b j := by
  change ∑ i ∈ (greedy S b (supplierList N) U).toFinset, b i ≤ _
  rw [List.sum_toFinset b nodup_greedy]
  exact sum_greedy_le_one_add_log_mul hU.card_pos (fun j _ => hb j)
    (fun j _ => mem_supplierList j) (Finset.mem_filter.mp hC).2
    (fun _ _ => Finset.card_le_card Finset.inter_subset_right)

end ProcurementMechanism

end Cslib.Algorithms.Lean.CombinatorialAuction
