/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.GaussJordan
import CslibFrontier.Computability.Circuit.Boolean.AtLeast
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# De Morgan circuits for the rank of a matrix over `ZMod 2`

A matrix `A x : Matrix (Fin r) (Fin c) (ZMod 2)` that depends on the circuit input `x` is given to
a circuit through the bits of its entries (`Cslib.Circuits.Boolean.entryBits`), using the ring
isomorphism `Cslib.BitString.bitEquiv : ZMod 2 ≃+* Bool`. This file synthesises the bits of the
Gauss–Jordan stages of `Matrix.GaussJordan` from those bits, and then the threshold test
`t ≤ (A x).rank`, over the De Morgan basis.

One stage at column `k` follows `Matrix.GaussJordan.stage_apply_zmod_two`. Each row tests whether
it is a candidate (zero before `k`, one at `k`), then whether it is the first candidate (the pivot,
`Matrix.GaussJordan.pivotRow_eq_some_iff`). The pivot row's entries are an exclusive or over the
rows, gated by the pivot test, and each new entry is the old entry exclusive-or the pivot row's
entry when the row has a one at `k` and is not the pivot. A stage costs `14 (r + 1) (r + c + 1)`
gates. The rank is the number of nonzero rows of `Matrix.GaussJordan.reduce`
(`Matrix.GaussJordan.rank_eq_card_reduce_ne_zero`), which a threshold circuit
(`Cslib.Circuits.Boolean.synthesis_atLeast`) compares with `t`.

The bounds count gates only. The construction chains one stage per column; its depth is not
certified here. The gate counts are this library's, not a source's.

## Main definitions

* `Cslib.Circuits.Boolean.entryBits A`: the bits of the entries of a matrix that depends on the
  input.
* `Cslib.Circuits.Boolean.firstTrue`: the first-true selector of an indexed Boolean family (shared
  with `ZModRank` for pivot selection), characterised by
  `Cslib.Circuits.Boolean.firstTrue_eq_true_iff`.

## Main results

* `Cslib.Circuits.Boolean.firstTrue_eq_true_iff_pivotRow`,
  `Cslib.Circuits.Boolean.synthesis_firstTrue`,
  `Cslib.Circuits.Boolean.synthesis_reduceUpTo_of_stage`,
  `Cslib.Circuits.Boolean.synthesis_le_rank_of_reduce_nonzero`: field-independent Gauss–Jordan
  synthesis combinators shared with `ZModRank`.
* `Cslib.Circuits.Boolean.synthesis_entryBits_stage`: one stage, within `14 (r + 1) (r + c + 1)`
  gates on top of the current entries.
* `Cslib.Circuits.Boolean.synthesis_entryBits_reduce`: all `c` stages.
* `Cslib.Circuits.Boolean.synthesis_le_rank`: the test `t ≤ (A x).rank` within
  `14 (c + 1) (r + 1) (r + c + 1)` gates on top of the entries.
* `Cslib.Circuits.Boolean.synthesis_le_rank_of_synthesis`: the same test when the entries are
  themselves synthesised.

## References

Computing a rank over `ZMod 2` by a polynomial-size circuit is the constructivity step of the
rank property in [Razborov and Rudich, §3.2][RazborovRudich1997], who note that rank is in NC²
without giving an explicit circuit or a gate count.
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Matrix Matrix.GaussJordan Cslib.BitString

variable {n r c : ℕ}

/-- The bits of the entries of a matrix over `ZMod 2` that depends on the input `x`. -/
def entryBits (A : BitString n → Matrix (Fin r) (Fin c) (ZMod 2)) : Set (BooleanFunction n) :=
  Set.range fun p : Fin r × Fin c => fun x => bitEquiv (A x p.1 p.2)

theorem mem_entryBits {A : BitString n → Matrix (Fin r) (Fin c) (ZMod 2)}
    {f : BooleanFunction n} : f ∈ entryBits A ↔ ∃ i l, (fun x => bitEquiv (A x i l)) = f := by
  simp [entryBits]

theorem entry_mem_entryBits (A : BitString n → Matrix (Fin r) (Fin c) (ZMod 2)) (i : Fin r)
    (l : Fin c) : (fun x => bitEquiv (A x i l)) ∈ entryBits A :=
  ⟨(i, l), rfl⟩

private theorem bitEquiv_eq_true_iff (a : ZMod 2) : bitEquiv a = true ↔ a ≠ 0 := by
  revert a
  decide

/-! ### Shared Gauss–Jordan synthesis combinators -/

section SharedGaussJordan

/-- The first-true selector of `cand : Fin r → BooleanFunction n`: true at `i` iff `cand i` is true
and `cand i'` is false for every `i' < i`. -/
def firstTrue (cand : Fin r → BooleanFunction n) (i : Fin r) : BooleanFunction n := fun x =>
  cand i x && !decide (∃ i' ∈ univ.filter fun i' : Fin r => i' < i, cand i' x = true)

/-- `firstTrue cand i x = true` iff `cand i x = true` and `cand i' x = false` for every
`i' < i`. -/
theorem firstTrue_eq_true_iff (cand : Fin r → BooleanFunction n) (i : Fin r) (x : BitString n) :
    firstTrue cand i x = true ↔ cand i x = true ∧ ∀ i' < i, cand i' x = false := by
  simp only [firstTrue, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, mem_filter,
    mem_univ, true_and, not_exists, not_and, Bool.not_eq_true]

/-- When `cand · x` detects pivot candidates of `A x` for column `k`, `firstTrue cand i x` detects
the pivot row `pivotRow (A x) k = some i`. -/
theorem firstTrue_eq_true_iff_pivotRow {F : Type*} [Field F] [DecidableEq F]
    (A : BitString n → Matrix (Fin r) (Fin c) F) (k : Fin c)
    (cand : Fin r → BooleanFunction n) (x : BitString n)
    (hcand : ∀ i, cand i x = true ↔ IsFreeBefore (A x) k i ∧ A x i k ≠ 0)
    (i : Fin r) :
    firstTrue cand i x = true ↔ pivotRow (A x) k = some i := by
  rw [firstTrue_eq_true_iff, pivotRow_eq_some_iff]
  simp only [Bool.eq_false_iff, ne_eq, hcand, not_and, not_not, and_assoc]

/-- Synthesising `firstTrue cand` from `Set.range cand` costs at most `r * (r + 3)` De Morgan
gates. -/
theorem synthesis_firstTrue {s : Set (BooleanFunction n)} (cand : Fin r → BooleanFunction n)
    (hCand : Set.range cand ⊆ s) :
    Synthesis interpretation s (Set.range (firstTrue cand)) (r * (r + 3)) := by
  refine (Synthesis.family (firstTrue cand) (fun _ => r + 3) fun i => ?_).mono Set.Subset.rfl
    Set.Subset.rfl (by simp)
  have hcand (i' : Fin r) : Synthesis interpretation s {cand i'} 0 :=
    Synthesis.of_mem (hCand ⟨i', rfl⟩)
  refine (Synthesis.congr_iff ((hcand i).and (Synthesis.exists_mem
    (univ.filter fun i' : Fin r => i' < i) cand (fun _ => 0) fun i' _ => hcand i').not)
    fun x => by simp [firstTrue]).mono Set.Subset.rfl Set.Subset.rfl ?_
  have : (univ.filter fun i' : Fin r => i' < i).card ≤ r :=
    (card_filter_le _ _).trans (by simp)
  simp only [sum_const, smul_eq_mul, zero_add, mul_one]
  omega

/-- Iterating a single-stage synthesis rule over `k` Gauss–Jordan stages costs at most `k` times
the cost of one stage. -/
theorem synthesis_reduceUpTo_of_stage {F : Type*} [Field F] [DecidableEq F]
    (rep : (BitString n → Matrix (Fin r) (Fin c) F) → Set (BooleanFunction n)) (stageCost : ℕ)
    (hstage : ∀ (B : BitString n → Matrix (Fin r) (Fin c) F) (k : Fin c)
      {s : Set (BooleanFunction n)},
      rep B ⊆ s → Synthesis interpretation s (rep fun x => stage (B x) k) stageCost)
    (A : BitString n → Matrix (Fin r) (Fin c) F) {s : Set (BooleanFunction n)}
    (hA : rep A ⊆ s) (k : ℕ) :
    Synthesis interpretation s (rep fun x => reduceUpTo (A x) k) (k * stageCost) := by
  induction k with
  | zero => exact (Synthesis.of_subset hA).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)
  | succ k ih =>
    by_cases hk : k < c
    · have hst := hstage (fun x => reduceUpTo (A x) k) ⟨k, hk⟩
        (s := s ∪ rep fun x => reduceUpTo (A x) k) Set.subset_union_right
      rw [congrArg rep (funext fun x => reduceUpTo_succ_of_lt (A x) hk)]
      exact (ih.trans hst).mono Set.Subset.rfl Set.Subset.rfl (le_of_eq (Nat.add_one_mul k _).symm)
    · rw [congrArg rep (funext fun x => reduceUpTo_succ_of_le (A x) (Nat.le_of_not_lt hk))]
      exact ih.mono Set.Subset.rfl Set.Subset.rfl (Nat.mul_le_mul_right _ (Nat.le_succ k))

/-- Given nonzero-entry indicators `nz i l` of `reduce (A x)`, each costing at most `ecost` gates,
deciding the rank threshold `t ≤ (A x).rank` costs at most
`r * (c * (ecost + 1) + 1) + (2 + r * (2 * (r + 2)))` De Morgan gates. -/
theorem synthesis_le_rank_of_reduce_nonzero {F : Type*} [Field F] [DecidableEq F]
    (A : BitString n → Matrix (Fin r) (Fin c) F) {s : Set (BooleanFunction n)} {ecost : ℕ}
    (nz : Fin r → Fin c → BooleanFunction n)
    (hnz : ∀ x i l, nz i l x = true ↔ reduce (A x) i l ≠ 0)
    (hsyn : ∀ i l, Synthesis interpretation s {nz i l} ecost)
    (t : ℕ) :
    Synthesis interpretation s {fun x => decide (t ≤ (A x).rank)}
      (r * (c * (ecost + 1) + 1) + (2 + r * (2 * (r + 2)))) := by
  by_cases ht : r < t
  · refine (Synthesis.of_forall_eq_const false fun x => decide_eq_false ?_).mono
      Set.Subset.rfl Set.Subset.rfl (by omega)
    have hle : (A x).rank ≤ r := by
      rw [rank_eq_card_reduce_ne_zero]
      exact (card_filter_le _ _).trans (by simp)
    omega
  let rowFn : ℕ → BooleanFunction n := fun i x =>
    if h : i < r then decide (∃ l ∈ (univ : Finset (Fin c)), nz ⟨i, h⟩ l x = true) else false
  have hrow : Synthesis interpretation s (⋃ i ∈ range r, {rowFn i})
      (r * (c * (ecost + 1) + 1)) := by
    refine (Synthesis.biUnion _ _ (fun _ => c * (ecost + 1) + 1) fun i hi => ?_).mono
      Set.Subset.rfl Set.Subset.rfl (by simp)
    have hi : i < r := mem_range.mp hi
    refine (Synthesis.congr_iff
      (Synthesis.exists_mem univ (nz ⟨i, hi⟩) (fun _ => ecost) fun l _ => hsyn ⟨i, hi⟩ l)
      fun x => by simp [rowFn, hi]).mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, le_refl]
  have h := hrow.trans <| synthesis_atLeast rowFn (k := r) (j := t)
    (s := s ∪ ⋃ i ∈ range r, {rowFn i})
    (fun i hi => Or.inr (Set.mem_biUnion (mem_range.mpr hi) rfl)) (by omega)
  have key (x : BitString n) : atLeast rowFn r t x = true ↔ decide (t ≤ (A x).rank) = true := by
    rw [rank_eq_card_reduce_ne_zero]
    simp only [atLeast, decide_eq_true_eq]
    have hcard : ((range r).filter fun i => rowFn i x = true).card =
        (univ.filter fun i : Fin r => (reduce (A x)).row i ≠ 0).card := by
      rw [card_filter, card_filter, ← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun i _ => by
        simp only [rowFn, i.isLt, dite_true, decide_eq_true_eq, mem_univ, true_and, hnz,
          Ne, funext_iff, not_forall, Fin.eta, row_apply', Pi.zero_apply]
    rw [hcard]
  exact Synthesis.congr_iff h key

end SharedGaussJordan

/-! ### One stage -/

section Stage

variable (A : BitString n → Matrix (Fin r) (Fin c) (ZMod 2)) (k : Fin c)

/-- Row `i` is a pivot candidate for column `k`: zero before `k`, one at `k`. -/
private def candFn (i : Fin r) : BooleanFunction n := fun x =>
  (!decide (∃ l ∈ univ.filter fun l : Fin c => l.val < k.val, bitEquiv (A x i l) = true)) &&
    bitEquiv (A x i k)

/-- The pivot row's entry in column `l`, or `false` if there is no pivot row. -/
private def pivEntryFn (l : Fin c) : BooleanFunction n := fun x =>
  ∑ i, (firstTrue (candFn A k) i x && bitEquiv (A x i l))

/-- The entry `(i, l)` after the stage. -/
private def newFn (p : Fin r × Fin c) : BooleanFunction n := fun x =>
  bitEquiv (A x p.1 p.2) ^^
    (bitEquiv (A x p.1 k) && (!firstTrue (candFn A k) p.1 x && pivEntryFn A k p.2 x))

private theorem candFn_eq_true_iff (x : BitString n) (i : Fin r) :
    candFn A k i x = true ↔ IsFreeBefore (A x) k i ∧ A x i k ≠ 0 := by
  simp only [candFn, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    bitEquiv_eq_true_iff, mem_filter, mem_univ, true_and, not_exists, not_and, not_not,
    IsFreeBefore]

private theorem pivFn_eq_true_iff (x : BitString n) (i : Fin r) :
    firstTrue (candFn A k) i x = true ↔ pivotRow (A x) k = some i :=
  firstTrue_eq_true_iff_pivotRow A k (candFn A k) x (candFn_eq_true_iff A k x) i

private theorem pivEntryFn_eq (x : BitString n) (l : Fin c) :
    pivEntryFn A k l x = (pivotRow (A x) k).elim false fun p => bitEquiv (A x p l) := by
  unfold pivEntryFn
  have hfalse {i : Fin r} (hne : pivotRow (A x) k ≠ some i) :
      firstTrue (candFn A k) i x = false :=
    Bool.eq_false_iff.mpr ((pivFn_eq_true_iff A k x i).not.mpr hne)
  rcases h : pivotRow (A x) k with _ | p
  · exact sum_eq_zero fun i _ => by simp [hfalse (by simp [h]), Bool.zero_eq_false]
  · rw [sum_eq_single p]
    · simp [(pivFn_eq_true_iff A k x p).mpr h]
    · intro i _ hip
      have hi : firstTrue (candFn A k) i x = false := hfalse (by simpa [h] using Ne.symm hip)
      simp [hi, Bool.zero_eq_false]
    · simp

private theorem newFn_eq (p : Fin r × Fin c) :
    newFn A k p = fun x => bitEquiv (stage (A x) k p.1 p.2) := by
  funext x
  rw [stage_apply_zmod_two, map_add, map_sum, newFn, pivEntryFn_eq, Bool.add_eq_xor]
  congr 1
  rcases h : pivotRow (A x) k with _ | q
  · rw [sum_eq_zero fun i _ => by simp]
    simp [Bool.zero_eq_false]
  · rw [sum_eq_single q (fun q' _ hq' => by simp [Ne.symm hq']) (by simp)]
    rcases eq_or_ne q p.1 with rfl | hq
    · simp [(pivFn_eq_true_iff A k x _).mpr h, Bool.zero_eq_false]
    · have : firstTrue (candFn A k) p.1 x = false :=
        Bool.eq_false_iff.mpr ((pivFn_eq_true_iff A k x p.1).not.mpr (by simpa [h] using hq))
      simp [this, hq, map_mul, Bool.mul_eq_and]

/-- **One Gauss–Jordan stage over `ZMod 2`**: the bits of `stage (A x) k` cost at most
`14 (r + 1) (r + c + 1)` gates on top of the bits of `A x`. -/
theorem synthesis_entryBits_stage {s : Set (BooleanFunction n)} (hA : entryBits A ⊆ s) :
    Synthesis interpretation s (entryBits fun x => stage (A x) k)
      (14 * (r + 1) * (r + c + 1)) := by
  have hentry (i : Fin r) (l : Fin c) :
      Synthesis interpretation s {fun x => bitEquiv (A x i l)} 0 :=
    Synthesis.of_mem (hA (entry_mem_entryBits A i l))
  -- candidates
  have h₁ : Synthesis interpretation s (Set.range (candFn A k)) (r * (c + 3)) := by
    refine (Synthesis.family (candFn A k) (fun _ => c + 3) fun i => ?_).mono Set.Subset.rfl
      Set.Subset.rfl (by simp)
    refine (Synthesis.congr_iff ((Synthesis.exists_mem
      (univ.filter fun l : Fin c => l.val < k.val) _
      (fun _ => 0) fun l _ => hentry i l).not.and (hentry i k)) fun x => by
        simp [candFn]).mono Set.Subset.rfl Set.Subset.rfl ?_
    have : (univ.filter fun l : Fin c => l.val < k.val).card ≤ c :=
      (card_filter_le _ _).trans (by simp)
    simp only [sum_const, smul_eq_mul, zero_add, mul_one]
    omega
  -- pivots
  have h₂ := synthesis_firstTrue (candFn A k)
    (s := s ∪ Set.range (candFn A k)) Set.subset_union_right
  -- pivot-row entries
  have h₃ : Synthesis interpretation
      (s ∪ (Set.range (candFn A k) ∪ Set.range (firstTrue (candFn A k))))
      (Set.range (pivEntryFn A k)) (c * (5 * r + 1)) := by
    refine (Synthesis.family (pivEntryFn A k) (fun _ => 5 * r + 1) fun l => ?_).mono
      Set.Subset.rfl Set.Subset.rfl (by simp)
    refine (Synthesis.sum univ (fun i x => firstTrue (candFn A k) i x && bitEquiv (A x i l))
      (fun _ => 1) fun i _ => (Synthesis.of_mem (Or.inr (Or.inr ⟨i, rfl⟩))).and
        (Synthesis.of_mem (Or.inl (hA (entry_mem_entryBits A i l))))).mono
      Set.Subset.rfl Set.Subset.rfl ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  -- new entries
  have h₄ : Synthesis interpretation
      (s ∪ (Set.range (candFn A k) ∪ Set.range (firstTrue (candFn A k)) ∪
        Set.range (pivEntryFn A k)))
      (Set.range (newFn A k)) (r * c * 7) := by
    refine (Synthesis.family (newFn A k) (fun _ => 7) fun p => ?_).mono Set.Subset.rfl
      Set.Subset.rfl (by simp)
    have hent (i : Fin r) (l : Fin c) : Synthesis interpretation
        (s ∪ (Set.range (candFn A k) ∪ Set.range (firstTrue (candFn A k)) ∪
          Set.range (pivEntryFn A k)))
        {fun x => bitEquiv (A x i l)} 0 :=
      Synthesis.of_mem (Or.inl (hA (entry_mem_entryBits A i l)))
    exact ((hent p.1 p.2).xor ((hent p.1 k).and
      ((Synthesis.of_mem (Or.inr (Or.inl (Or.inr ⟨p.1, rfl⟩)))).not.and
        (Synthesis.of_mem (Or.inr (Or.inr ⟨p.2, rfl⟩)))))).mono Set.Subset.rfl
      Set.Subset.rfl (by omega)
  have h := ((h₁.comp h₂).comp h₃).trans h₄
  rw [congrArg Set.range (funext (newFn_eq A k))] at h
  exact h.mono Set.Subset.rfl Set.Subset.rfl
    (by nlinarith [Nat.zero_le (r * c), Nat.zero_le (r * r)])

end Stage

/-! ### All stages and the rank -/

/-- The bits of the first `k` stages cost at most `k` times the cost of a stage. -/
theorem synthesis_entryBits_reduceUpTo (A : BitString n → Matrix (Fin r) (Fin c) (ZMod 2))
    {s : Set (BooleanFunction n)} (hA : entryBits A ⊆ s) (k : ℕ) :
    Synthesis interpretation s (entryBits fun x => reduceUpTo (A x) k)
      (k * (14 * (r + 1) * (r + c + 1))) :=
  synthesis_reduceUpTo_of_stage entryBits _ (fun B j _ hB => synthesis_entryBits_stage B j hB)
    A hA k

/-- **Gauss–Jordan elimination over `ZMod 2`**: the bits of `reduce (A x)` cost at most
`14 c (r + 1) (r + c + 1)` gates on top of the bits of `A x`. Only the number of gates is
bounded; depth is not certified. -/
theorem synthesis_entryBits_reduce (A : BitString n → Matrix (Fin r) (Fin c) (ZMod 2))
    {s : Set (BooleanFunction n)} (hA : entryBits A ⊆ s) :
    Synthesis interpretation s (entryBits fun x => reduce (A x))
      (c * (14 * (r + 1) * (r + c + 1))) :=
  synthesis_entryBits_reduceUpTo A hA c

/-- **The rank threshold over `ZMod 2`**: the test `t ≤ (A x).rank` costs at most
`14 (c + 1) (r + 1) (r + c + 1)` gates on top of the bits of `A x`. It reduces `A x` and
counts the nonzero rows (`Matrix.GaussJordan.rank_eq_card_reduce_ne_zero`). Only the number of
gates is bounded; depth is not certified. -/
theorem synthesis_le_rank (A : BitString n → Matrix (Fin r) (Fin c) (ZMod 2))
    {s : Set (BooleanFunction n)} (hA : entryBits A ⊆ s) (t : ℕ) :
    Synthesis interpretation s {fun x => decide (t ≤ (A x).rank)}
      (14 * (c + 1) * (r + 1) * (r + c + 1)) := by
  have hred := synthesis_entryBits_reduce A hA
  have hrank := synthesis_le_rank_of_reduce_nonzero A
    (s := s ∪ entryBits fun x => reduce (A x)) (ecost := 0)
    (fun i l x => bitEquiv (reduce (A x) i l))
    (fun _ _ _ => bitEquiv_eq_true_iff _)
    (fun i l => Synthesis.of_mem (Or.inr (entry_mem_entryBits _ i l))) t
  refine (hred.trans hrank).mono Set.Subset.rfl Set.Subset.rfl ?_
  nlinarith [Nat.zero_le (r * c), Nat.zero_le (r * r), Nat.zero_le (c * c),
    Nat.zero_le (c * r * r), Nat.zero_le (c * c * r)]

/-- The rank threshold when the bits of the entries are themselves synthesised, for example from
the circuit inputs. -/
theorem synthesis_le_rank_of_synthesis (A : BitString n → Matrix (Fin r) (Fin c) (ZMod 2))
    {s : Set (BooleanFunction n)} {cost : ℕ} (hA : Synthesis interpretation s (entryBits A) cost)
    (t : ℕ) :
    Synthesis interpretation s {fun x => decide (t ≤ (A x).rank)}
      (cost + 14 * (c + 1) * (r + 1) * (r + c + 1)) :=
  hA.trans (synthesis_le_rank A Set.subset_union_right t)

end Cslib.Circuits.Boolean
