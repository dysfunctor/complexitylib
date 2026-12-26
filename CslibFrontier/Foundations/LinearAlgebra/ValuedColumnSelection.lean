/-
Copyright (c) 2026 SiliconRaven. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SiliconRaven
-/

module
-- upstream: candidate (Mathlib, linear algebra over a valuation ring)

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Sort
public import Mathlib.RingTheory.Valuation.Integers

/-!
# Column selection over a valued field

A basis of the column space over a field need not span the columns over the valuation ring.
For instance, over the rationals with the 2-adic valuation, the column `(2)` spans `(1)` only
with coefficient `1/2`. Pivoting on an entry of greatest valuation keeps every elimination
multiplier in the valuation ring `v.integer`. The selection also works over a division ring,
with coefficients acting on the left.

## Main definitions

* `Cslib.ForMathlib.Valuation.selectColumns` selects original labels by elimination.

## Main results

* `Cslib.ForMathlib.Valuation.selectColumns_spec` bounds the number of labels by the number of
  rows and shows that the selected columns span every input column over the valuation ring.
* `Cslib.ForMathlib.Valuation.mem_of_mem_span_of_forall_lt` shows why a test with a unique
  nonzero maximum forces its maximizer to be among the generators.

## References

Adapted from SiliconRaven's
[column selection code](https://github.com/SiliconRaven/odd-cycle-transversal/blob/8be4150a4016b828457e43c7ce3eda03986eff50/OCT/Selection.lean).
Here the residual columns keep their zero coordinates, so the proof can use the ordinary
submodule span throughout.
-/

public section

namespace Cslib.ForMathlib.Valuation

open Submodule

variable {K Γ₀ ι ρ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- A column in the valuation-ring span must occur among the generators if a linear
functional takes a strictly larger valuation there than on every other generator.
The nonzero condition matters when the generating set is empty. -/
theorem mem_of_mem_span_of_forall_lt [Ring K] (v : Valuation K Γ₀)
    {M : Type*} [AddCommMonoid M] [Module K M]
    {c : ι → M} {t : Set ι} {i : ι} (h : c i ∈ span v.integer (c '' t))
    (f : M →ₗ[K] K) (h₀ : v (f (c i)) ≠ 0)
    (hlt : ∀ j ∈ t, j ≠ i → v (f (c j)) < v (f (c i))) : i ∈ t := by
  by_contra hi
  let B := (v.ltSubmodule (Units.mk0 _ h₀)).comap (f.restrictScalars v.integer)
  have hB : c i ∈ B := by
    apply mem_span.mp h
    rintro _ ⟨j, hj, rfl⟩
    exact hlt j hj (fun hji => hi (hji ▸ hj))
  exact lt_irrefl (v (f (c i))) hB

variable [DivisionRing K] (v : Valuation K Γ₀)

section

variable [DecidableEq ι] [DecidableEq ρ]

/-- Read a stored entry, defaulting to zero outside the input rectangle. -/
private def readTable {α : Type*} [Zero α] (table : List ((ι × ρ) × α)) (i : ι) (r : ρ) : α :=
  (table.lookup (i, r)).getD 0

/-- Reuse the same enumeration after each step. Cleared rows stay zero, so they cannot
supply another nonzero pivot. Store the residuals before recursing. -/
private def pivots (l : List (ι × ρ)) : ℕ → (ι → ρ → K) → Finset ι
  | 0, _ => ∅
  | n + 1, c =>
    match l.argmax (fun e => v (c e.1 e.2)) with
    | none => ∅
    | some (p, r) =>
      if v (c p r) = 0 then ∅
      else
        let d := fun i => c i - (c i r / c p r) • c p
        let table := l.map fun e => (e, d e.1 e.2)
        insert p (pivots l n (readTable table))

/-- Only `rows` can support nonzero entries of the input columns. Clearing one pivot row
decreases this bound without changing the ambient module. -/
private theorem pivots_spec (s : Finset ι) (l : List (ι × ρ))
    (hl : ∀ i r, (i, r) ∈ l ↔ i ∈ s) (n : ℕ) (rows : Finset ρ) (hr : rows.card = n)
    (c : ι → ρ → K) (hz : ∀ i ∈ s, ∀ r ∉ rows, c i r = 0) :
    let t := pivots v l n c
    t ⊆ s ∧ t.card ≤ n ∧ ∀ i ∈ s, c i ∈ span v.integer (c '' (t : Set ι)) := by
  have stop (m : ℕ) (a : ι → ρ → K) (ha : ∀ i ∈ s, ∀ j, a i j = 0) :
      (∅ : Finset ι) ⊆ s ∧ (∅ : Finset ι).card ≤ m ∧
        ∀ i ∈ s, a i ∈ span v.integer (a '' (↑(∅ : Finset ι) : Set ι)) := by
    simpa [funext_iff] using ha
  induction n generalizing rows c with
  | zero =>
    exact stop _ c fun i hi j => hz i hi j (by simp [Finset.card_eq_zero.mp hr])
  | succ n ih =>
    let key := fun e : ι × ρ => v (c e.1 e.2)
    cases hmax : l.argmax key with
    | none =>
      have he := List.argmax_eq_none.mp hmax
      simp only [pivots, he, List.argmax_nil]
      exact stop _ c fun i hi r => absurd ((hl i r).mpr hi) (by simp [he])
    | some e =>
      obtain ⟨p, r⟩ := e
      have hp : (p, r) ∈ l.argmax key := hmax
      have hps := (hl p r).mp (List.argmax_mem hp)
      have hle (i) (hi : i ∈ s) (j) : key (i, j) ≤ key (p, r) :=
        List.le_of_mem_argmax ((hl i j).mpr hi) hp
      unfold key at hmax
      simp only [pivots, hmax]
      split
      next h =>
        exact stop _ c fun i hi j =>
          v.zero_iff.mp (le_antisymm ((hle i hi j).trans_eq h) zero_le)
      next h =>
        have hn := v.ne_zero_iff.mp h
        have hrm : r ∈ rows := of_not_not fun hr' => hn (hz p hps r hr')
        let d := fun i => c i - (c i r / c p r) • c p
        let a := readTable (l.map fun e => (e, d e.1 e.2))
        have ha (i) (hi : i ∈ s) : a i = d i := by
          funext j
          simp [a, readTable, List.lookup_graph (fun e => d e.1 e.2) ((hl i j).mpr hi)]
        have hd (i) (hi : i ∈ s) (j) (hj : j ∉ rows.erase r) : a i j = 0 := by
          by_cases hji : j = r
          · simp [ha i hi, d, hji, hn]
          have hj' : j ∉ rows := fun hj' => hj (Finset.mem_erase.mpr ⟨hji, hj'⟩)
          simp [ha i hi, d, hz i hi j hj', hz p hps j hj']
        have hcard : (rows.erase r).card = n := by
          rw [Finset.card_erase_of_mem hrm, hr, Nat.add_sub_cancel]
        obtain ⟨ht, hc, hg⟩ := ih (rows.erase r) hcard a hd
        refine ⟨Finset.insert_subset hps ht,
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hc), fun i hi => ?_⟩
        apply mem_span.mpr
        intro P hP
        have hpP : c p ∈ P := hP ⟨p, Finset.mem_insert_self _ _, rfl⟩
        have hm (j) (hj : j ∈ s) : (c j r / c p r) • c p ∈ P := by
          have hdiv : v (c j r / c p r) ≤ 1 := by
            rw [v.map_div]
            exact div_le_one_of_le₀ (hle j hj r) zero_le
          exact P.smul_mem (⟨_, hdiv⟩ : v.integer) hpP
        apply (P.sub_mem_iff_left (hm i hi)).mp
        change d i ∈ P
        rw [← ha i hi]
        apply mem_span.mp (hg i hi)
        rintro _ ⟨j, hj, rfl⟩
        rw [ha j (ht hj)]
        exact P.sub_mem (hP ⟨j, Finset.mem_insert_of_mem hj, rfl⟩) (hm j (ht hj))

end

variable [Fintype ρ] [LinearOrder ι] [LinearOrder ρ]

/-- Choose a pivot of maximum valuation at each step, breaking ties in increasing column
and then row order. Stop when every entry is zero or the row count is exhausted. -/
def selectColumns (c : ι → ρ → K) (s : Finset ι) : Finset ι :=
  pivots v (s.sort (· ≤ ·) ×ˢ (Finset.univ : Finset ρ).sort (· ≤ ·)) (Fintype.card ρ) c

/-- At most one original label per row suffices to span all input columns with coefficients
`a` satisfying `v a ≤ 1`. The selection is independent of any subsequent linear test. -/
theorem selectColumns_spec (c : ι → ρ → K) (s : Finset ι) :
    selectColumns v c s ⊆ s ∧ (selectColumns v c s).card ≤ Fintype.card ρ ∧
      ∀ i ∈ s, c i ∈ span v.integer (c '' (selectColumns v c s : Set ι)) :=
  pivots_spec v s _ (by simp) _ Finset.univ rfl c (by simp)

end Cslib.ForMathlib.Valuation
