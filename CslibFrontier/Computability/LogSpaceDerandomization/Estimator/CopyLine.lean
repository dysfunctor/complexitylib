/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Exact
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowStep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Copies of a table

A vertex of the next stage is a vertex of the current one and a symbol. The table of a copy line is
a table of the current stage, read at the parents of its vertices that have two given symbols, with
a weight of the parent of the source. The symbols move to the suffixes of the masks.

## Main definitions

* `copyTable`: the copy of a table.

## Main results

* `retainedMask_parent`: the mask of a vertex by its parent.
* `sum_parent_le`: the nonnegative sum comparison on one fixed-symbol fibre.
* `rootDistPow_copyTable_le`: the error of a copy.
* `conditionalTableMean_copyTable`: the mean of a copy with a deterministic weight.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 7.2, (7.3) (preprint, not peer reviewed).
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.LogSpaceEstimation NormalizedMoments HierarchyBase
open scoped BigOperators

variable {P J : ℕ} [Fact P.Prime] {HP : FourthRootHierarchyParams 16 1 16 32 8}

/-- A vertex is determined by its parent and its symbol. -/
theorem parent_mul_add_symbol (x : ZMod P) :
    ((HP.m + 1 : ℕ) : ZMod P) * parent HP x + ((symbol HP x).val : ZMod P) = x := by
  unfold parent symbol
  rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_zmod_val]

theorem eq_of_parent_eq {x y : ZMod P} (hp : parent HP x = parent HP y)
    (hs : symbol HP x = symbol HP y) : x = y := by
  rw [← parent_mul_add_symbol (HP := HP) x, ← parent_mul_add_symbol (HP := HP) y, hp, hs]

/-- The mask of a vertex is the mask of its parent, with its symbol in front of the suffix. -/
theorem retainedMask_parent (t : Fin J) (k : ℕ) (st : List (ZMod P)) (σ : Environment P J)
    (x : ZMod P) : retainedMask t (side P k) ((HP.m + 1 : ℕ) : ZMod P)
      (((symbol HP x).val : ZMod P) :: st) σ (parent HP x) ↔
      retainedMask t (side P k) ((HP.m + 1 : ℕ) : ZMod P) st σ x := by
  unfold retainedMask
  rw [CopyPadding.identifier_cons, parent_mul_add_symbol]

open Classical in
/-- The nonnegative sum on a fixed-symbol fibre is bounded by the sum on its parent mask. -/
theorem sum_parent_le (i : Fin (HP.m + 1)) (t : Fin J) (k : ℕ) (st : List (ZMod P))
    (σ : Environment P J) (f : ZMod P → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ {x | retainedMask t (side P k) ((HP.m + 1 : ℕ) : ZMod P) st σ x} with
      symbol HP x = i, f (parent HP x)) ≤
      ∑ y ∈ {y | retainedMask t (side P k) ((HP.m + 1 : ℕ) : ZMod P)
        ((i.val : ZMod P) :: st) σ y}, f y := by
  let S : Finset (ZMod P) := {x ∈ {x | retainedMask t (side P k) ((HP.m + 1 : ℕ) : ZMod P)
      st σ x} | symbol HP x = i}
  have hinj : Set.InjOn (parent HP) (S : Set (ZMod P)) := by
    intro x hx y hy hxy
    exact eq_of_parent_eq hxy ((mem_filter.mp (mem_coe.mp hx)).2.trans
      (mem_filter.mp (mem_coe.mp hy)).2.symm)
  rw [← sum_image (f := f) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => hf y
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  obtain ⟨hx, hsym⟩ := mem_filter.mp hx
  have h := (retainedMask_parent (HP := HP) t k st σ x).mpr (mem_filter.mp hx).2
  rw [hsym] at h
  exact mem_filter.mpr ⟨mem_univ _, h⟩

variable (HP) in
/-- The copy of the table `T` with the weight `w`, at the symbols `i` and `j`. -/
@[expose] noncomputable def copyTable (i j : Fin (HP.m + 1)) (w : Environment P J → ZMod P → ℝ)
    (T : Environment P J → ZMod P → ZMod P → ℝ) (σ : Environment P J) (x y : ZMod P) : ℝ :=
  if symbol HP x = i ∧ symbol HP y = j then w σ (parent HP x) * T σ (parent HP x) (parent HP y)
  else 0

/-- Copying with weights in `[0, 1]` preserves the range `[0, C]` of the table. -/
theorem copyTable_mem {i j : Fin (HP.m + 1)} {w : Environment P J → ZMod P → ℝ}
    {T : Environment P J → ZMod P → ZMod P → ℝ} {C : ℝ} (hw : ∀ σ x, w σ x ∈ Set.Icc 0 1)
    (hT : ∀ σ x y, T σ x y ∈ Set.Icc 0 C) (σ : Environment P J) (x y : ZMod P) :
    copyTable HP i j w T σ x y ∈ Set.Icc 0 C := by
  have hC : 0 ≤ C := (hT σ x y).1.trans (hT σ x y).2
  unfold copyTable
  split_ifs
  · exact ⟨mul_nonneg (hw _ _).1 (hT _ _ _).1,
      (mul_le_of_le_one_left (hT _ _ _).1 (hw _ _).2).trans (hT _ _ _).2⟩
  · exact ⟨le_rfl, hC⟩

theorem copyTable_zero_off {i j : Fin (HP.m + 1)} {w : Environment P J → ZMod P → ℝ}
    {T : Environment P J → ZMod P → ZMod P → ℝ} {t : Fin J} {k : ℕ} {st : List (ZMod P)}
    (hT : ∀ σ x y, ¬retainedMask t (side P k) ((HP.m + 1 : ℕ) : ZMod P)
      ((j.val : ZMod P) :: st) σ y → T σ x y = 0) (σ : Environment P J) (x y : ZMod P)
    (hy : ¬retainedMask t (side P k) ((HP.m + 1 : ℕ) : ZMod P) st σ y) :
    copyTable HP i j w T σ x y = 0 := by
  unfold copyTable
  split_ifs with h
  · rw [hT _ _ _ fun h' => hy ?_, mul_zero]
    rw [← h.2] at h'
    exact (retainedMask_parent t k st σ y).1 h'
  · rfl

open Classical in
/-- **The error of a copy.** The weight is paid once for every nonzero entry of a row. -/
theorem rootDistPow_copyTable_le {i j : Fin (HP.m + 1)} {s t : Fin J} {ks kt K : ℕ}
    (ss st : List (ZMod P)) {N u C : ℝ} (hNu : 0 ≤ N * u)
    {w w' : Environment P J → ZMod P → ℝ} {T T' : Environment P J → ZMod P → ZMod P → ℝ}
    (hw : ∀ σ x, w σ x ∈ Set.Icc 0 1) (hw' : ∀ σ x, w' σ x ∈ Set.Icc 0 1)
    (hT : ∀ σ x y, T σ x y ∈ Set.Icc 0 C) (hT' : ∀ σ x y, T' σ x y ∈ Set.Icc 0 C)
    (hrow : ∀ σ x, #{y ∈ ({y | retainedMask t (side P kt) ((HP.m + 1 : ℕ) : ZMod P)
      ((j.val : ZMod P) :: st) σ y} : Finset (ZMod P)) | T' σ x y ≠ 0} ≤ K) :
    rootDistPow 4 N u (retainedMask s (side P ks) ((HP.m + 1 : ℕ) : ZMod P) ss)
        (retainedMask t (side P kt) ((HP.m + 1 : ℕ) : ZMod P) st) (copyTable HP i j w T)
        (copyTable HP i j w' T') ≤
      8 * (rootDistPow 4 N u
        (retainedMask s (side P ks) ((HP.m + 1 : ℕ) : ZMod P) ((i.val : ZMod P) :: ss))
        (retainedMask t (side P kt) ((HP.m + 1 : ℕ) : ZMod P) ((j.val : ZMod P) :: st)) T T' +
        C * K * vertexNormPow 4 N u
          (retainedMask s (side P ks) ((HP.m + 1 : ℕ) : ZMod P) ((i.val : ZMod P) :: ss))
          fun σ x => w σ x ^ (4⁻¹ : ℝ) - w' σ x ^ (4⁻¹ : ℝ)) := by
  set X := retainedMask (J := J) s (side P ks) ((HP.m + 1 : ℕ) : ZMod P) ss
  set Y := retainedMask (J := J) t (side P kt) ((HP.m + 1 : ℕ) : ZMod P) st
  set X' := retainedMask (J := J) s (side P ks) ((HP.m + 1 : ℕ) : ZMod P) ((i.val : ZMod P) :: ss)
  set Y' := retainedMask (J := J) t (side P kt) ((HP.m + 1 : ℕ) : ZMod P) ((j.val : ZMod P) :: st)
  have hC : 0 ≤ C := (hT (Classical.arbitrary _) 0 0).1.trans (hT (Classical.arbitrary _) 0 0).2
  let f (σ : Environment P J) (x y : ZMod P) : ℝ :=
    |(w σ x * T σ x y) ^ (4⁻¹ : ℝ) - (w' σ x * T' σ x y) ^ (4⁻¹ : ℝ)| ^ 4
  have hf0 (σ x y) : 0 ≤ f σ x y := by positivity
  -- the vertices with the symbols, by their parents
  have hcopy (σ : Environment P J) : ∑ x ∈ ({x | X σ x} : Finset (ZMod P)),
      ∑ y ∈ ({y | Y σ y} : Finset (ZMod P)),
        |copyTable HP i j w T σ x y ^ (4⁻¹ : ℝ) - copyTable HP i j w' T' σ x y ^ (4⁻¹ : ℝ)| ^ 4 ≤
      ∑ x ∈ ({x | X' σ x} : Finset (ZMod P)), ∑ y ∈ ({y | Y' σ y} : Finset (ZMod P)),
        f σ x y := by
    have hstep : ∑ x ∈ ({x | X σ x} : Finset (ZMod P)),
        ∑ y ∈ ({y | Y σ y} : Finset (ZMod P)),
          |copyTable HP i j w T σ x y ^ (4⁻¹ : ℝ) -
            copyTable HP i j w' T' σ x y ^ (4⁻¹ : ℝ)| ^ 4 =
        ∑ x ∈ ({x | X σ x} : Finset (ZMod P)) with symbol HP x = i,
          ∑ y ∈ ({y | Y σ y} : Finset (ZMod P)) with symbol HP y = j,
            f σ (parent HP x) (parent HP y) := by
      conv_rhs => rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : symbol HP x = i
      · rw [ite_eq_left hx]
        conv_rhs => rw [sum_filter]
        refine sum_congr rfl fun y _ => ?_
        by_cases hy : symbol HP y = j <;> simp [copyTable, f, hx, hy]
      · rw [ite_eq_right hx]
        exact sum_eq_zero fun y _ => by simp [copyTable, hx]
    rw [hstep]
    refine (sum_le_sum fun x _ => sum_parent_le j t kt st σ _ (hf0 σ (parent HP x))).trans ?_
    exact sum_parent_le i s ks ss σ _ fun x => sum_nonneg fun y _ => hf0 σ x y
  have hpoint (σ x y) : f σ x y ≤ 8 * (|T σ x y ^ (4⁻¹ : ℝ) - T' σ x y ^ (4⁻¹ : ℝ)| ^ 4 +
      if T' σ x y ≠ 0 then C * |w σ x ^ (4⁻¹ : ℝ) - w' σ x ^ (4⁻¹ : ℝ)| ^ 4 else 0) := by
    have hT0 := hT σ x y
    have hT0' := hT' σ x y
    have hw0 := hw σ x
    have hw0' := hw' σ x
    have h := root_mul_sub_pow_le four_ne_zero hT0.1 hT0'.1 hw0.1 hw0'.1
    have h8 : (2 : ℝ) ^ 3 = 8 := by norm_num
    simp only [Nat.cast_ofNat, Nat.reduceSub, h8] at h
    simp only [f]
    rw [mul_comm (w σ x), mul_comm (w' σ x)]
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_left (by positivity) hw0.2) ?_) (by norm_num))
    split_ifs with h0
    · exact mul_le_mul_of_nonneg_right hT0'.2 (by positivity)
    · rw [not_not.1 h0, zero_mul]
  have hsum (σ : Environment P J) : ∑ x ∈ ({x | X' σ x} : Finset (ZMod P)),
      ∑ y ∈ ({y | Y' σ y} : Finset (ZMod P)), f σ x y ≤
      8 * (∑ x ∈ ({x | X' σ x} : Finset (ZMod P)), ∑ y ∈ ({y | Y' σ y} : Finset (ZMod P)),
        |T σ x y ^ (4⁻¹ : ℝ) - T' σ x y ^ (4⁻¹ : ℝ)| ^ 4 +
        C * K * ∑ x ∈ ({x | X' σ x} : Finset (ZMod P)),
          |w σ x ^ (4⁻¹ : ℝ) - w' σ x ^ (4⁻¹ : ℝ)| ^ 4) := by
    rw [mul_sum (s := filter _ _) (a := C * K), ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun x _ => ?_
    refine (sum_le_sum fun y _ => hpoint σ x y).trans ?_
    rw [← mul_sum, sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by norm_num)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    calc _ ≤ (K : ℝ) * (C * |w σ x ^ (4⁻¹ : ℝ) - w' σ x ^ (4⁻¹ : ℝ)| ^ 4) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hrow σ x) (by positivity)
      _ = _ := by ring
  simp only [rootDistPow, rowNormPow, vertexNormPow, Nat.cast_ofNat]
  rw [mul_left_comm (C * K), ← mul_add, mul_left_comm 8]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hNu)
  rw [mul_expect (s := univ) (a := C * K), ← expect_add_distrib, mul_expect]
  exact expect_le_expect fun σ _ => (hcopy σ).trans (hsum σ)

open Classical in
/-- The mean of a copy with a deterministic weight. -/
theorem conditionalTableMean_copyTable {i j : Fin (HP.m + 1)} {s t : Fin J} {ks kt : ℕ}
    (ss st : List (ZMod P)) (w : ZMod P → ℝ) (T : Environment P J → ZMod P → ZMod P → ℝ)
    (x y : ZMod P) :
    conditionalTableMean (retainedMask s (side P ks) ((HP.m + 1 : ℕ) : ZMod P) ss)
        (retainedMask t (side P kt) ((HP.m + 1 : ℕ) : ZMod P) st)
        (copyTable HP i j (fun _ => w) T) x y =
      if symbol HP x = i ∧ symbol HP y = j then w (parent HP x) * conditionalTableMean
        (retainedMask s (side P ks) ((HP.m + 1 : ℕ) : ZMod P) ((i.val : ZMod P) :: ss))
        (retainedMask t (side P kt) ((HP.m + 1 : ℕ) : ZMod P) ((j.val : ZMod P) :: st)) T
        (parent HP x) (parent HP y) else 0 := by
  unfold conditionalTableMean copyTable
  split_ifs with h
  · rw [← mul_expect]
    congr 1
    refine congrArg (fun S : Finset (Environment P J) =>
      𝔼 σ ∈ S, T σ (parent HP x) (parent HP y)) (filter_congr fun σ _ => ?_)
    rw [← h.1, ← h.2, retainedMask_parent, retainedMask_parent]
  · exact expect_const_zero _

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
