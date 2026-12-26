/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Mechanism.FacilityLocation.Basic
import CslibFrontier.Foundations.Data.Fintype.UpdateInduction

/-!
# Strategyproof facility location on closed real intervals

This module formalizes Moulin's characterization ([Moulin1980]) of deterministic, surjective,
strategyproof facility-location mechanisms on a closed interval `[a, b] ⊆ ℝ` (`Set.Icc a b`), along
with transfer lemmas for isometric intervals in an arbitrary metric space.

## Main definitions

* `Cslib.GameTheory.FacilityLocation.MoulinScheme`: a generalized median voter scheme on
  `Set.Icc a b` for a finite nonempty agent set `ι`, determined by an antitone family of phantom
  parameters `alpha : Finset ι → ℝ` valued in `Set.Icc a b` with `alpha ∅ = b` and
  `alpha Finset.univ = a`.
* `Cslib.GameTheory.FacilityLocation.MoulinScheme.eval`: evaluates the generalized median rule
  `min_{S} max(alpha S, max(a, sup_{i ∈ S} x i))`.

## Main results

* `Cslib.GameTheory.FacilityLocation.MoulinScheme.eval_isGroupStrategyProof`: every Moulin scheme
  defines a group-strategyproof deterministic mechanism.
* `Cslib.GameTheory.FacilityLocation.isStrategyProof_and_surjective_iff_exists_moulinScheme`:
  a deterministic rule on `Set.Icc a b` is surjective and strategyproof if and only if it is the
  evaluation map of a `MoulinScheme`.
* `Cslib.GameTheory.FacilityLocation.moulinScheme_of_isometry`: transfers any strategyproof
  mechanism preserving and surjecting onto an isometric copy of `[0, d]` in a metric space to a
  `MoulinScheme ι 0 d`.
* `Cslib.GameTheory.FacilityLocation.moulinScheme_finTwo_eq`: explicit two-agent formula
  `min (max α₀ x₀) (min (max α₁ x₁) (max x₀ x₁))`.

## References

* [Moulin1980] H. Moulin, "On strategy-proofness and single peakedness", Public Choice 35 (1980).
-/

public section

namespace Cslib.GameTheory.FacilityLocation

open Cslib.ForMathlib.Function (update_induction)

section Moulin

private noncomputable def finMax {ι : Type*} (a : ℝ) (S : Finset ι) (g : ι → ℝ) : ℝ :=
  S.fold max a g

private noncomputable def finMin {ι : Type*} (b : ℝ) (T : Finset (Finset ι))
    (g : Finset ι → ℝ) : ℝ :=
  T.fold min b g

private lemma le_finMax {ι : Type*} (a : ℝ) (S : Finset ι) (g : ι → ℝ) : a ≤ finMax a S g :=
  (Finset.le_fold_max a).mpr (Or.inl le_rfl)

private lemma mem_le_finMax {ι : Type*} (a : ℝ) {S : Finset ι} (g : ι → ℝ) {i : ι}
    (hi : i ∈ S) : g i ≤ finMax a S g :=
  (Finset.le_fold_max (g i)).mpr (Or.inr ⟨i, hi, le_rfl⟩)

private lemma finMax_le {ι : Type*} {a c : ℝ} {S : Finset ι} {g : ι → ℝ}
    (ha : a ≤ c) (hg : ∀ i ∈ S, g i ≤ c) : finMax a S g ≤ c :=
  (Finset.fold_max_le c).mpr ⟨ha, hg⟩

private lemma finMax_lt {ι : Type*} {a c : ℝ} {S : Finset ι} {g : ι → ℝ}
    (ha : a < c) (hg : ∀ i ∈ S, g i < c) : finMax a S g < c :=
  (Finset.fold_max_lt c).mpr ⟨ha, hg⟩

private lemma mid_le_of_abs_le {a b z : ℝ} (hba : b < a) (h : |a - z| ≤ |b - z|) :
    a + b ≤ 2 * z := by
  rcases abs_cases (a - z) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases (b - z) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma finMin_le {ι : Type*} (b : ℝ) {T : Finset (Finset ι)} (g : Finset ι → ℝ)
    {S : Finset ι} (hS : S ∈ T) : finMin b T g ≤ g S :=
  (Finset.fold_min_le (g S)).mpr (Or.inr ⟨S, hS, le_rfl⟩)

private lemma le_finMin {ι : Type*} {b c : ℝ} {T : Finset (Finset ι)} {g : Finset ι → ℝ}
    (hb : c ≤ b) (hg : ∀ S ∈ T, c ≤ g S) : c ≤ finMin b T g :=
  (Finset.le_fold_min c).mpr ⟨hb, hg⟩

private lemma finMin_le_base {ι : Type*} (b : ℝ) (T : Finset (Finset ι)) (g : Finset ι → ℝ) :
    finMin b T g ≤ b :=
  (Finset.fold_min_le b).mpr (Or.inl le_rfl)

private lemma exists_finMin_eq {ι : Type*} {b : ℝ} {T : Finset (Finset ι)} {g : Finset ι → ℝ}
    (hT : T.Nonempty) (hbd : ∃ S ∈ T, g S ≤ b) :
    ∃ S ∈ T, g S = finMin b T g := by
  classical
  obtain ⟨S₀, hS₀_mem, hS₀_le⟩ := T.exists_min_image g hT
  refine ⟨S₀, hS₀_mem, le_antisymm ?_ (finMin_le b g hS₀_mem)⟩
  obtain ⟨S₁, hS₁_mem, hS₁_le⟩ := hbd
  exact le_finMin ((hS₀_le S₁ hS₁_mem).trans hS₁_le) fun S hS => hS₀_le S hS

private lemma finMin_union {ι : Type*} [DecidableEq ι] (b : ℝ) (T₁ T₂ : Finset (Finset ι))
    (g : Finset ι → ℝ) :
    finMin b (T₁ ∪ T₂) g = min (finMin b T₁ g) (finMin b T₂ g) := by
  refine le_antisymm (le_min ?_ ?_) (le_finMin (min_le_of_left_le (finMin_le_base b _ _)) ?_)
  · exact le_finMin (finMin_le_base b _ _) fun S hS => finMin_le b g (Finset.mem_union_left T₂ hS)
  · exact le_finMin (finMin_le_base b _ _) fun S hS => finMin_le b g (Finset.mem_union_right T₁ hS)
  · intro S hS
    rcases Finset.mem_union.mp hS with h | h
    · exact min_le_of_left_le (finMin_le b g h)
    · exact min_le_of_right_le (finMin_le b g h)

private lemma finMin_max_right {ι : Type*} (b : ℝ) (T : Finset (Finset ι)) (g : Finset ι → ℝ)
    {t : ℝ} (ht : t ≤ b) :
    finMin b T (fun S => max (g S) t) = max (finMin b T g) t := by
  classical
  dsimp only [finMin]
  induction T using Finset.induction with
  | empty => simp [ht]
  | insert U T hU ih =>
    rw [Finset.fold_insert hU, Finset.fold_insert hU, ih, max_min_distrib_right]

/-- A **Moulin generalized median voter scheme** on `Set.Icc a b` for a finite nonempty agent
type `ι`: an antitone family of phantom thresholds `alpha : Finset ι → ℝ` taking values in
`Set.Icc a b` with boundary conditions `alpha ∅ = b` and `alpha Finset.univ = a`. -/
structure MoulinScheme (ι : Type*) [Fintype ι] (a b : ℝ) where
  /-- Coalition phantom parameters `α_S ∈ [a, b]`. -/
  alpha : Finset ι → ℝ
  /-- Every phantom parameter lies in `[a, b]`. -/
  mem_Icc : ∀ S : Finset ι, alpha S ∈ Set.Icc a b
  /-- Larger coalitions receive weakly smaller phantom thresholds. -/
  antitone : Antitone alpha
  /-- Empty coalition takes the upper endpoint `b`. -/
  boundary_empty : alpha ∅ = b
  /-- Grand coalition takes the lower endpoint `a`. -/
  boundary_univ : alpha Finset.univ = a

namespace MoulinScheme

section Eval

variable {ι : Type*} [Fintype ι] {a b : ℝ} (E : MoulinScheme ι a b)

private noncomputable def evalVal (x : ι → Set.Icc a b) : ℝ :=
  finMin b Finset.univ fun S => max (E.alpha S) (finMax a S fun i => (x i : ℝ))

private lemma evalVal_mem_Icc (x : ι → Set.Icc a b) : E.evalVal x ∈ Set.Icc a b :=
  ⟨le_finMin ((E.mem_Icc Finset.univ).1.trans (E.mem_Icc Finset.univ).2) fun S _ =>
    le_max_of_le_left (E.mem_Icc S).1, finMin_le_base b Finset.univ _⟩

/-- Evaluates a `MoulinScheme` on an agent profile `x : ι → Set.Icc a b`, returning
`min_{S} max(α_S, max(a, sup_{i ∈ S} x_i)) ∈ Set.Icc a b`. -/
noncomputable def eval (x : ι → Set.Icc a b) : Set.Icc a b :=
  ⟨E.evalVal x, E.evalVal_mem_Icc x⟩

@[simp]
private theorem eval_coe (x : ι → Set.Icc a b) : (E.eval x : ℝ) = E.evalVal x := rfl

private lemma eval_le_branch (x : ι → Set.Icc a b) (S : Finset ι) :
    (E.eval x : ℝ) ≤ max (E.alpha S) (finMax a S fun i => (x i : ℝ)) :=
  finMin_le b (T := Finset.univ)
    (fun T => max (E.alpha T) (finMax a T fun i => (x i : ℝ))) (Finset.mem_univ S)

private lemma exists_eval_witness (x : ι → Set.Icc a b) :
    ∃ S : Finset ι, max (E.alpha S) (finMax a S fun i => (x i : ℝ)) = (E.eval x : ℝ) := by
  obtain ⟨S, _, hS⟩ := exists_finMin_eq (b := b) (T := Finset.univ)
    (g := fun S => max (E.alpha S) (finMax a S fun i => (x i : ℝ))) Finset.univ_nonempty
    ⟨∅, Finset.mem_univ _, by
      have ha : a ≤ b := (E.mem_Icc ∅).1.trans (E.mem_Icc ∅).2
      rw [E.boundary_empty]
      simp [finMax, ha]⟩
  exact ⟨S, hS⟩

theorem eval_const [Nonempty ι] (y : Set.Icc a b) : E.eval (fun _ => y) = y := by
  ext
  refine le_antisymm ?_ ?_
  · have hle := E.eval_le_branch (fun _ => y) Finset.univ
    have hmax : (finMax a Finset.univ fun _ : ι => (y : ℝ)) = y :=
      ‹Nonempty ι›.elim fun i₀ => le_antisymm (finMax_le y.property.1 fun _ _ => le_rfl)
        (mem_le_finMax a (fun _ => (y : ℝ)) (Finset.mem_univ i₀))
    rwa [E.boundary_univ, hmax, max_eq_right y.property.1] at hle
  · refine le_finMin y.property.2 fun S _ => ?_
    rcases eq_or_ne S ∅ with rfl | hS
    · rw [E.boundary_empty]
      exact le_max_of_le_left y.property.2
    · obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.mp hS
      exact le_max_of_le_right (mem_le_finMax a (fun _ => (y : ℝ)) hi₀)

theorem eval_surjective [Nonempty ι] : Function.Surjective E.eval :=
  fun y => ⟨fun _ => y, E.eval_const y⟩

theorem eval_mono {x z : ι → Set.Icc a b} (hxz : ∀ i, (x i : ℝ) ≤ (z i : ℝ)) :
    (E.eval x : ℝ) ≤ E.eval z := by
  obtain ⟨S₀, hS₀⟩ := E.exists_eval_witness z
  exact (E.eval_le_branch x S₀).trans <|
    (max_le (le_max_left _ _) (le_max_of_le_right (finMax_le (le_finMax a S₀ _) fun i hi =>
      (hxz i).trans (mem_le_finMax a (fun j => (z j : ℝ)) hi)))).trans_eq hS₀

theorem lt_eval_iff (x : ι → Set.Icc a b) (y : Set.Icc a b) :
    (y : ℝ) < E.eval x ↔ (y : ℝ) < E.alpha (Finset.univ.filter fun i => (x i : ℝ) ≤ y) := by
  classical
  let Sle : Finset ι := Finset.univ.filter fun i => (x i : ℝ) ≤ y
  constructor
  · intro hy
    have hmax : (finMax a Sle fun i => (x i : ℝ)) ≤ y :=
      finMax_le y.property.1 fun i hi => (Finset.mem_filter.mp hi).2
    exact (lt_max_iff.mp (hy.trans_le (E.eval_le_branch x Sle))).resolve_right (not_lt.mpr hmax)
  · intro hy
    obtain ⟨S₀, hS₀⟩ := E.exists_eval_witness x
    rw [← hS₀]
    by_cases hsub : S₀ ⊆ Sle
    · exact lt_of_lt_of_le hy ((E.antitone hsub).trans (le_max_left _ _))
    · obtain ⟨i, hiS₀, hi_not⟩ := Finset.not_subset.mp hsub
      have hi_gt : (y : ℝ) < x i :=
        by_contra fun hle => hi_not (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hle⟩)
      exact lt_max_of_lt_right (hi_gt.trans_le (mem_le_finMax a (fun j => (x j : ℝ)) hiS₀))

theorem eval_lt_iff (x : ι → Set.Icc a b) (y : Set.Icc a b) :
    (E.eval x : ℝ) < y ↔ E.alpha (Finset.univ.filter fun i => (x i : ℝ) < y) < y := by
  classical
  let Slt : Finset ι := Finset.univ.filter fun i => (x i : ℝ) < y
  constructor
  · intro hy
    obtain ⟨S₀, hS₀⟩ := E.exists_eval_witness x
    rw [← hS₀] at hy
    have hsub : S₀ ⊆ Slt := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      (mem_le_finMax a (fun j => (x j : ℝ)) hi).trans_lt ((le_max_right _ _).trans_lt hy)⟩
    exact (E.antitone hsub).trans_lt ((le_max_left _ _).trans_lt hy)
  · intro hy
    exact (E.eval_le_branch x Slt).trans_lt <|
      max_lt hy (finMax_lt ((E.mem_Icc Slt).1.trans_lt hy) fun i hi => (Finset.mem_filter.mp hi).2)

theorem eval_isGroupStrategyProof [DecidableEq ι] [MeasurableSpace (Set.Icc a b)]
    [OpensMeasurableSpace (Set.Icc a b)] :
    (Mechanism.deterministic E.eval).IsGroupStrategyProof := by
  rw [Mechanism.isGroupStrategyProof_deterministic_iff]
  rintro x z A ⟨hle, i₀, _, hlt⟩
  let y : ℝ := (E.eval x : ℝ)
  let y' : ℝ := (E.eval (A.piecewise z x) : ℝ)
  have hne : y ≠ y' := fun heq => hlt.ne (by rw [Subtype.ext heq])
  have hdist_le : ∀ i ∈ A, |y' - (x i : ℝ)| ≤ |y - (x i : ℝ)| := fun i hi => by
    simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, y, y'] using hle i hi
  rcases lt_or_gt_of_ne hne with hy_lt | hy'_lt
  · have hA_gt (i : ι) (hi : i ∈ A) : y < (x i : ℝ) := by
      linarith [mid_le_of_abs_le hy_lt (hdist_le i hi)]
    obtain ⟨S₀, hS₀⟩ := E.exists_eval_witness x
    have hdisj : ∀ j ∈ S₀, j ∉ A := fun j hjS hjA => (hA_gt j hjA).not_ge <|
      (le_max_of_le_right (mem_le_finMax a (fun k => (x k : ℝ)) hjS)).trans_eq hS₀
    have hfin_eq : (finMax a S₀ fun j => ((A.piecewise z x j : Set.Icc a b) : ℝ)) =
        finMax a S₀ fun j => (x j : ℝ) :=
      Finset.fold_congr fun j hj => by simp [Finset.piecewise_eq_of_notMem _ _ _ (hdisj j hj)]
    exact hy_lt.not_ge ((E.eval_le_branch (A.piecewise z x) S₀).trans_eq (by rw [hfin_eq, hS₀]))
  · have hA_lt (i : ι) (hi : i ∈ A) : (x i : ℝ) < y := by
      have := mid_le_of_abs_le (a := -y') (b := -y) (z := -(x i : ℝ)) (by linarith)
        (by simpa only [neg_sub_neg, abs_sub_comm] using hdist_le i hi)
      linarith
    obtain ⟨S₁, hS₁⟩ := E.exists_eval_witness (A.piecewise z x)
    have hα : E.alpha (S₁ ∪ A) < y := (E.antitone Finset.subset_union_left).trans_lt <|
      ((le_max_left _ _).trans_eq hS₁).trans_lt hy'_lt
    have hmem_lt : ∀ j ∈ S₁ ∪ A, (x j : ℝ) < y := fun j hj => by
      by_cases hjA : j ∈ A
      · exact hA_lt j hjA
      · simpa [Finset.piecewise_eq_of_notMem _ _ _ hjA] using
          ((le_max_of_le_right
            (mem_le_finMax a _ ((Finset.mem_union.mp hj).resolve_right hjA))).trans_eq hS₁).trans_lt
            hy'_lt
    exact (E.eval_le_branch x (S₁ ∪ A)).not_gt
      (max_lt hα (finMax_lt ((E.mem_Icc _).1.trans_lt hα) hmem_lt))

theorem eval_isStrategyProof [DecidableEq ι] [MeasurableSpace (Set.Icc a b)]
    [OpensMeasurableSpace (Set.Icc a b)] :
    (Mechanism.deterministic E.eval).IsStrategyProof :=
  E.eval_isGroupStrategyProof.isStrategyProof

private lemma evalVal_update_eq [DecidableEq ι] (x : ι → Set.Icc a b) (i₀ : ι) (t : Set.Icc a b) :
    E.evalVal (Function.update x i₀ t) =
      min (E.evalVal (Function.update x i₀ ⟨b, (E.mem_Icc ∅).1.trans (E.mem_Icc ∅).2, le_rfl⟩))
        (max (E.evalVal (Function.update x i₀ ⟨a, le_rfl, (E.mem_Icc ∅).1.trans (E.mem_Icc ∅).2⟩))
          (t : ℝ)) := by
  classical
  let hab : a ≤ b := (E.mem_Icc ∅).1.trans (E.mem_Icc ∅).2
  let g : Finset ι → ℝ := fun S => max (E.alpha S) (finMax a (S.erase i₀) fun j => (x j : ℝ))
  let T₀ := Finset.univ.filter fun S : Finset ι => i₀ ∉ S
  let T₁ := Finset.univ.filter fun S : Finset ι => i₀ ∈ S
  have huniv : (Finset.univ : Finset (Finset ι)) = T₀ ∪ T₁ := by
    ext S
    simp only [T₀, T₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hxz (z : Set.Icc a b) (S : Finset ι) :
      max (E.alpha S) (finMax a S fun j => ((Function.update x i₀ z j : Set.Icc a b) : ℝ)) =
        if i₀ ∈ S then max (g S) (z : ℝ) else g S := by
    split_ifs with hi
    · have hfin : (finMax a S fun j => ((Function.update x i₀ z j : Set.Icc a b) : ℝ)) =
          max (z : ℝ) (finMax a (S.erase i₀) fun j => (x j : ℝ)) := by
        dsimp only [finMax]
        conv_lhs => rw [← Finset.insert_erase hi]
        rw [Finset.fold_insert (Finset.notMem_erase _ _), Function.update_self]
        exact congrArg _ (Finset.fold_congr fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
      rw [hfin, max_left_comm, max_comm]
    · dsimp only [g]
      rw [Finset.erase_eq_of_notMem hi]
      exact congrArg (max (E.alpha S)) (Finset.fold_congr fun j hj => by
        simp [show j ≠ i₀ from fun h => hi (h ▸ hj)])
  have hmin_eq (z : Set.Icc a b) :
      E.evalVal (Function.update x i₀ z) = min (finMin b T₀ g) (max (finMin b T₁ g) (z : ℝ)) := by
    dsimp only [evalVal]
    rw [huniv, finMin_union]
    have hT0 : (finMin b T₀ fun S => max (E.alpha S)
        (finMax a S fun i => ((Function.update x i₀ z i : Set.Icc a b) : ℝ))) = finMin b T₀ g :=
      Finset.fold_congr fun S hS => by rw [hxz z S, ite_eq_right (Finset.mem_filter.mp hS).2]
    have hT1 : (finMin b T₁ fun S => max (E.alpha S)
        (finMax a S fun i => ((Function.update x i₀ z i : Set.Icc a b) : ℝ))) =
        finMin b T₁ fun S => max (g S) (z : ℝ) :=
      Finset.fold_congr fun S hS => by rw [hxz z S, ite_eq_left (Finset.mem_filter.mp hS).2]
    rw [hT0, hT1, ← finMin_max_right b T₁ g z.property.2]
  rw [hmin_eq t, hmin_eq ⟨b, hab, le_rfl⟩, hmin_eq ⟨a, le_rfl, hab⟩,
    max_eq_right (finMin_le_base b T₁ g), min_eq_left (finMin_le_base b T₀ g),
    max_eq_left (le_finMin hab fun S _ => le_max_of_le_left (E.mem_Icc S).1)]
  rcases le_total (finMin b T₀ g) (finMin b T₁ g) with h01 | h10
  · rw [min_eq_left h01, min_eq_left (h01.trans (le_max_left _ _)), min_eq_left (le_max_left _ _)]
  · rw [min_eq_right h10]

end Eval

end MoulinScheme

section Characterization

variable {ι : Type*} [Finite ι] [Nonempty ι] {a b : ℝ}

omit [Finite ι] [Nonempty ι] in
private lemma coord_mono_of_sp [DecidableEq ι] {f : (ι → Set.Icc a b) → Set.Icc a b}
    (hf_sp : ∀ x i z, dist (f x) (x i) ≤ dist (f (Function.update x i z)) (x i))
    (x : ι → Set.Icc a b) (i : ι) {z₁ z₂ : Set.Icc a b} (hz : (z₁ : ℝ) ≤ (z₂ : ℝ)) :
    (f (Function.update x i z₁) : ℝ) ≤ (f (Function.update x i z₂) : ℝ) := by
  rcases hz.eq_or_lt with heq | hlt_z
  · rw [Subtype.ext heq]
  by_contra hlt
  push Not at hlt
  have h1 : |(f (Function.update x i z₁) : ℝ) - z₁| ≤ |(f (Function.update x i z₂) : ℝ) - z₁| := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hf_sp (Function.update x i z₁) i z₂
  have h2 : |(f (Function.update x i z₂) : ℝ) - z₂| ≤ |(f (Function.update x i z₁) : ℝ) - z₂| := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hf_sp (Function.update x i z₂) i z₁
  have hm1 := mid_le_of_abs_le hlt h1
  have hm2 := mid_le_of_abs_le (a := -(f (Function.update x i z₂) : ℝ))
    (b := -(f (Function.update x i z₁) : ℝ)) (z := -(z₂ : ℝ)) (by linarith)
    (by simpa only [neg_sub_neg, abs_sub_comm] using h2)
  linarith

omit [Nonempty ι] in
private lemma profile_mono_of_sp [DecidableEq ι] {f : (ι → Set.Icc a b) → Set.Icc a b}
    (hf_sp : ∀ x i z, dist (f x) (x i) ≤ dist (f (Function.update x i z)) (x i))
    {x y : ι → Set.Icc a b} (hxy : ∀ i, (x i : ℝ) ≤ (y i : ℝ)) :
    (f x : ℝ) ≤ (f y : ℝ) := by
  refine update_induction (P := fun z => (f x : ℝ) ≤ f z) le_rfl ?_
  intro z _ hfz i hzi _
  have h := coord_mono_of_sp hf_sp z i (z₁ := x i) (z₂ := y i) (hxy i)
  rw [← hzi, Function.update_eq_self] at h
  exact hfz.trans h

omit [Nonempty ι] in
private lemma pareto_bounds_of_sp [DecidableEq ι] {f : (ι → Set.Icc a b) → Set.Icc a b}
    (hf_sp : ∀ x i z, dist (f x) (x i) ≤ dist (f (Function.update x i z)) (x i))
    (hf_unan : ∀ c : Set.Icc a b, f (fun _ => c) = c)
    (x : ι → Set.Icc a b) {c d : Set.Icc a b}
    (hc : ∀ i, (c : ℝ) ≤ (x i : ℝ)) (hd : ∀ i, (x i : ℝ) ≤ (d : ℝ)) :
    (c : ℝ) ≤ (f x : ℝ) ∧ (f x : ℝ) ≤ (d : ℝ) :=
  ⟨by simpa [hf_unan c] using profile_mono_of_sp hf_sp hc,
    by simpa [hf_unan d] using profile_mono_of_sp hf_sp hd⟩

omit [Nonempty ι] in
private lemma no_jump_at_midpoint [DecidableEq ι] {f : (ι → Set.Icc a b) → Set.Icc a b}
    (hf_sp : ∀ x i z, dist (f x) (x i) ≤ dist (f (Function.update x i z)) (x i))
    (hf_unan : ∀ c : Set.Icc a b, f (fun _ => c) = c)
    (x : ι → Set.Icc a b) (i₀ : ι) {c η : ℝ} (hη : 0 < η)
    {wPt tPt m₁ m₂ : Set.Icc a b}
    (hm1 : (m₁ : ℝ) = c - η) (hm2 : (m₂ : ℝ) = c + η)
    (hw_lo : c - η / 2 < (wPt : ℝ)) (ht_hi : (tPt : ℝ) < c + η / 2)
    (hfw_lo : c - 9 * η < (f (Function.update x i₀ wPt) : ℝ))
    (hfw_hi : (f (Function.update x i₀ wPt) : ℝ) ≤ c - 7 * η)
    (hft_lo : c + 8 * η ≤ (f (Function.update x i₀ tPt) : ℝ)) :
    False := by
  classical
  let y : ι → Set.Icc a b := fun k => if k ≠ i₀ ∧ (x k : ℝ) < c - η then m₁ else x k
  have hphase1 := update_induction (y := y) (P := fun z =>
      c - 9 * η < (f (Function.update z i₀ wPt) : ℝ) ∧
      (f (Function.update z i₀ wPt) : ℝ) ≤ c - 7 * η ∧
      c + 8 * η ≤ (f (Function.update z i₀ tPt) : ℝ)) ⟨hfw_lo, hfw_hi, hft_lo⟩
    fun z _ ⟨ih_lo, ih_hi, ih_t⟩ j hzj hne => by
      have hj : j ≠ i₀ ∧ (x j : ℝ) < c - η :=
        by_contra fun h => hne (by simp only [y, ite_eq_right h, hzj])
      simp only [y, ite_eq_left hj]
      rw [Function.update_comm hj.1 m₁ wPt z, Function.update_comm hj.1 m₁ tPt z]
      set zw := Function.update z i₀ wPt
      set zt := Function.update z i₀ tPt
      have hmono (v : ι → Set.Icc a b) (hv : v j = x j) :
          (f v : ℝ) ≤ f (Function.update v j m₁) := by
        simpa only [← hv, Function.update_eq_self] using
          coord_mono_of_sp hf_sp v j (z₁ := x j) (z₂ := m₁) (hm1 ▸ hj.2.le)
      have ht_new : c + 8 * η ≤ (f (Function.update zt j m₁) : ℝ) :=
        ih_t.trans (hmono zt (by simp [zt, hj.1, hzj]))
      have hw_new_lo : c - 9 * η < (f (Function.update zw j m₁) : ℝ) :=
        ih_lo.trans_le (hmono zw (by simp [zw, hj.1, hzj]))
      have hj_sp : |(f (Function.update zw j m₁) : ℝ) - (c - η)| < 8 * η := by
        have h1 := hf_sp (Function.update zw j m₁) j (x j)
        rw [Function.update_idem, ← show zw j = x j by simp [zw, hj.1, hzj],
          Function.update_eq_self, Subtype.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
          Function.update_self, hm1, abs_of_nonpos (by linarith : (f zw : ℝ) - (c - η) ≤ 0)] at h1
        linarith
      have hi0_sp : |(f (Function.update zt j m₁) : ℝ) - (tPt : ℝ)| ≤
          |(f (Function.update zw j m₁) : ℝ) - (tPt : ℝ)| := by
        have h1 := hf_sp (Function.update zt j m₁) i₀ wPt
        rw [show Function.update (Function.update zt j m₁) i₀ wPt = Function.update zw j m₁ by
          simp only [zw, zt, Function.update_comm hj.1.symm, Function.update_idem]] at h1
        simpa [zt, hj.1.symm, Subtype.dist_eq, Real.dist_eq] using h1
      have hw_lt_t : (f (Function.update zw j m₁) : ℝ) < (tPt : ℝ) := by_contra fun hge => by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hi0_sp
        linarith [(abs_lt.mp hj_sp).2]
      rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)] at hi0_sp
      exact ⟨hw_new_lo, by linarith, ht_new⟩
  let x₁ := Function.update y i₀ wPt
  let x₂ : ι → Set.Icc a b := fun k => if c + η < (x₁ k : ℝ) then m₂ else x₁ k
  have hf_x2 : (f x₂ : ℝ) ≤ c - 7 * η := (profile_mono_of_sp hf_sp fun k => by
    dsimp only [x₂]
    split_ifs with h
    · exact hm2 ▸ h.le
    · exact le_rfl).trans hphase1.2.1
  have hpareto := (pareto_bounds_of_sp hf_sp hf_unan x₂ (c := m₁) (d := m₂) (fun k => by
    dsimp only [x₂]
    split_ifs with h
    · linarith
    · rcases eq_or_ne k i₀ with rfl | hki
      · simpa only [x₁, Function.update_self] using show (m₁ : ℝ) ≤ wPt by linarith
      · simp only [x₁, Function.update_of_ne hki, y, hki, ne_eq, not_false_eq_true, true_and]
        split_ifs <;> linarith) fun k => by
    dsimp only [x₂]
    split_ifs <;> linarith).1
  linarith

omit [Nonempty ι] in
private lemma coord_clamp_eq [DecidableEq ι]
    (hab : a ≤ b) {f : (ι → Set.Icc a b) → Set.Icc a b}
    (hf_sp : ∀ x i z, dist (f x) (x i) ≤ dist (f (Function.update x i z)) (x i))
    (hf_unan : ∀ c : Set.Icc a b, f (fun _ => c) = c)
    (x : ι → Set.Icc a b) (i₀ : ι) (t : Set.Icc a b) :
    (f (Function.update x i₀ t) : ℝ) =
      min (f (Function.update x i₀ ⟨b, hab, le_rfl⟩) : ℝ)
        (max (f (Function.update x i₀ ⟨a, le_rfl, hab⟩) : ℝ) (t : ℝ)) := by
  let g : Set.Icc a b → ℝ := fun s => (f (Function.update x i₀ s) : ℝ)
  let aPt : Set.Icc a b := ⟨a, le_rfl, hab⟩
  let bPt : Set.Icc a b := ⟨b, hab, le_rfl⟩
  have hg_mono : Monotone g := fun _ _ h => coord_mono_of_sp hf_sp x i₀ h
  have hg_sp (s s' : Set.Icc a b) : |g s - (s : ℝ)| ≤ |g s' - (s : ℝ)| := by
    simpa [g, Function.update_idem, Subtype.dist_eq, Real.dist_eq] using
      hf_sp (Function.update x i₀ s) i₀ s'
  have huv : g aPt ≤ g bPt := hg_mono hab
  rcases le_or_gt (t : ℝ) (g aPt) with htu | hut
  · rw [max_eq_left htu, min_eq_right huv]
    have h1 := hg_mono (show aPt ≤ t from t.property.1)
    linarith [hg_sp t aPt, le_abs_self (g t - (t : ℝ)),
      abs_of_nonneg (show 0 ≤ g aPt - (t : ℝ) by linarith)]
  · rcases le_or_gt (g bPt) (t : ℝ) with hvt | htv
    · rw [max_eq_right (huv.trans hvt), min_eq_left hvt]
      have h1 := hg_mono (show t ≤ bPt from t.property.2)
      linarith [hg_sp t bPt, neg_le_abs (g t - (t : ℝ)),
        abs_of_nonpos (show g bPt - (t : ℝ) ≤ 0 by linarith)]
    · rw [max_eq_right hut.le, min_eq_right htv.le]
      by_contra hne
      set δ := |g t - (t : ℝ)|
      have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hgap s : g s ≤ (t : ℝ) - δ ∨ (t : ℝ) + δ ≤ g s :=
        ((le_abs.mp (hg_sp t s)).imp (fun h => by linarith) fun h => by linarith).symm
      let A : Set ℝ := { y ∈ Set.range g | y ≤ (t : ℝ) - δ }
      let B : Set ℝ := { y ∈ Set.range g | (t : ℝ) + δ ≤ y }
      have hA : BddAbove A := ⟨(t : ℝ) - δ, fun _ hy => hy.2⟩
      have hB : BddBelow B := ⟨(t : ℝ) + δ, fun _ hy => hy.2⟩
      have haA : g aPt ∈ A := ⟨⟨aPt, rfl⟩, (hgap aPt).resolve_right (by linarith)⟩
      have hbB : g bPt ∈ B := ⟨⟨bPt, rfl⟩, (hgap bPt).resolve_left (by linarith)⟩
      have hu₀ : a ≤ sSup A ∧ sSup A ≤ (t : ℝ) - δ :=
        ⟨(f _).property.1.trans (le_csSup hA haA), csSup_le ⟨_, haA⟩ fun _ => And.right⟩
      have hv₀ : (t : ℝ) + δ ≤ sInf B ∧ sInf B ≤ b :=
        ⟨le_csInf ⟨_, hbB⟩ fun _ => And.right, (csInf_le hB hbB).trans (f _).property.2⟩
      set c := (sSup A + sInf B) / 2 with hc
      set η := (sInf B - sSup A) / 16 with hη_eq
      obtain ⟨_, ⟨⟨s₁, rfl⟩, hs₁A⟩, hs₁_gt⟩ :=
        (lt_csSup_iff hA ⟨_, haA⟩).mp (show sSup A - η / 4 < sSup A by linarith)
      obtain ⟨_, ⟨⟨s₂, rfl⟩, hs₂B⟩, hs₂_lt⟩ :=
        (csInf_lt_iff hB ⟨_, hbB⟩).mp (show sInf B < sInf B + η / 4 by linarith)
      have hs₁_le : g s₁ ≤ sSup A := le_csSup hA ⟨⟨s₁, rfl⟩, hs₁A⟩
      let w0 : Set.Icc a b := ⟨c - η / 4, by linarith, by linarith⟩
      let r0 : Set.Icc a b := ⟨c + η / 4, by linarith, by linarith⟩
      have hw0A : g w0 ≤ sSup A := le_csSup hA ⟨⟨w0, rfl⟩, (hgap w0).resolve_right fun hBw => by
        have := csInf_le hB ⟨⟨w0, rfl⟩, hBw⟩
        linarith [hg_sp w0 s₁, le_abs_self (g w0 - (c - η / 4)),
          abs_of_nonpos (show g s₁ - (c - η / 4) ≤ 0 by linarith)]⟩
      have hr0B : sInf B ≤ g r0 := csInf_le hB ⟨⟨r0, rfl⟩, (hgap r0).resolve_left fun hAr => by
        have := le_csSup hA ⟨⟨r0, rfl⟩, hAr⟩
        have := csInf_le hB ⟨⟨s₂, rfl⟩, hs₂B⟩
        linarith [hg_sp r0 s₂, neg_le_abs (g r0 - (c + η / 4)),
          abs_of_nonneg (show 0 ≤ g s₂ - (c + η / 4) by linarith)]⟩
      exact no_jump_at_midpoint hf_sp hf_unan x i₀ (by linarith) (wPt := max w0 s₁) (tPt := r0)
        (m₁ := ⟨c - η, by linarith, by linarith⟩) (m₂ := ⟨c + η, by linarith, by linarith⟩) rfl rfl
        ((show c - η / 2 < c - η / 4 by linarith).trans_le (le_max_left w0 s₁))
        (show c + η / 4 < c + η / 2 by linarith)
        ((by linarith : c - 9 * η < g s₁).trans_le (hg_mono (le_max_right w0 s₁)))
        (((max_choice w0 s₁).elim (·.symm ▸ hw0A) (·.symm ▸ hs₁_le)).trans (by linarith))
        (le_trans (by linarith) hr0B)

/-- A deterministic facility-location mechanism on a nonempty closed interval `Set.Icc a b` is
strategyproof and surjective if and only if it is the evaluation map of a `MoulinScheme`. -/
theorem isStrategyProof_and_surjective_iff_exists_moulinScheme
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {a b : ℝ} (hab : a ≤ b)
    [MeasurableSpace (Set.Icc a b)] [OpensMeasurableSpace (Set.Icc a b)]
    (f : (ι → Set.Icc a b) → Set.Icc a b) :
    ((Mechanism.deterministic f).IsStrategyProof ∧ Function.Surjective f) ↔
      ∃ E : MoulinScheme ι a b, f = E.eval := by
  classical
  refine ⟨?_, fun ⟨E, hE⟩ => hE ▸ ⟨E.eval_isStrategyProof, E.eval_surjective⟩⟩
  rintro ⟨hf_sp, hf_onto⟩
  have hsp := (Mechanism.isStrategyProof_deterministic_iff f).mp hf_sp
  have hf_sp' x i z : dist (f x) (x i) ≤ dist (f (Function.update x i z)) (x i) :=
    (dist_comm (f x) (x i)).trans_le ((hsp x i z).trans_eq (dist_comm (x i) _))
  have hf_unan := unanimous_of_surjective_isStrategyProof hf_sp hf_onto
  let aPt : Set.Icc a b := ⟨a, le_rfl, hab⟩
  let bPt : Set.Icc a b := ⟨b, hab, le_rfl⟩
  let indProf : Finset ι → ι → Set.Icc a b := fun S i => if i ∈ S then aPt else bPt
  let E : MoulinScheme ι a b :=
    { alpha := fun S => (f (indProf S) : ℝ)
      mem_Icc := fun S => (f (indProf S)).property
      antitone := fun S T hST => profile_mono_of_sp hf_sp' fun i => by
        by_cases hS : i ∈ S
        · simp [indProf, hS, hST hS]
        · by_cases hT : i ∈ T <;> simp [indProf, hS, hT, aPt, bPt, hab]
      boundary_empty := by simp [indProf, hf_unan, bPt]
      boundary_univ := by simp [indProf, hf_unan, aPt] }
  refine ⟨E, funext fun x => Subtype.ext ?_⟩
  suffices h : ∀ (n : ℕ) (y : ι → Set.Icc a b),
      (Finset.univ.filter fun i => y i ≠ aPt ∧ y i ≠ bPt).card = n →
      (f y : ℝ) = E.evalVal y from h _ x rfl
  intro n
  induction n with
  | zero =>
    intro y hcard
    let S := Finset.univ.filter fun i => y i = aPt
    rw [show y = indProf S from funext fun i => by
      by_cases hia : y i = aPt
      · simp only [indProf, S, Finset.mem_filter, Finset.mem_univ, true_and, hia, ↓reduceIte]
      · simpa only [indProf, S, Finset.mem_filter, Finset.mem_univ, true_and, hia, ↓reduceIte] using
          by_contra fun hib => Finset.notMem_empty i
            (Finset.card_eq_zero.mp hcard ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hia, hib⟩)]
    refine le_antisymm (le_finMin (f (indProf S)).property.2 fun T _ => ?_) <|
      (E.eval_le_branch (indProf S) S).trans_eq <| max_eq_left <|
        (finMax_le le_rfl fun k hk => by simp [indProf, hk, aPt]).trans (f (indProf S)).property.1
    by_cases hTS : T ⊆ S
    · exact le_max_of_le_left (E.antitone hTS)
    · obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp hTS
      exact le_max_of_le_right ((f (indProf S)).property.2.trans <| by
        simpa [indProf, hjS, bPt] using mem_le_finMax a (fun k => (indProf S k : ℝ)) hjT)
  | succ k ih =>
    intro y hcard
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_eq (Nat.succ_pos k) hcard.symm)
    have hcard_upd (z : Set.Icc a b) (hz : z = aPt ∨ z = bPt) :
        (Finset.univ.filter fun i =>
          Function.update y i₀ z i ≠ aPt ∧ Function.update y i₀ z i ≠ bPt).card = k := by
      rw [show (Finset.univ.filter fun i => Function.update y i₀ z i ≠ aPt ∧
            Function.update y i₀ z i ≠ bPt) =
          (Finset.univ.filter fun i => y i ≠ aPt ∧ y i ≠ bPt).erase i₀ from Finset.ext fun j => by
            rcases eq_or_ne j i₀ with rfl | hj <;> rcases hz with rfl | rfl <;> simp [*],
        Finset.card_erase_of_mem hi₀, hcard, Nat.add_sub_cancel]
    rw [← Function.update_eq_self i₀ y, coord_clamp_eq hab hf_sp' hf_unan y i₀ (y i₀),
      ih _ (hcard_upd aPt (Or.inl rfl)), ih _ (hcard_upd bPt (Or.inr rfl)),
      ← E.evalVal_update_eq y i₀ (y i₀), Function.update_eq_self]

/-- Transfers a strategyproof mechanism on any metric space `G` that preserves and surjects onto
the image of an isometric embedding `φ : Set.Icc 0 d → G` to a `MoulinScheme ι 0 d`. -/
theorem moulinScheme_of_isometry {ι G : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [MetricSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    {d : ℝ} (hd : 0 ≤ d) (φ : Set.Icc (0 : ℝ) d → G) (hφ : Isometry φ)
    {f : (ι → G) → G} (hf_sp : (Mechanism.deterministic f).IsStrategyProof)
    (hf_range : ∀ x : ι → G, (∀ i, x i ∈ Set.range φ) → f x ∈ Set.range φ)
    (hf_onto : ∀ y ∈ Set.range φ, ∃ x : ι → G, (∀ i, x i ∈ Set.range φ) ∧ f x = y) :
    ∃ E : MoulinScheme ι 0 d, ∀ x : ι → Set.Icc (0 : ℝ) d,
      f (fun i => φ (x i)) = φ (E.eval x) := by
  classical
  have hf'_mem : ∀ x : ι → Set.Icc (0 : ℝ) d, f (fun i => φ (x i)) ∈ Set.range φ :=
    fun x => hf_range (fun i => φ (x i)) fun i => ⟨x i, rfl⟩
  let f' : (ι → Set.Icc (0 : ℝ) d) → Set.Icc (0 : ℝ) d := fun x => Classical.choose (hf'_mem x)
  have hf'_spec : ∀ x, φ (f' x) = f (fun i => φ (x i)) := fun x => Classical.choose_spec (hf'_mem x)
  have hf'_sp : (Mechanism.deterministic f').IsStrategyProof := by
    rw [Mechanism.isStrategyProof_deterministic_iff]
    intro x i z
    have hsp := (Mechanism.isStrategyProof_deterministic_iff f).mp hf_sp (fun j => φ (x j)) i (φ z)
    rw [show Function.update (fun j => φ (x j)) i (φ z) =
        fun j => φ (Function.update x i z j) from
          funext fun j => (Function.apply_update (fun _ => φ) x i z j).symm,
      ← hf'_spec x, ← hf'_spec (Function.update x i z)] at hsp
    simpa only [hφ.dist_eq] using hsp
  have hf'_onto : Function.Surjective f' := by
    intro y
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := hf_onto (φ y) ⟨y, rfl⟩
    refine ⟨fun i => Classical.choose (hx₀_mem i), hφ.injective ?_⟩
    rw [hf'_spec, show (fun i => φ (Classical.choose (hx₀_mem i))) = x₀ from
      funext fun i => Classical.choose_spec (hx₀_mem i), hx₀_eq]
  obtain ⟨E, hE⟩ :=
    (isStrategyProof_and_surjective_iff_exists_moulinScheme hd f').mp ⟨hf'_sp, hf'_onto⟩
  exact ⟨E, fun x => by rw [← hf'_spec x, hE]⟩

/-- Explicit two-agent formula for a `MoulinScheme (Fin 2) a b`: `(E.eval x : ℝ)` equals
`min (max (E.alpha {0}) (x 0 : ℝ))` paired with
`min (max (E.alpha {1}) (x 1 : ℝ)) (max (x 0 : ℝ) (x 1 : ℝ))`. -/
theorem moulinScheme_finTwo_eq {a b : ℝ} (E : MoulinScheme (Fin 2) a b)
    (x : Fin 2 → Set.Icc a b) :
    (E.eval x : ℝ) =
      min (max (E.alpha {0}) (x 0 : ℝ))
        (min (max (E.alpha {1}) (x 1 : ℝ)) (max (x 0 : ℝ) (x 1 : ℝ))) := by
  classical
  have hmem (j : Fin 2) : max (E.alpha {j}) (finMax a {j} fun i => (x i : ℝ)) =
      max (E.alpha {j}) (x j : ℝ) := by
    simp [finMax, max_eq_left (x j).property.1]
  have hu : (finMax a Finset.univ fun i => (x i : ℝ)) = max (x 0 : ℝ) (x 1 : ℝ) :=
    le_antisymm (finMax_le (le_max_of_le_left (x 0).property.1) fun i _ => by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _)
      (max_le (mem_le_finMax a (fun i => (x i : ℝ)) (Finset.mem_univ (0 : Fin 2)))
        (mem_le_finMax a (fun i => (x i : ℝ)) (Finset.mem_univ (1 : Fin 2))))
  rw [MoulinScheme.eval_coe, MoulinScheme.evalVal]
  refine le_antisymm (le_min ((E.eval_le_branch x {0}).trans_eq (hmem 0))
    (le_min ((E.eval_le_branch x {1}).trans_eq (hmem 1))
      ((E.eval_le_branch x Finset.univ).trans_eq <| by
        rw [E.boundary_univ, hu, max_eq_right (le_max_of_le_left (x 0).property.1)])))
    (le_finMin ((min_le_right _ _).trans ((min_le_right _ _).trans
      (max_le (x 0).property.2 (x 1).property.2))) fun S _ => ?_)
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · exact (min_le_right _ _).trans <| (min_le_right _ _).trans <| le_max_of_le_right <|
      max_le (mem_le_finMax a (fun i => (x i : ℝ)) h0) (mem_le_finMax a (fun i => (x i : ℝ)) h1)
  · exact (min_le_left _ _).trans <| max_le ((E.antitone fun i hi => by
      fin_cases i <;> simp_all).trans (le_max_left _ _))
      ((mem_le_finMax a (fun i => (x i : ℝ)) h0).trans (le_max_right _ _))
  · exact (min_le_right _ _).trans <| (min_le_left _ _).trans <|
      max_le ((E.antitone fun i hi => by fin_cases i <;> simp_all).trans (le_max_left _ _))
        ((mem_le_finMax a (fun i => (x i : ℝ)) h1).trans (le_max_right _ _))
  · have hemp : S = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by fin_cases i <;> simp_all
    rw [hemp, E.boundary_empty]
    exact (min_le_right _ _).trans <| (min_le_right _ _).trans <|
      (max_le (x 0).property.2 (x 1).property.2).trans (le_max_left _ _)

end Characterization

end Moulin

end Cslib.GameTheory.FacilityLocation
