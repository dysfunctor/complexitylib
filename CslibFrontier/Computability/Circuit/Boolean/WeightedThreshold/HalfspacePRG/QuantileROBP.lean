/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Inductive Quantile-Rounding Sandwiching ROBPs

Inductive quantile-rounding sandwiching read-once branching programs for additive real-valued
thresholds ([MekaZuckerman2013]; [GopalanODonnellWuZuckerman2010]): for any additive function
`∑ i, B i (x i) ≤ θ` on `Fin L → X` (with arbitrary unbounded real values `B i`), width-`(W + 1)`
read-once branching programs `upperSumROBP` and `lowerSumROBP` satisfy
`upperSumROBP ≤ decide (∑ B ≤ θ) ≤ lowerSumROBP` pointwise and agree on all but a `2 * L / W`
fraction of uniform inputs (`dens_lowerSumROBP_sub_upperSumROBP_le`), with zero precision
assumptions on the weights.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.upperSumROBP`,
  `Cslib.Circuits.Boolean.WeightedThreshold.lowerSumROBP`: quantile-rounding sandwiching ROBPs.
* `Cslib.Circuits.Boolean.WeightedThreshold.splitPrefixEquiv`: prefix/suffix splitting equivalence.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.dens_lowerSumROBP_sub_upperSumROBP_le`: sandwich gap.
* `Cslib.Circuits.Boolean.WeightedThreshold.abs_dens_sum_le_sub_of_robp_fool`: sandwiching ROBP
  transfer for real-valued additive threshold tests.

## References

* [P. Gopalan, R. O'Donnell, Y. Wu, D. Zuckerman, *Fooling Functions of Halfspaces under Product
  Distributions*][GopalanODonnellWuZuckerman2010]
* [R. Meka, D. Zuckerman, *Pseudorandom Generators for Polynomial Threshold
  Functions*][MekaZuckerman2013]
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open BranchingPrograms Finset Real
open scoped BigOperators

/-! ### Section 2: Inductive Quantile-Rounding Sandwiching ROBPs -/

section QuantileROBP

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- Sorted values `v : Fin |Ω| → ℝ` of `f : Ω → ℝ`, monotone nondecreasing, with the exact same
value counts as `f`. -/
private noncomputable def sortedValues (f : Ω → ℝ) : Fin (Fintype.card Ω) → ℝ :=
  let e : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
  let cmp : Fin (Fintype.card Ω) → Fin (Fintype.card Ω) → Prop :=
    fun i j => f (e.symm i) < f (e.symm j) ∨ (f (e.symm i) = f (e.symm j) ∧ i ≤ j)
  haveI : Std.Total cmp := ⟨fun i j => by
    dsimp only [cmp]
    rcases lt_trichotomy (f (e.symm i)) (f (e.symm j)) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total i j with hij | hji
      · exact Or.inl (Or.inr ⟨h, hij⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hji⟩)
    · exact Or.inr (Or.inl h)⟩
  haveI : IsTrans (Fin (Fintype.card Ω)) cmp := ⟨fun i j k hij hjk => by
    dsimp only [cmp] at hij hjk ⊢
    rcases hij with h1 | ⟨he1, hl1⟩ <;> rcases hjk with h2 | ⟨he2, hl2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, hl1.trans hl2⟩⟩
  haveI : Std.Antisymm cmp := ⟨fun i j hij hji => by
    dsimp only [cmp] at hij hji
    rcases hij with h1 | ⟨he1, hl1⟩
    · rcases hji with h2 | ⟨he2, _⟩
      · exact (lt_asymm h1 h2).elim
      · exact (ne_of_lt h1 he2.symm).elim
    · rcases hji with h2 | ⟨_, hl2⟩
      · exact (ne_of_lt h2 he1.symm).elim
      · exact le_antisymm hl1 hl2⟩
  let L := (univ : Finset (Fin (Fintype.card Ω))).sort cmp
  have hlen : L.length = Fintype.card Ω := (length_sort cmp).trans (by simp)
  fun r => f (e.symm (L.get (r.cast hlen.symm)))

omit [Nonempty Ω] in
private theorem sortedValues_spec (f : Ω → ℝ) :
    Monotone (sortedValues f) ∧
    ∃ σ : Fin (Fintype.card Ω) ≃ Ω, ∀ r, sortedValues f r = f (σ r) := by
  classical
  let e : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
  let cmp : Fin (Fintype.card Ω) → Fin (Fintype.card Ω) → Prop :=
    fun i j => f (e.symm i) < f (e.symm j) ∨ (f (e.symm i) = f (e.symm j) ∧ i ≤ j)
  have htot : Std.Total cmp := ⟨fun i j => by
    dsimp only [cmp]
    rcases lt_trichotomy (f (e.symm i)) (f (e.symm j)) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total i j with hij | hji
      · exact Or.inl (Or.inr ⟨h, hij⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hji⟩)
    · exact Or.inr (Or.inl h)⟩
  have htr : IsTrans (Fin (Fintype.card Ω)) cmp := ⟨fun i j k hij hjk => by
    dsimp only [cmp] at hij hjk ⊢
    rcases hij with h1 | ⟨he1, hl1⟩ <;> rcases hjk with h2 | ⟨he2, hl2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, hl1.trans hl2⟩⟩
  have hanti : Std.Antisymm cmp := ⟨fun i j hij hji => by
    dsimp only [cmp] at hij hji
    rcases hij with h1 | ⟨he1, hl1⟩
    · rcases hji with h2 | ⟨he2, _⟩
      · exact (lt_asymm h1 h2).elim
      · exact (ne_of_lt h1 he2.symm).elim
    · rcases hji with h2 | ⟨_, hl2⟩
      · exact (ne_of_lt h2 he1.symm).elim
      · exact le_antisymm hl1 hl2⟩
  let L := (univ : Finset (Fin (Fintype.card Ω))).sort cmp
  have hlen : L.length = Fintype.card Ω := (length_sort cmp).trans (by simp)
  have hnd : L.Nodup := sort_nodup _ cmp
  have hpw := pairwise_sort (univ : Finset (Fin (Fintype.card Ω))) cmp
  let g : Fin (Fintype.card Ω) → Fin (Fintype.card Ω) := fun r => L.get (r.cast hlen.symm)
  have hginj : Function.Injective g := fun r₁ r₂ h => by
    have h' := hnd.get_inj_iff.mp h
    exact Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val h')
  have hgbi : Function.Bijective g := Fintype.bijective_iff_injective_and_card g |>.mpr ⟨hginj, rfl⟩
  let σ : Fin (Fintype.card Ω) ≃ Ω := (Equiv.ofBijective g hgbi).trans e.symm
  refine ⟨fun r₁ r₂ hle => ?_, σ, fun _ => rfl⟩
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have hc := List.pairwise_iff_get.mp hpw (r₁.cast hlen.symm) (r₂.cast hlen.symm) hlt
    rcases hc with h1 | ⟨h2, _⟩
    · exact h1.le
    · exact h2.le

/-- `W + 1` exact quantiles of `f : Ω → ℝ` for `1 ≤ W`:
`quantiles f W r` is `sortedValues f (min (M - 1) (r * M / W))` for `r < W` and `max f` at `W`. -/
private noncomputable def quantiles (f : Ω → ℝ) (W : ℕ) (r : Fin (W + 1)) : ℝ :=
  let M := Fintype.card Ω
  have hM : 0 < M := Fintype.card_pos
  let idx : ℕ := if r.val < W then min (M - 1) (r.val * M / W) else M - 1
  sortedValues f ⟨idx, by dsimp only [idx]; split_ifs <;> omega⟩

private theorem quantiles_mono (f : Ω → ℝ) (W : ℕ) : Monotone (quantiles f W) := by
  intro r₁ r₂ hle
  have hmv := (sortedValues_spec f).1
  have hle' : r₁.val ≤ r₂.val := hle
  apply hmv
  simp only [Fin.mk_le_mk]
  split_ifs with h1 h2 h2
  · exact min_le_min le_rfl (Nat.div_le_div_right (Nat.mul_le_mul_right _ hle'))
  · exact min_le_left _ _
  · omega
  · exact le_rfl

private theorem quantiles_zero_le (f : Ω → ℝ) {W : ℕ} (hW : 1 ≤ W) (ω : Ω) :
    quantiles f W 0 ≤ f ω := by
  obtain ⟨hmv, σ, hσ⟩ := sortedValues_spec f
  have h0 : quantiles f W 0 = sortedValues f ⟨0, Fintype.card_pos⟩ := by
    dsimp only [quantiles]
    congr 1; apply Fin.ext; dsimp only
    have hlt : 0 < W := by omega
    simp [hlt]
  rw [h0, ← Equiv.apply_symm_apply σ ω, ← hσ (σ.symm ω)]
  exact hmv (Nat.zero_le _)

private theorem le_quantiles_last (f : Ω → ℝ) (W : ℕ) (ω : Ω) :
    f ω ≤ quantiles f W (Fin.last W) := by
  obtain ⟨hmv, σ, hσ⟩ := sortedValues_spec f
  have hlast : quantiles f W (Fin.last W) =
      sortedValues f ⟨Fintype.card Ω - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
    unfold quantiles; simp
  rw [hlast, ← Equiv.apply_symm_apply σ ω, ← hσ (σ.symm ω)]
  exact hmv (Nat.le_sub_one_of_lt (σ.symm ω).isLt)

private noncomputable def roundUpSet {W : ℕ} (q : Fin (W + 1) → ℝ) (x : ℝ) : Finset (Fin (W + 1)) :=
  open Classical in univ.filter fun r : Fin (W + 1) => x ≤ q r

private noncomputable def roundDownSet {W : ℕ} (q : Fin (W + 1) → ℝ) (x : ℝ) :
    Finset (Fin (W + 1)) :=
  open Classical in univ.filter fun r : Fin (W + 1) => q r ≤ x

private theorem mem_roundUpSet {W : ℕ} {q : Fin (W + 1) → ℝ} {x : ℝ} {r : Fin (W + 1)} :
    r ∈ roundUpSet q x ↔ x ≤ q r := by
  classical simp [roundUpSet]

private theorem mem_roundDownSet {W : ℕ} {q : Fin (W + 1) → ℝ} {x : ℝ} {r : Fin (W + 1)} :
    r ∈ roundDownSet q x ↔ q r ≤ x := by
  classical simp [roundDownSet]

/-- Upper rounding index into `Fin (W + 1)`: smallest `r` with `x ≤ q r`, defaulting to `W`. -/
private noncomputable def roundUpIdx {W : ℕ} (q : Fin (W + 1) → ℝ) (x : ℝ) : Fin (W + 1) :=
  if h : (roundUpSet q x).Nonempty then (roundUpSet q x).min' h else Fin.last W

/-- Lower rounding index into `Fin (W + 1)`: largest `r` with `q r ≤ x`, defaulting to `0`. -/
private noncomputable def roundDownIdx {W : ℕ} (q : Fin (W + 1) → ℝ) (x : ℝ) : Fin (W + 1) :=
  if h : (roundDownSet q x).Nonempty then (roundDownSet q x).max' h else 0

private theorem roundUpIdx_spec {W : ℕ} {q : Fin (W + 1) → ℝ} {x : ℝ}
    (hx : x ≤ q (Fin.last W)) :
    x ≤ q (roundUpIdx q x) ∧ ∀ r : Fin (W + 1), r < roundUpIdx q x → q r < x := by
  have hne : (roundUpSet q x).Nonempty := ⟨Fin.last W, mem_roundUpSet.mpr hx⟩
  have heq : roundUpIdx q x = (roundUpSet q x).min' hne := by
    dsimp only [roundUpIdx]; exact dite_eq_left hne
  rw [heq]
  refine ⟨mem_roundUpSet.mp (min'_mem _ hne), fun r hr => ?_⟩
  by_contra hle
  exact not_le_of_gt hr (min'_le _ r (mem_roundUpSet.mpr (not_lt.mp hle)))

private theorem roundDownIdx_spec {W : ℕ} {q : Fin (W + 1) → ℝ} {x : ℝ}
    (hx : q 0 ≤ x) :
    q (roundDownIdx q x) ≤ x ∧ ∀ r : Fin (W + 1), roundDownIdx q x < r → x < q r := by
  have hne : (roundDownSet q x).Nonempty := ⟨0, mem_roundDownSet.mpr hx⟩
  have heq : roundDownIdx q x = (roundDownSet q x).max' hne := by
    dsimp only [roundDownIdx]; exact dite_eq_left hne
  rw [heq]
  refine ⟨mem_roundDownSet.mp (max'_mem _ hne), fun r hr => ?_⟩
  by_contra hle
  exact not_le_of_gt hr (le_max' _ r (mem_roundDownSet.mpr (not_lt.mp hle)))

omit [Nonempty Ω] in
private theorem card_filter_comp_sortedValues (f : Ω → ℝ) (P : ℝ → Prop) [DecidablePred P] :
    #{ω : Ω | P (f ω)} = #{j : Fin (Fintype.card Ω) | P (sortedValues f j)} := by
  obtain ⟨_, σ, hσ⟩ := sortedValues_spec f
  refine card_bij (fun ω _ => σ.symm ω) (fun ω hω => ?_) (fun _ _ _ _ h => σ.symm.injective h)
    fun j hj => ⟨σ j, ?_, σ.symm_apply_apply j⟩
  · have hω' := (mem_filter.mp hω).2
    have h1 : sortedValues f (σ.symm ω) = f ω := by rw [hσ (σ.symm ω), Equiv.apply_symm_apply]
    exact mem_filter.mpr ⟨mem_univ _, by rwa [h1]⟩
  · have hj' := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _, by rwa [← hσ j]⟩

private theorem div_succ_mul_le {a M W : ℕ} (hW : 1 ≤ W) :
    (a + 1) * M / W ≤ a * M / W + M / W + 1 := by
  rw [add_mul, one_mul]
  have hmod1 : a * M % W < W := Nat.mod_lt _ hW
  have hmod2 : M % W < W := Nat.mod_lt _ hW
  have hdm1 := Nat.div_add_mod (a * M) W
  have hdm2 := Nat.div_add_mod M W
  have hlt : a * M + M < W * ((a * M / W) + (M / W) + 2) := by nlinarith
  have hlt' := Nat.div_lt_of_lt_mul hlt
  omega

private theorem dens_filter_le_inv_of_Ioo (f : Ω → ℝ) {W : ℕ} (hW : 1 ≤ W)
    (P : ℝ → Prop) [DecidablePred P]
    (hIoo : Monotone (sortedValues f) →
        (∀ j : Fin (Fintype.card Ω), ∃ ω : Ω, sortedValues f j = f ω) →
        ∀ j₀ : Fin (Fintype.card Ω), P (sortedValues f j₀) →
        ∃ lo hi : ℕ, hi ≤ Fintype.card Ω ∧ hi ≤ lo + Fintype.card Ω / W + 1 ∧
          ∀ j : Fin (Fintype.card Ω), P (sortedValues f j) → lo < j.val ∧ j.val < hi) :
    (dens (univ.filter fun ω : Ω => P (f ω)) : ℝ) ≤ 1 / (W : ℝ) := by
  let M := Fintype.card Ω
  obtain ⟨hmv, σ, hσ⟩ := sortedValues_spec f
  have hM : 0 < M := Fintype.card_pos
  have hWpos : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hcard_le : #{j : Fin M | P (sortedValues f j)} ≤ M / W := by
    by_cases hemp : ({j : Fin M | P (sortedValues f j)} : Finset (Fin M)) = ∅
    · rw [hemp, card_empty]; exact Nat.zero_le _
    · obtain ⟨j₀, hj₀⟩ := ne_empty_iff_nonempty.mp hemp
      obtain ⟨lo, hi, hhi_le, hcomb, hbound⟩ :=
        hIoo hmv (fun j => ⟨σ j, hσ j⟩) j₀ (mem_filter.mp hj₀).2
      have hsub : ({j : Fin M | P (sortedValues f j)} : Finset (Fin M)) ⊆
          (Finset.Ioo lo hi).attach.image fun k =>
            ⟨k.val, lt_of_lt_of_le (Finset.mem_Ioo.mp k.property).2 hhi_le⟩ := by
        intro j hj
        obtain ⟨hgt, hlt⟩ := hbound j (mem_filter.mp hj).2
        exact mem_image.mpr ⟨⟨j.val, Finset.mem_Ioo.mpr ⟨hgt, hlt⟩⟩, mem_attach _ _, Fin.ext rfl⟩
      calc #{j : Fin M | P (sortedValues f j)}
          ≤ #((Finset.Ioo lo hi).attach.image fun k =>
              (⟨k.val, lt_of_lt_of_le (Finset.mem_Ioo.mp k.property).2 hhi_le⟩ : Fin M)) :=
            card_le_card hsub
        _ ≤ #(Finset.Ioo lo hi).attach := card_image_le
        _ = hi - lo - 1 := by rw [card_attach, Nat.card_Ioo]
        _ ≤ M / W := Nat.sub_le_iff_le_add.mpr (Nat.sub_le_iff_le_add.mpr (by
            rw [add_comm (M / W + 1) lo, ← add_assoc]; exact hcomb))
  rw [nnratCast_dens, card_filter_comp_sortedValues f P,
    div_le_div_iff₀ (Nat.cast_pos.mpr hM) hWpos, one_mul]
  have h1 : (#{j : Fin M | P (sortedValues f j)} : ℝ) * W ≤ ((M / W : ℕ) : ℝ) * W :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hWpos.le
  exact h1.trans (by exact_mod_cast Nat.div_mul_le_self M W)

private theorem roundUpIdx_dens_gap_le (f : Ω → ℝ) {W : ℕ} (hW : 1 ≤ W) (u : ℝ) :
    (dens {ω : Ω | f ω ≤ u ∧ u < quantiles f W (roundUpIdx (quantiles f W) (f ω))} : ℝ) ≤
      1 / (W : ℝ) := by
  let M := Fintype.card Ω
  have hM : 0 < M := Fintype.card_pos
  refine dens_filter_le_inv_of_Ioo f hW
    (fun y => y ≤ u ∧ u < quantiles f W (roundUpIdx (quantiles f W) y))
    fun hmv hmem j₀ ⟨hju₀, huj₀⟩ => ?_
  set r₀ := roundUpIdx (quantiles f W) (sortedValues f j₀)
  have hr₀_isLt : r₀.val < W + 1 := r₀.isLt
  have hr₀_spec := roundUpIdx_spec (show sortedValues f j₀ ≤ quantiles f W (Fin.last W) by
    obtain ⟨ω, hω⟩ := hmem j₀; rw [hω]; exact le_quantiles_last f W ω)
  have hr₀_pos : 0 < r₀.val := by
    by_contra hz
    have hr0 : r₀ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    obtain ⟨ω, hω⟩ := hmem j₀
    have hq0 := quantiles_zero_le f hW ω
    rw [← hω] at hq0; rw [hr0] at huj₀; linarith
  have hu_gt : quantiles f W ⟨r₀.val - 1, by omega⟩ < u :=
    (hr₀_spec.2 ⟨r₀.val - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))).trans_le hju₀
  let lo := (r₀.val - 1) * M / W
  let hi := if r₀.val < W then min (M - 1) (r₀.val * M / W) else M - 1
  refine ⟨lo, hi, by dsimp only [hi]; split_ifs <;> omega, ?_, fun j ⟨hju, huj⟩ => ?_⟩
  · have hhi_le : hi ≤ r₀.val * M / W := by
      dsimp only [hi]
      split_ifs with hltW
      · exact min_le_right _ _
      · have hrW : r₀.val = W := by omega
        rw [hrW, Nat.mul_div_cancel_left _ hW]; omega
    have hr_eq : r₀.val = (r₀.val - 1) + 1 := (Nat.sub_add_cancel hr₀_pos).symm
    have hstep := div_succ_mul_le (a := r₀.val - 1) (M := M) hW
    rw [← hr_eq] at hstep
    exact hhi_le.trans hstep
  · have hr_spec := roundUpIdx_spec (show sortedValues f j ≤ quantiles f W (Fin.last W) by
      obtain ⟨ω, hω⟩ := hmem j; rw [hω]; exact le_quantiles_last f W ω)
    have hr_eq : roundUpIdx (quantiles f W) (sortedValues f j) = r₀ := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt; have := hr_spec.2 r₀ hgt; linarith
      · by_contra hlt; push Not at hlt
        have hlt' : (roundUpIdx (quantiles f W) (sortedValues f j)).val < r₀.val := hlt
        have := quantiles_mono f W (show roundUpIdx (quantiles f W) (sortedValues f j) ≤
          ⟨r₀.val - 1, by omega⟩ from Fin.le_def.mpr (by dsimp only; omega))
        linarith
    rw [hr_eq] at huj hr_spec
    constructor
    · by_contra hle; push Not at hle
      have hlo_lt : lo < M :=
        Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (by omega : r₀.val - 1 < W) hM)
      have hq_lo : quantiles f W ⟨r₀.val - 1, by omega⟩ = sortedValues f ⟨lo, hlo_lt⟩ := by
        dsimp only [quantiles]; congr 1; apply Fin.ext; dsimp only
        rw [ite_eq_left (by omega : r₀.val - 1 < W)]
        exact min_eq_right (Nat.le_sub_one_of_lt hlo_lt)
      have hle_v := hmv (show j ≤ ⟨lo, hlo_lt⟩ from Fin.le_def.mpr (by dsimp only; omega))
      have hprev_j := hr_spec.2 ⟨r₀.val - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
      linarith
    · by_contra hge; push Not at hge
      have hhi_lt : hi < M := by dsimp only [hi]; split_ifs <;> omega
      have hq_hi : quantiles f W r₀ = sortedValues f ⟨hi, hhi_lt⟩ := rfl
      have hge_v := hmv (show ⟨hi, hhi_lt⟩ ≤ j from Fin.le_def.mpr (by dsimp only; omega))
      linarith

private theorem roundDownIdx_dens_gap_le (f : Ω → ℝ) {W : ℕ} (hW : 1 ≤ W) (u : ℝ) :
    (dens {ω : Ω | quantiles f W (roundDownIdx (quantiles f W) (f ω)) ≤ u ∧ u < f ω} : ℝ) ≤
      1 / (W : ℝ) := by
  let M := Fintype.card Ω
  have hM : 0 < M := Fintype.card_pos
  refine dens_filter_le_inv_of_Ioo f hW
    (fun y => quantiles f W (roundDownIdx (quantiles f W) y) ≤ u ∧ u < y)
    fun hmv hmem j₀ ⟨hqu₀, huj₀⟩ => ?_
  set r₀ := roundDownIdx (quantiles f W) (sortedValues f j₀)
  have hr₀_isLt : r₀.val < W + 1 := r₀.isLt
  have hr₀_spec := roundDownIdx_spec (show quantiles f W 0 ≤ sortedValues f j₀ by
    obtain ⟨ω, hω⟩ := hmem j₀; rw [hω]; exact quantiles_zero_le f hW ω)
  have hr₀_lt : r₀.val < W := by
    by_contra hge
    have hrW : r₀ = Fin.last W := Fin.ext (by simp only [Fin.val_last]; omega)
    obtain ⟨ω, hω⟩ := hmem j₀
    have hqW := le_quantiles_last f W ω
    rw [← hω] at hqW; rw [hrW] at hqu₀; linarith
  have hnext_gt : sortedValues f j₀ < quantiles f W ⟨r₀.val + 1, by omega⟩ :=
    hr₀_spec.2 ⟨r₀.val + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
  let lo := min (M - 1) (r₀.val * M / W)
  let hi := if r₀.val + 1 < W then min (M - 1) ((r₀.val + 1) * M / W) else M - 1
  refine ⟨lo, hi, by dsimp only [hi]; split_ifs <;> omega, ?_, fun j ⟨hqu, huj⟩ => ?_⟩
  · have hlo_eq : lo = r₀.val * M / W :=
      min_eq_right (Nat.le_sub_one_of_lt
        (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hr₀_lt hM)))
    have hhi_le : hi ≤ (r₀.val + 1) * M / W := by
      dsimp only [hi]
      split_ifs with hltW
      · exact min_le_right _ _
      · have hrW : r₀.val + 1 = W := by omega
        rw [hrW, Nat.mul_div_cancel_left _ hW]; omega
    rw [hlo_eq]
    exact hhi_le.trans (div_succ_mul_le hW)
  · have hr_spec := roundDownIdx_spec (show quantiles f W 0 ≤ sortedValues f j by
      obtain ⟨ω, hω⟩ := hmem j; rw [hω]; exact quantiles_zero_le f hW ω)
    have hr_eq : roundDownIdx (quantiles f W) (sortedValues f j) = r₀ := by
      apply le_antisymm
      · by_contra hgt; push Not at hgt
        have hgt' : r₀.val < (roundDownIdx (quantiles f W) (sortedValues f j)).val := hgt
        have := quantiles_mono f W (show ⟨r₀.val + 1, by omega⟩ ≤
          roundDownIdx (quantiles f W) (sortedValues f j) from
            Fin.le_def.mpr (by dsimp only; omega))
        linarith
      · by_contra hlt; push Not at hlt; have := hr_spec.2 r₀ hlt; linarith
    rw [hr_eq] at hqu hr_spec
    constructor
    · by_contra hle; push Not at hle
      have hlo_lt : lo < M := by dsimp only [lo]; omega
      have hq_lo : quantiles f W r₀ = sortedValues f ⟨lo, hlo_lt⟩ := by
        dsimp only [quantiles]; congr 1; apply Fin.ext; dsimp only [lo]; rw [ite_eq_left hr₀_lt]
      have hle_v := hmv (show j ≤ ⟨lo, hlo_lt⟩ from Fin.le_def.mpr (by dsimp only; omega))
      linarith
    · by_contra hge; push Not at hge
      have hhi_lt : hi < M := by dsimp only [hi]; split_ifs <;> omega
      have hq_hi : quantiles f W ⟨r₀.val + 1, by omega⟩ = sortedValues f ⟨hi, hhi_lt⟩ := rfl
      have hge_v := hmv (show ⟨hi, hhi_lt⟩ ≤ j from Fin.le_def.mpr (by dsimp only; omega))
      have hnext_j := hr_spec.2 ⟨r₀.val + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
      linarith

section InductiveLayers

variable {X : Type*} [Fintype X] [Nonempty X] {L : ℕ}

/-- Inductive quantile table `(q_0, …, q_L)` and rounding states for `B : Fin L → X → ℝ`
parametrized by a rounding map `round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1)`: at layer `k`, `q_k`
holds the `W + 1` quantiles of `q_{k - 1}(s_{k - 1}(x_{< k - 1})) + B (k - 1) (x_{k - 1})`. -/
private noncomputable def quantTable (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) :
    (k : ℕ) → k ≤ L → (Fin (W + 1) → ℝ) × ((Fin k → X) → Fin (W + 1))
  | 0, _ => (fun _ => 0, fun _ => 0)
  | k + 1, hk =>
    let prev := quantTable W round B k (Nat.le_of_succ_le hk)
    let preSum : (Fin (k + 1) → X) → ℝ := fun x =>
      prev.fst (prev.snd (Fin.init x)) + B ⟨k, hk⟩ (x (Fin.last k))
    let q := quantiles preSum W
    (q, fun x => round q (preSum x))

/-- Width-`(W + 1)` read-once branching program driven by `quantTable W round B`. -/
private noncomputable def sumROBP (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) (θ : ℝ) : ReadOnceProgram L (Fin (W + 1)) X where
  start := 0
  step i s a :=
    let qPrev := (quantTable W round B i.val i.isLt.le).fst
    let qNext := (quantTable W round B (i.val + 1) i.isLt).fst
    round qNext (qPrev s + B i a)
  accept s := decide ((quantTable W round B L le_rfl).fst s ≤ θ)

/-- Upper-rounding width-`(W + 1)` read-once branching program sandwiching `∑ i, B i (x i) ≤ θ`
from below (`upperSumROBP.eval x = true → ∑ i, B i (x i) ≤ θ`). -/
noncomputable def upperSumROBP (B : Fin L → X → ℝ) (θ : ℝ) (W : ℕ) :
    ReadOnceProgram L (Fin (W + 1)) X :=
  sumROBP W roundUpIdx B θ

/-- Lower-rounding width-`(W + 1)` read-once branching program sandwiching `∑ i, B i (x i) ≤ θ`
from above (`∑ i, B i (x i) ≤ θ → lowerSumROBP.eval x = true`). -/
noncomputable def lowerSumROBP (B : Fin L → X → ℝ) (θ : ℝ) (W : ℕ) :
    ReadOnceProgram L (Fin (W + 1)) X :=
  sumROBP W roundDownIdx B θ

private theorem sumROBP_foldl_eq (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) (θ : ℝ) (x : Fin L → X) :
    ∀ (k : ℕ) (hk : k ≤ L),
      Fin.foldl k
        (fun s (i : Fin k) => (sumROBP W round B θ).step (i.castLE hk) s (x (i.castLE hk)))
        (sumROBP W round B θ).start =
      (quantTable W round B k hk).snd (fun j : Fin k => x (j.castLE hk))
  | 0, _ => rfl
  | k + 1, hk => by
    rw [Fin.foldl_succ_last]
    have hprev := sumROBP_foldl_eq W round B θ x k (Nat.le_of_succ_le hk)
    have hcast : (fun s (i : Fin k) =>
        (sumROBP W round B θ).step (i.castSucc.castLE hk) s (x (i.castSucc.castLE hk))) =
      fun s (i : Fin k) =>
        (sumROBP W round B θ).step (i.castLE (Nat.le_of_succ_le hk)) s
          (x (i.castLE (Nat.le_of_succ_le hk))) := rfl
    rw [hcast, hprev]
    rfl

private theorem quantTable_rel_sum (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) (R : ℝ → ℝ → Prop)
    (h0 : R 0 0) (hadd : ∀ a b c, R a b → R (a + c) (b + c))
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hstep : ∀ {k : ℕ} (g : (Fin (k + 1) → X) → ℝ) (x : Fin (k + 1) → X),
      R (g x) (quantiles g W (round (quantiles g W) (g x)))) :
    ∀ (k : ℕ) (hk : k ≤ L) (x : Fin k → X),
      R (∑ i : Fin k, B (i.castLE hk) (x i))
        ((quantTable W round B k hk).fst ((quantTable W round B k hk).snd x))
  | 0, _, _ => by simpa only [Finset.univ_eq_empty, Finset.sum_empty, quantTable] using h0
  | k + 1, hk, x => by
    rw [Fin.sum_univ_castSucc]
    have hih := quantTable_rel_sum W round B R h0 hadd htrans hstep k
      (Nat.le_of_succ_le hk) (Fin.init x)
    let prev := quantTable W round B k (Nat.le_of_succ_le hk)
    let preSum : (Fin (k + 1) → X) → ℝ := fun y =>
      prev.fst (prev.snd (Fin.init y)) + B ⟨k, hk⟩ (y (Fin.last k))
    exact htrans _ (preSum x) _ (hadd _ _ _ hih) (hstep preSum x)

/-- Pointwise lower sandwich: whenever `upperSumROBP` accepts `x`, `∑ i, B i (x i) ≤ θ`. -/
theorem sum_le_of_upperSumROBP_eval (B : Fin L → X → ℝ) (θ : ℝ) (W : ℕ) (x : Fin L → X)
    (h : (upperSumROBP B θ W).eval x = true) :
    ∑ i : Fin L, B i (x i) ≤ θ := by
  have hfold := sumROBP_foldl_eq W roundUpIdx B θ x L le_rfl
  unfold upperSumROBP ReadOnceProgram.eval ReadOnceProgram.finalState at h
  have hfs : Fin.foldl L (fun s i => (sumROBP W roundUpIdx B θ).step i s (x i))
      (sumROBP W roundUpIdx B θ).start = (quantTable W roundUpIdx B L le_rfl).snd x := by
    simpa only [Fin.castLE_rfl, id_eq] using hfold
  rw [hfs] at h
  have hle : (quantTable W roundUpIdx B L le_rfl).fst
      ((quantTable W roundUpIdx B L le_rfl).snd x) ≤ θ := of_decide_eq_true h
  have hsum := quantTable_rel_sum W roundUpIdx B (· ≤ ·) le_rfl
    (fun _ _ _ hab => add_le_add hab le_rfl) (fun _ _ _ => le_trans)
    (fun g y => (roundUpIdx_spec (le_quantiles_last g W y)).1) L le_rfl x
  simpa only [Fin.castLE_rfl, id_eq] using hsum.trans hle

/-- Pointwise upper sandwich: whenever `∑ i, B i (x i) ≤ θ`, `lowerSumROBP` accepts `x`. -/
theorem lowerSumROBP_eval_of_sum_le (B : Fin L → X → ℝ) (θ : ℝ) {W : ℕ} (hW : 1 ≤ W)
    (x : Fin L → X) (h : ∑ i : Fin L, B i (x i) ≤ θ) :
    (lowerSumROBP B θ W).eval x = true := by
  have hfold := sumROBP_foldl_eq W roundDownIdx B θ x L le_rfl
  unfold lowerSumROBP ReadOnceProgram.eval ReadOnceProgram.finalState
  have hfs : Fin.foldl L (fun s i => (sumROBP W roundDownIdx B θ).step i s (x i))
      (sumROBP W roundDownIdx B θ).start = (quantTable W roundDownIdx B L le_rfl).snd x := by
    simpa only [Fin.castLE_rfl, id_eq] using hfold
  rw [hfs]
  have hsum : (quantTable W roundDownIdx B L le_rfl).fst
      ((quantTable W roundDownIdx B L le_rfl).snd x) ≤ ∑ i : Fin L, B i (x i) := by
    simpa only [Fin.castLE_rfl, id_eq] using
      quantTable_rel_sum W roundDownIdx B (fun a b => b ≤ a) le_rfl
        (fun _ _ _ hab => add_le_add hab le_rfl) (fun _ _ _ h1 h2 => le_trans h2 h1)
        (fun g y => (roundDownIdx_spec (quantiles_zero_le g hW y)).1) L le_rfl x
  exact decide_eq_true (hsum.trans h)

/-- Direct prefix/suffix splitting equivalence for `Fin L → X` at cut `m ≤ L`. -/
@[expose] def splitPrefixEquiv {m : ℕ} (hm : m ≤ L) :
    (Fin L → X) ≃ (Fin m → X) × (Fin (L - m) → X) where
  toFun x := (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩,
    fun j => x ⟨m + j.val, by have := j.isLt; omega⟩)
  invFun p i :=
    if hi : i.val < m then p.fst ⟨i.val, hi⟩ else p.snd ⟨i.val - m, by have := i.isLt; omega⟩
  left_inv x := funext fun i => by
    have := i.isLt
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
  right_inv p := Prod.ext
    (funext fun i => by simp only [i.isLt, ↓reduceDIte])
    (funext fun j => by
      have := j.isLt
      have hnot : ¬ (m + j.val < m) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left])

omit [Fintype X] [Nonempty X] in
private theorem sum_tail_eq_suffix (B : Fin L → X → ℝ) {k : ℕ} (hk : k < L)
    (p : (Fin (k + 1) → X) × (Fin (L - (k + 1)) → X)) :
    (∑ i : Fin L, if k + 1 ≤ i.val then B i ((splitPrefixEquiv (X := X) hk).symm p i) else 0) =
      ∑ j : Fin (L - (k + 1)), B ⟨k + 1 + j.val, by have := j.isLt; omega⟩ (p.snd j) := by
  rw [← sum_filter]
  refine sum_bij
    (fun i hi => ⟨i.val - (k + 1), by have := i.isLt; have := (mem_filter.mp hi).2; omega⟩)
    (fun _ _ => mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h => Fin.ext (by
      have h1 := (mem_filter.mp hi₁).2; have h2 := (mem_filter.mp hi₂).2
      have hv := congrArg Fin.val h; dsimp only at hv; omega))
    (fun j _ => ⟨⟨k + 1 + j.val, by have := j.isLt; omega⟩,
      mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩,
      Fin.ext (by simp)⟩)
    fun i hi => by
      have := i.isLt
      have hge := (mem_filter.mp hi).2
      have hnot : ¬ i.val < k + 1 := by omega
      dsimp only [splitPrefixEquiv, Equiv.coe_fn_symm_mk]
      rw [dite_eq_right hnot]
      congr 1; exact Fin.ext (by dsimp only; omega)

private noncomputable def quantHybrid (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) (k : ℕ) (hk : k ≤ L) (x : Fin L → X) : ℝ :=
  (quantTable W round B k hk).fst
    ((quantTable W round B k hk).snd (fun j : Fin k => x (j.castLE hk))) +
  ∑ i : Fin L, if k ≤ i.val then B i (x i) else 0

private theorem quantHybrid_split (W : ℕ) (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1))
    (B : Fin L → X → ℝ) {k : ℕ} (hk : k < L)
    (p : (Fin (k + 1) → X) × (Fin (L - (k + 1)) → X)) :
    let e := splitPrefixEquiv (X := X) (L := L) hk
    let preSum : (Fin (k + 1) → X) → ℝ := fun u =>
      (quantTable W round B k hk.le).fst ((quantTable W round B k hk.le).snd (Fin.init u)) +
        B ⟨k, hk⟩ (u (Fin.last k))
    let sufSum : (Fin (L - (k + 1)) → X) → ℝ := fun v =>
      ∑ j : Fin (L - (k + 1)), B ⟨k + 1 + j.val, by have := j.isLt; omega⟩ (v j)
    quantHybrid W round B k hk.le (e.symm p) = preSum p.fst + sufSum p.snd ∧
    quantHybrid W round B (k + 1) hk (e.symm p) =
      quantiles preSum W (round (quantiles preSum W) (preSum p.fst)) + sufSum p.snd := by
  intro e preSum sufSum
  have htail1 :
      (∑ i : Fin L, if k ≤ i.val then B i (e.symm p i) else 0) =
        B ⟨k, hk⟩ (p.fst (Fin.last k)) + sufSum p.snd := by
    have hsplit : (∑ i : Fin L, if k ≤ i.val then B i (e.symm p i) else 0) =
        B ⟨k, hk⟩ (e.symm p ⟨k, hk⟩) +
          ∑ i : Fin L, if k + 1 ≤ i.val then B i (e.symm p i) else 0 := by
      have hite : B ⟨k, hk⟩ (e.symm p ⟨k, hk⟩) =
          ∑ i : Fin L, if i = ⟨k, hk⟩ then B i (e.symm p i) else 0 := by
        simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      rw [hite, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases heq : i = ⟨k, hk⟩
      · subst heq; simp
      · have hne : i.val ≠ k := fun h => heq (Fin.ext h)
        by_cases hge : k ≤ i.val
        · have hge1 : k + 1 ≤ i.val := by omega
          simp [heq, hge, hge1]
        · have hge1 : ¬ k + 1 ≤ i.val := by omega
          simp [heq, hge, hge1]
    rw [hsplit, sum_tail_eq_suffix B hk p]
    congr 1
    dsimp only [e, splitPrefixEquiv, Equiv.coe_fn_symm_mk]
    rw [dite_eq_left (Nat.lt_succ_self k)]; rfl
  have hinit : (fun j : Fin k => e.symm p (j.castLE hk.le)) = Fin.init p.fst := by
    funext j; dsimp only [e, splitPrefixEquiv, Equiv.coe_fn_symm_mk, Fin.init]
    simp only [Fin.val_castLE, Nat.lt_succ_of_lt j.isLt, ↓reduceDIte]; rfl
  have hfull : (fun j : Fin (k + 1) => e.symm p (j.castLE hk)) = p.fst := by
    funext j; dsimp only [e, splitPrefixEquiv, Equiv.coe_fn_symm_mk]
    simp only [Fin.val_castLE, j.isLt, ↓reduceDIte]
  constructor
  · dsimp only [quantHybrid, preSum]; rw [hinit, htail1]; ring
  · dsimp only [quantHybrid]; rw [hfull, sum_tail_eq_suffix B hk p]; rfl

private theorem dens_le_sub_dens_le_of_gap {α : Type*} [Fintype α] (f g : α → ℝ) (θ : ℝ) :
    (dens (univ.filter fun x : α => f x ≤ θ) : ℝ) -
      dens (univ.filter fun x : α => g x ≤ θ) ≤
    dens (univ.filter fun x : α => f x ≤ θ ∧ θ < g x) := by
  simp only [← Fintype.expect_boole, ← expect_sub_distrib]
  refine expect_le_expect fun x _ => ?_
  by_cases h1 : f x ≤ θ <;> by_cases h2 : g x ≤ θ
  · simp only [h1, h2, true_and, sub_self, ↓reduceIte]; split_ifs <;> norm_num
  · have h2' : θ < g x := not_le.mp h2
    simp [h1, h2, h2']
  · simp [h1, h2]
  · simp [h1, h2]

private theorem dens_sumROBP_hybrid_gap_le (W : ℕ)
    (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1)) (B : Fin L → X → ℝ) (θ : ℝ) (s : ℝ)
    (hstep : ∀ (k : ℕ) (hk : k < L),
      s * ((dens (univ.filter fun x : Fin L → X => quantHybrid W round B k hk.le x ≤ θ) : ℝ) -
        dens (univ.filter fun x : Fin L → X => quantHybrid W round B (k + 1) hk x ≤ θ)) ≤
      1 / (W : ℝ)) :
    s * ((dens (univ.filter fun x : Fin L → X => ∑ i, B i (x i) ≤ θ) : ℝ) -
      dens (univ.filter fun x : Fin L → X => (sumROBP W round B θ).eval x = true)) ≤
    (L : ℝ) / (W : ℝ) := by
  have htel : ∀ (k : ℕ) (hk : k ≤ L),
      s * ((dens (univ.filter fun x : Fin L → X => quantHybrid W round B 0 (Nat.zero_le L) x ≤ θ) :
          ℝ) -
        dens (univ.filter fun x : Fin L → X => quantHybrid W round B k hk x ≤ θ)) ≤
      (k : ℝ) / (W : ℝ) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hstep k hk
      have hadd : ((k + 1 : ℕ) : ℝ) / (W : ℝ) = (k : ℝ) / (W : ℝ) + 1 / (W : ℝ) := by
        push_cast; rw [add_div]
      linarith
  have h0 : (univ.filter fun x : Fin L → X => quantHybrid W round B 0 (Nat.zero_le L) x ≤ θ) =
      univ.filter fun x : Fin L → X => ∑ i, B i (x i) ≤ θ := by
    ext x; simp [quantHybrid, quantTable]
  have hL : (univ.filter fun x : Fin L → X => quantHybrid W round B L le_rfl x ≤ θ) =
      univ.filter fun x : Fin L → X => (sumROBP W round B θ).eval x = true := by
    ext x
    have hfold := sumROBP_foldl_eq W round B θ x L le_rfl
    have hfs : (sumROBP W round B θ).finalState x = (quantTable W round B L le_rfl).snd x := by
      unfold ReadOnceProgram.finalState; simpa only [Fin.castLE_rfl, id_eq] using hfold
    have hzero : (∑ i : Fin L, if L ≤ i.val then B i (x i) else 0) = 0 :=
      sum_eq_zero fun i _ => ite_eq_right (not_le.mpr i.isLt)
    simp only [mem_filter, mem_univ, true_and]
    rw [ReadOnceProgram.eval, hfs]
    simp only [quantHybrid, hzero, add_zero, Fin.castLE_rfl, id_eq, sumROBP, decide_eq_true_eq]
  have hfinal := htel L le_rfl
  rwa [h0, hL] at hfinal

private theorem dens_quantHybrid_pair_le (W : ℕ)
    (round : (Fin (W + 1) → ℝ) → ℝ → Fin (W + 1)) (B : Fin L → X → ℝ) (θ : ℝ)
    {k : ℕ} (hk : k < L) (P : ℝ → ℝ → ℝ → Prop) [∀ a b c, Decidable (P a b c)]
    (hshift : ∀ a b c : ℝ, P (a + c) (b + c) θ ↔ P a b (θ - c))
    (hgap : ∀ (preSum : (Fin (k + 1) → X) → ℝ) (u : ℝ),
      (dens (univ.filter fun x : Fin (k + 1) → X =>
        P (preSum x) (quantiles preSum W (round (quantiles preSum W) (preSum x))) u) : ℝ) ≤
      1 / (W : ℝ)) :
    (dens (univ.filter fun x : Fin L → X =>
      P (quantHybrid W round B k hk.le x) (quantHybrid W round B (k + 1) hk x) θ) : ℝ) ≤
    1 / (W : ℝ) := by
  let e := splitPrefixEquiv (X := X) (L := L) hk
  let preSum : (Fin (k + 1) → X) → ℝ := fun u =>
    (quantTable W round B k hk.le).fst ((quantTable W round B k hk.le).snd (Fin.init u)) +
      B ⟨k, hk⟩ (u (Fin.last k))
  let sufSum : (Fin (L - (k + 1)) → X) → ℝ := fun v =>
    ∑ j : Fin (L - (k + 1)), B ⟨k + 1 + j.val, by have := j.isLt; omega⟩ (v j)
  rw [← Fintype.expect_boole,
    ← Fintype.expect_equiv e.symm
      (fun p => if P (quantHybrid W round B k hk.le (e.symm p))
        (quantHybrid W round B (k + 1) hk (e.symm p)) θ then (1 : ℝ) else 0)
      _ (fun _ => rfl),
    Fintype.expect_prod_type, expect_comm]
  refine expect_le univ_nonempty fun v _ => ?_
  have hcongr : (𝔼 u : Fin (k + 1) → X,
      if P (quantHybrid W round B k hk.le (e.symm (u, v)))
        (quantHybrid W round B (k + 1) hk (e.symm (u, v))) θ then (1 : ℝ) else 0) =
    dens (univ.filter fun u : Fin (k + 1) → X =>
      P (preSum u) (quantiles preSum W (round (quantiles preSum W) (preSum u)))
        (θ - sufSum v)) := by
    rw [← Fintype.expect_boole]
    refine expect_congr rfl fun u _ => ?_
    obtain ⟨h1, h2⟩ := quantHybrid_split W round B hk (u, v)
    rw [h1, h2]
    simp only [hshift]
    rfl
  rw [hcongr]
  exact hgap preSum (θ - sufSum v)

/-- Inductive hybrid gap for `upperSumROBP`:
`Pr[∑ B ≤ θ] - Pr[upperSumROBP = true] ≤ L / W`. -/
private theorem dens_sum_le_sub_upperSumROBP_le (B : Fin L → X → ℝ) (θ : ℝ) {W : ℕ} (hW : 1 ≤ W) :
    (dens {x : Fin L → X | ∑ i, B i (x i) ≤ θ} : ℝ) -
      dens {x : Fin L → X | (upperSumROBP B θ W).eval x = true} ≤ (L : ℝ) / (W : ℝ) := by
  have h := dens_sumROBP_hybrid_gap_le W roundUpIdx B θ 1 fun k hk => by
    rw [one_mul]
    refine (dens_le_sub_dens_le_of_gap _ _ θ).trans ?_
    exact dens_quantHybrid_pair_le W roundUpIdx B θ hk
      (fun a b t => a ≤ t ∧ t < b)
      (fun a b c => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩)
      (fun g u => roundUpIdx_dens_gap_le g hW u)
  change _ - (dens {x : Fin L → X | (sumROBP W roundUpIdx B θ).eval x = true} : ℝ) ≤ _
  linarith

/-- Inductive hybrid gap for `lowerSumROBP`:
`Pr[lowerSumROBP = true] - Pr[∑ B ≤ θ] ≤ L / W`. -/
private theorem dens_lowerSumROBP_sub_sum_le_le (B : Fin L → X → ℝ) (θ : ℝ) {W : ℕ} (hW : 1 ≤ W) :
    (dens {x : Fin L → X | (lowerSumROBP B θ W).eval x = true} : ℝ) -
      dens {x : Fin L → X | ∑ i, B i (x i) ≤ θ} ≤ (L : ℝ) / (W : ℝ) := by
  have h := dens_sumROBP_hybrid_gap_le W roundDownIdx B θ (-1) fun k hk => by
    have hneg : (-1 : ℝ) *
        ((dens (univ.filter fun x : Fin L → X =>
            quantHybrid W roundDownIdx B k hk.le x ≤ θ) : ℝ) -
          dens (univ.filter fun x : Fin L → X =>
            quantHybrid W roundDownIdx B (k + 1) hk x ≤ θ)) =
        (dens (univ.filter fun x : Fin L → X =>
            quantHybrid W roundDownIdx B (k + 1) hk x ≤ θ) : ℝ) -
          dens (univ.filter fun x : Fin L → X =>
            quantHybrid W roundDownIdx B k hk.le x ≤ θ) := by ring
    rw [hneg]
    refine (dens_le_sub_dens_le_of_gap _ _ θ).trans ?_
    exact dens_quantHybrid_pair_le W roundDownIdx B θ hk
      (fun a b t => b ≤ t ∧ t < a)
      (fun a b c => ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩)
      (fun g u => roundDownIdx_dens_gap_le g hW u)
  change (dens {x : Fin L → X | (sumROBP W roundDownIdx B θ).eval x = true} : ℝ) - _ ≤ _
  linarith

/-- Total sandwich gap between `lowerSumROBP` and `upperSumROBP` is at most `2 * L / W`. -/
theorem dens_lowerSumROBP_sub_upperSumROBP_le (B : Fin L → X → ℝ) (θ : ℝ) {W : ℕ} (hW : 1 ≤ W) :
    (dens {x : Fin L → X | (lowerSumROBP B θ W).eval x = true} : ℝ) -
      dens {x : Fin L → X | (upperSumROBP B θ W).eval x = true} ≤ 2 * (L : ℝ) / (W : ℝ) := by
  have h1 := dens_sum_le_sub_upperSumROBP_le B θ hW
  have h2 := dens_lowerSumROBP_sub_sum_le_le B θ hW
  linarith [show 2 * (L : ℝ) / (W : ℝ) = (L : ℝ) / (W : ℝ) + (L : ℝ) / (W : ℝ) by ring]

/-- **Sandwiching ROBP transfer for additive real thresholds**: any generator `G` that `η`-fools
width-`(W + 1)` ROBPs of length `L` over `X` fools every threshold test `∑ i, B i (x i) ≤ θ`
(with arbitrary real `B i`) up to error `L / W + η`. -/
theorem abs_dens_sum_le_sub_of_robp_fool {Seed : Type*} [Fintype Seed]
    (G : Seed → Fin L → X) {W : ℕ} (hW : 1 ≤ W) {η : ℝ}
    (hG : ∀ P : ReadOnceProgram L (Fin (W + 1)) X,
      |(dens {s : Seed | P.eval (G s) = true} : ℝ) -
        dens {x : Fin L → X | P.eval x = true}| ≤ η)
    (B : Fin L → X → ℝ) (θ : ℝ) :
    |(dens {s : Seed | ∑ i, B i (G s i) ≤ θ} : ℝ) -
      dens {x : Fin L → X | ∑ i, B i (x i) ≤ θ}| ≤ (L : ℝ) / (W : ℝ) + η := by
  classical
  have hU_sub : (univ.filter fun s : Seed => (upperSumROBP B θ W).eval (G s) = true) ⊆
      univ.filter fun s : Seed => ∑ i, B i (G s i) ≤ θ := fun s hs =>
    mem_filter.mpr ⟨mem_univ _, sum_le_of_upperSumROBP_eval B θ W (G s) (mem_filter.mp hs).2⟩
  have hL_sub : (univ.filter fun s : Seed => ∑ i, B i (G s i) ≤ θ) ⊆
      univ.filter fun s : Seed => (lowerSumROBP B θ W).eval (G s) = true := fun s hs =>
    mem_filter.mpr ⟨mem_univ _, lowerSumROBP_eval_of_sum_le B θ hW (G s) (mem_filter.mp hs).2⟩
  have hdU : (dens (univ.filter fun s : Seed => (upperSumROBP B θ W).eval (G s) = true) : ℝ) ≤
      dens (univ.filter fun s : Seed => ∑ i, B i (G s i) ≤ θ) := by
    exact_mod_cast dens_le_dens hU_sub
  have hdL : (dens (univ.filter fun s : Seed => ∑ i, B i (G s i) ≤ θ) : ℝ) ≤
      dens (univ.filter fun s : Seed => (lowerSumROBP B θ W).eval (G s) = true) := by
    exact_mod_cast dens_le_dens hL_sub
  have hGU := abs_le.mp (hG (upperSumROBP B θ W))
  have hGL := abs_le.mp (hG (lowerSumROBP B θ W))
  have hgapU := dens_sum_le_sub_upperSumROBP_le B θ hW
  have hgapL := dens_lowerSumROBP_sub_sum_le_le B θ hW
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end InductiveLayers

end QuantileROBP

end Cslib.Circuits.Boolean.WeightedThreshold
