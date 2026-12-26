/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map

/-!
# Statistical closeness under conditioning (`PMF.filter`)

Any distribution `μ : PMF α` is within statistical distance `ε` (`CloseTo`) of its conditioned
distribution `μ.filter s hs` whenever the complement `sᶜ` has probability at most `ε`.

## Main results

* `Cslib.Probability.closeTo_self_filter_of_le`: closeness of `μ` to `μ.filter s hs`.
* `Cslib.Probability.PMF.closeTo_uniformOfFintype_zmod_map_val_le`: viewing a uniform residue in
  `ZMod m` in `ℕ` is within `(M - m) / M` of doing so on `ZMod M` whenever `0 < m ≤ M`.
* `Cslib.Probability.PMF.closeTo_uniformOfFintype_map_of_injective`: pushing
  `PMF.uniformOfFintype α` through an injective map `f : α → β` is within
  `(|β| - |α|) / |β|` of `PMF.uniformOfFintype β`.
-/

public section

open scoped ENNReal

namespace Cslib.Probability

/-- Any distribution `μ` is within statistical distance `ε` (`CloseTo`) of `μ` conditioned on `s`,
whenever `μ.toOuterMeasure sᶜ ≤ ε`. -/
theorem closeTo_self_filter_of_le {α : Type*} (μ : PMF α) (s : Set α)
    (hs : ∃ a ∈ s, a ∈ μ.support) {ε : ℝ≥0∞} (hle : μ.toOuterMeasure sᶜ ≤ ε) :
    CloseTo μ (μ.filter s hs) ε := by
  refine (CloseTo.of_le_off_event sᶜ fun a ha => ?_).mono hle
  rw [PMF.filter_apply, Set.indicator_of_mem (Set.notMem_compl_iff.mp ha),
    ← PMF.toOuterMeasure_apply]
  exact le_mul_of_one_le_right zero_le (ENNReal.one_le_inv.mpr (PMF.toOuterMeasure_le_one μ s))

private theorem uniformOfFintype_zmod_map_val_apply {K : ℕ} [NeZero K] (a : ℕ) :
    ((PMF.uniformOfFintype (ZMod K)).map ZMod.val) a = if a < K then (K : ℝ≥0∞)⁻¹ else 0 := by
  split_ifs with ha
  · have hval : ((a : ZMod K).val) = a := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]
    rw [← hval, PMF.map_apply_of_injective _ (ZMod.val_injective K), PMF.uniformOfFintype_apply,
      ZMod.card]
  · exact (PMF.apply_eq_zero_iff _ _).2 fun h => by
      obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
      exact ha (ZMod.val_lt b)

/-- Viewing a uniform residue in `ZMod m` in `ℕ` via `ZMod.val` is within statistical distance
`(M - m) / M` of doing so on `ZMod M` whenever `0 < m ≤ M`. -/
theorem PMF.closeTo_uniformOfFintype_zmod_map_val_le {m M : ℕ} [NeZero m] [NeZero M]
    (hmM : m ≤ M) :
    CloseTo ((PMF.uniformOfFintype (ZMod m)).map ZMod.val)
      ((PMF.uniformOfFintype (ZMod M)).map ZMod.val) (((M - m : ℕ) : ℝ≥0∞) / M) := by
  refine (CloseTo.of_one_sub_mul_le fun a => ?_).symm
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have h1 : (1 : ℝ≥0∞) - ((M - m : ℕ) : ℝ≥0∞) / M = (m : ℝ≥0∞) / M :=
    ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hM0) <| by
      rw [← ENNReal.add_div, ← Nat.cast_add, Nat.add_sub_of_le hmM,
        ENNReal.div_self hM0 (ENNReal.natCast_ne_top _)]
  rw [h1, uniformOfFintype_zmod_map_val_apply, uniformOfFintype_zmod_map_val_apply]
  by_cases ha : a < m
  · simp only [ha, lt_of_lt_of_le ha hmM, ↓reduceIte]
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top _),
      one_mul]
  · simp only [ha, ↓reduceIte, mul_zero, zero_le]

/-- Pushing `PMF.uniformOfFintype α` through an injective map `f : α → β` between finite nonempty
types is within `(Fintype.card β - Fintype.card α) / Fintype.card β` of `PMF.uniformOfFintype β`.
-/
theorem PMF.closeTo_uniformOfFintype_map_of_injective {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] {f : α → β} (hf : Function.Injective f) :
    CloseTo (PMF.uniformOfFintype β) ((PMF.uniformOfFintype α).map f)
      (((Fintype.card β - Fintype.card α : ℕ) : ℝ≥0∞) / Fintype.card β) := by
  have hle : Fintype.card α ≤ Fintype.card β := Fintype.card_le_of_injective f hf
  have hα0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hβ0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : (1 : ℝ≥0∞) - ((Fintype.card β - Fintype.card α : ℕ) : ℝ≥0∞) / Fintype.card β =
      (Fintype.card α : ℝ≥0∞) / Fintype.card β :=
    ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hβ0) <| by
      rw [← ENNReal.add_div, ← Nat.cast_add, Nat.add_sub_of_le hle,
        ENNReal.div_self hβ0 (ENNReal.natCast_ne_top _)]
  refine CloseTo.of_one_sub_mul_le fun b => ?_
  rw [h1, PMF.uniformOfFintype_apply]
  by_cases hb : ∃ a, f a = b
  · rcases hb with ⟨a, rfl⟩
    rw [PMF.map_apply_of_injective _ hf, PMF.uniformOfFintype_apply, div_eq_mul_inv,
      mul_right_comm, ENNReal.mul_inv_cancel hα0 (ENNReal.natCast_ne_top _), one_mul]
  · rw [(PMF.apply_eq_zero_iff _ _).2 fun h =>
      let ⟨a, _, ha⟩ := (PMF.mem_support_map_iff _ _ _).1 h; hb ⟨a, ha⟩, mul_zero]
    exact zero_le

end Cslib.Probability
