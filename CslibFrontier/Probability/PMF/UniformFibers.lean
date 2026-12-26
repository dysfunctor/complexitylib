/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF

/-!
# Pushforward uniformity for maps with constant-size fibers

A map `g : α → β` from a nonempty finite type `α` whose values all lie in a nonempty finite
set `F : Finset β` and whose fibers over `F` all have the same cardinality pushes
`PMF.uniformOfFintype α` forward to `PMF.uniformOfFinset F hF`
(`Cslib.Probability.PMF.map_uniformOfFintype_eq_uniformOfFinset`).

## Main results

* `Cslib.Probability.PMF.map_uniformOfFintype_eq_uniformOfFinset`: a map with constant-size fibers
  over a nonempty finite image set pushes the uniform distribution on `α` to `PMF.uniformOfFinset`.

## References

Standard pushforward of a finite uniform distribution along a map with constant-size fibers
(complementing the bijection-indexed symmetry version
`Cslib.Probability.PMF.uniformOfFintype_map_eq_uniformOfFinset_of_equiv` in
`CslibFrontier/Probability/PMF/Symmetry.lean`).
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- Pushing `PMF.uniformOfFintype α` forward along a map `g : α → β` whose values all lie in a
nonempty finset `F` and whose fibers over `F` all have the same cardinality yields
`PMF.uniformOfFinset F hF`. -/
theorem map_uniformOfFintype_eq_uniformOfFinset {α β : Type*}
    [Fintype α] [Nonempty α] [DecidableEq β] (g : α → β) (F : Finset β) (hF : F.Nonempty)
    (hmem : ∀ a, g a ∈ F)
    (hcard : ∃ c : ℕ, ∀ b ∈ F, (Finset.univ.filter fun a => g a = b).card = c) :
    (PMF.uniformOfFintype α).map g = PMF.uniformOfFinset F hF := by
  classical
  obtain ⟨c, hc⟩ := hcard
  have htot : Fintype.card α = F.card * c := by
    have h := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ) (t := F)
      fun a _ => hmem a
    rw [Finset.card_univ] at h
    refine h.trans ?_
    rw [Finset.sum_congr rfl fun b hb => by convert hc b hb, Finset.sum_const, smul_eq_mul]
  have hc_ne : (c : ℝ≥0∞) ≠ 0 := fun h0 =>
    Fintype.card_ne_zero (by rw [Nat.cast_eq_zero.mp h0, mul_zero] at htot; exact htot)
  ext b
  rw [PMF.map_apply, PMF.uniformOfFinset_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, eq_comm (a := b)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  by_cases hb : b ∈ F
  · rw [ite_eq_left hb, hc b hb, htot, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hF.card_pos.ne'))
        (Or.inl (ENNReal.natCast_ne_top _)),
      mul_left_comm, ENNReal.mul_inv_cancel hc_ne (ENNReal.natCast_ne_top _), mul_one]
  · rw [ite_eq_right hb, Finset.filter_eq_empty_iff.mpr fun a _ h =>
        hb ((show g a = b from h) ▸ hmem a),
      Finset.card_empty, Nat.cast_zero, zero_mul]

end Cslib.Probability.PMF
