/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.PackedWitness
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.SpectralDiagonal

/-!
# Applying the packing theorem at star sites with spare Hilbert coordinates

The diagonal-rate term follows from the ball bound on the zero-coordinate lift of
the star. The matrix-coordinate hypothesis is the Section 8 exterior estimate
[OpenAI2026HamiltonianPermanent, Theorem 11.2].

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 2.2 and Theorem 11.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Finset Filter Matrix Cslib.PartyTensor RowLetters Cslib.DiagonalRate SpectralSpace

/-- For any sufficiently large even dimension, a unit star in a complete CAT(0) space
with zero spare Hilbert coordinates realizes the explicit packing witness under the
companion diagonal laws and the exterior lower bound. -/
theorem eventually_packed_star_witness (c : ℕ) :
    ∀ᶠ d : ℕ in atTop, Even d → ∀ w : ℕ, d * Nat.clog 2 d ≤ w → w ≤ d ^ 2 →
      let m := Nat.clog 2 d
      let b := m ^ 3
      let q := packingSlots w m
      let M : ℝ := 500 * m
      let θ := midpointGrid q M
      let V := fun _ : Fin d => retained (b := b) θ (4 * w)
      ∀ (K Y : Type) [Field K] [Infinite K] [MetricSpace Y] [CompleteCAT0Space Y]
        [DecidableEq (WithLp 2 (Y × SpareHilbert))]
        (S : SpectralSpace K (WithLp 2 (Y × SpareHilbert))),
        DiagonalRate.Axioms S.delta → ∀ (u : Fin d → Y) (o : Y), (∀ i, dist (u i) o = 1) →
        let z := zeroLift ∘ u
        (Even (d * q) → 100 * Real.log (d * (q : ℝ)) ≤ M → ∃ ξ : Fin (d * q) → K,
          ((∑ l : Fin (d * q), Real.softplus (θ (finProdFinEquiv.symm l).2) -
            c * M * (1 + (d : ℝ) / q) * Real.log (d * (q : ℝ)) : ℝ) : EReal) ≤
              exteriorValue S.toPricedSpace (rectVandermonde ξ 1 (d * q / 2)).transpose
                (z ∘ siteOf) (fun l => θ (finProdFinEquiv.symm l).2)) →
        ∃ ξ : Fin (d * q) → K,
          let U := (packedExterior (rectVandermonde ξ 1 (d * q / 2)).transpose b).restrictIndex V
          U ≤ ({Index := fun _ => Fin (2 ^ (64 * w)), entry := fun v =>
            if commonPackedEntry v then 1 else 0} : PartyTensor K (Fin d)) ∧
            ((d * budget θ b 1 - 3 * d : ℝ) : EReal) ≤
              S.toPricedSpace.weightedPrice z U (fun _ v => weight θ v.val) ∧
            S.toPricedSpace.weightedPrice z U (fun _ v => weight θ v.val) ≤
              ((d * budget θ b 1 : ℝ) : EReal) := by
  filter_upwards [eventually_commonPackedEntry_witness (c + 5), eventually_ge_atTop 3] with d h hd
  intro he w hl hu m b q M θ V K Y _ _ _ _ _ S hδ u o hunit z hstar
  have hr := S.rate_zeroLift_le_of_axioms hδ (by omega) u o (fun i => (hunit i).le)
  apply h he w hl hu K _ S z (zeroLift o) (by simpa [z] using hunit)
  · refine hr.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact_mod_cast (by omega : 5 ≤ c + 5)
  · intro hev hM
    obtain ⟨ξ, hξ⟩ := hstar hev hM
    refine ⟨ξ, le_trans (EReal.coe_le_coe_iff.mpr (sub_le_sub_left ?_ _)) hξ⟩
    change (c : ℝ) * M * (1 + (d : ℝ) / q) * Real.log (d * (q : ℝ)) ≤
      ((c + 5 : ℕ) : ℝ) * M * (1 + (d : ℝ) / q) * Real.log (d * (q : ℝ))
    by_cases hq : q = 0
    · simp [hq]
    · have hlog : 0 ≤ Real.log (d * (q : ℝ)) := Real.log_nonneg (by
        exact_mod_cast (by nlinarith only [hd, Nat.one_le_iff_ne_zero.mpr hq] : 1 ≤ d * q))
      have hM0 : 0 ≤ M := by dsimp [M]; positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right c 5) hM0)
          (by positivity)) hlog

end Cslib.Circuits
