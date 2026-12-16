/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.PackedEntry
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.PackingFormat
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Softplus
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.PackedCompression
import CslibFrontier.Foundations.Data.Nat.Asymptotics

/-!
# The packed witness from the Section 8 near-star bound

At the paper's scales the Section 8 star deficit and the diagonal sum-rule charge each
cost at most the dimension, eventually. The resulting tensor on the retained alphabet
has the asserted two-sided price [OpenAI2026HamiltonianPermanent, Theorem 11.2].

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Finset Filter Matrix Cslib.PartyTensor RowLetters

private theorem budget_shift {q b : ℕ} (θ : Fin q → ℝ) :
    b * (∑ j, Real.softplus (θ j) - ∑ j, max (θ j) 0) = budget θ b 1 := by
  rw [← sum_sub_distrib, budget]
  simp only [Real.softplus_transportCost_one]
  congr 1
  apply sum_congr rfl
  intro j _
  rcases le_total 0 (θ j) with hj | hj
  · rw [max_eq_left hj, abs_of_nonneg hj, Real.softplus_eq_add_softplus_neg (θ j)]
    simp [Real.softplus]
  · simp [max_eq_right hj, abs_of_nonpos hj, Real.softplus]

private theorem sum_slot_softplus {d q : ℕ} (θ : Fin q → ℝ) :
    ∑ l : Fin (d * q), Real.softplus (θ (finProdFinEquiv.symm l).2) =
      d * ∑ j, Real.softplus (θ j) := by
  rw [← finProdFinEquiv.sum_comp (fun l => Real.softplus (θ (finProdFinEquiv.symm l).2)),
    Fintype.sum_prod_type]
  simp

private theorem packing_geometric_bounds {d w m : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hlog : d ≤ 2 ^ m) (hw : d * m ≤ w) (hwd : w ≤ d ^ 2) :
    let q := packingSlots w m
    (0 < q) ∧ (d : ℝ) / q ≤ m ∧ Real.log (d * (q : ℝ)) ≤ 4 * m ∧
      Real.sqrt (Real.log d) ≤ m ∧ Real.log (d + 1) ≤ 2 * m := by
  intro q
  obtain ⟨hlo, hhi⟩ := packingSlots_bounds (w := w) hm
  change w ≤ m ^ 2 * q at hlo
  change m ^ 2 * q < w + m ^ 2 at hhi
  have hw0 : 0 < w := lt_of_lt_of_le (Nat.mul_pos hd hm) hw
  have hq : 0 < q := Nat.pos_of_ne_zero (fun h => by simp [h] at hlo; omega)
  have hdq : d ≤ m * q := by
    apply Nat.le_of_mul_le_mul_left _ hm
    simpa [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hw.trans hlo
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hwq : q ≤ d ^ 2 := by
    apply le_trans _ hwd
    by_contra! h
    have hp := Nat.mul_le_mul_left (m ^ 2) (show w + 1 ≤ q from h)
    rw [Nat.mul_add, Nat.mul_one] at hp
    have := Nat.le_mul_of_pos_left w (show 0 < m ^ 2 by positivity)
    omega
  have hdn : (d : ℝ) ≤ 2 ^ m := by exact_mod_cast hlog
  have hld : Real.log d ≤ m := by
    have h := Real.log_le_log (Nat.cast_pos.mpr hd) hdn
    rw [Real.log_pow] at h
    exact h.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]))
  refine ⟨hq, (div_le_iff₀ hq').2 (by exact_mod_cast hdq), ?_, ?_, ?_⟩
  · rw [Real.log_mul (by positivity) (by positivity)]
    have h := Real.log_le_log hq' (show (q : ℝ) ≤ (d : ℝ) ^ 2 by exact_mod_cast hwq)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  · apply Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  · have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    have h := Real.log_le_log (by positivity : 0 < (d : ℝ) + 1)
      (show (d : ℝ) + 1 ≤ 2 * d by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem packing_errors {d w m c : ℕ} (hm : 0 < m) (hd : 0 < d) (hlog : d ≤ 2 ^ m)
    (hw : d * m ≤ w) (hwd : w ≤ d ^ 2)
    (hstar : 4000 * c * m ^ 6 ≤ d) (hrate : 2 * c * m ^ 2 ≤ d) :
    let q := packingSlots w m
    let M : ℝ := 500 * m
    let E := c * M * (1 + (d : ℝ) / q) * Real.log (d * (q : ℝ))
    (0 < q) ∧ 100 * Real.log (d * (q : ℝ)) ≤ M ∧
      (m ^ 3 : ℕ) * E ≤ (d : ℝ) ∧
      c * Real.sqrt (Real.log d) * Real.log (d + 1) ≤ (d : ℝ) := by
  intro q M E
  obtain ⟨hq, hdq, hlogq, hsqr, hsum⟩ := packing_geometric_bounds hm hd hlog hw hwd
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog0 : 0 ≤ Real.log (d * (q : ℝ)) := Real.log_nonneg (by exact_mod_cast Nat.mul_pos hd hq)
  have hsum0 : 0 ≤ Real.log (d + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg d (α := ℝ)])
  refine ⟨hq, by dsimp [M]; linarith, ?_, ?_⟩
  · have hfac : 1 + (d : ℝ) / q ≤ 2 * m := by linarith
    calc (m ^ 3 : ℕ) * E ≤ (m ^ 3 : ℕ) * (c * M * (2 * m) * (4 * m)) := by
            dsimp [E]
            gcongr
         _ = 4000 * (c : ℝ) * m ^ 6 := by dsimp [M]; push_cast; ring
         _ ≤ d := by exact_mod_cast hstar
  · calc _ ≤ (c : ℝ) * m * (2 * m) := by gcongr
         _ = 2 * (c : ℝ) * m ^ 2 := by ring
         _ ≤ d := by exact_mod_cast hrate

private theorem retained_price_of_star {K X : Type} [Field K] [Infinite K] [PseudoMetricSpace X]
    [DecidableEq X] {d q b : ℕ} [NeZero d] [NeZero q] (S : SpectralSpace K X)
    (u : Fin d → X) (o : X) (hu : ∀ i, dist (u i) o = 1) (θ : Fin q → ℝ) (hb : 0 < b)
    (ξ : Fin (d * q) → K) {w : ℕ} (hw : 3 * d ≤ w) (hF : budget θ b 2 ≤ w)
    (E : ℝ) (hE : b * E ≤ d) (hrate : S.toPricedSpace.scale u * Real.log (d + 1) ≤ d)
    (hstar : ((∑ l : Fin (d * q), Real.softplus (θ (finProdFinEquiv.symm l).2) - E : ℝ) : EReal) ≤
      exteriorValue S.toPricedSpace (rectVandermonde ξ 1 (d * q / 2)).transpose
        (u ∘ siteOf) (fun l => θ (finProdFinEquiv.symm l).2)) :
    let V := fun _ : Fin d => retained (b := b) θ (4 * w)
    let U := (packedExterior (rectVandermonde ξ 1 (d * q / 2)).transpose b).restrictIndex V
    ((d * budget θ b 1 - 3 * d : ℝ) : EReal) ≤
        S.toPricedSpace.weightedPrice u U (fun _ v => weight θ v.val) ∧
      S.toPricedSpace.weightedPrice u U (fun _ v => weight θ v.val) ≤
        ((d * budget θ b 1 : ℝ) : EReal) := by
  have hF0 : 0 ≤ budget θ b 1 := by
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun j _ => mul_nonneg zero_le_one
      (Real.log_nonneg (by linarith [Real.exp_pos (-|θ j| / 1)])))
  have hw' : (3 : ℝ) * d ≤ w := by exact_mod_cast hw
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  apply (packedVandermonde_witness_at_scales S.toPricedSpace 0 ξ u o (fun i => (hu i).le) θ hb
    (4 * w)
    (d * budget θ b 1 - 3 * d) (by linarith) ?_).2
  rw [sum_slot_softplus θ] at hstar
  let shift := (d : ℝ) * ∑ j, max (θ j) 0
  have hl : ((d * ∑ j, Real.softplus (θ j) - E - shift : ℝ) : EReal) ≤
      exteriorValue S.toPricedSpace (rectVandermonde ξ 1 (d * q / 2)).transpose
        (u ∘ siteOf) (fun l => θ (finProdFinEquiv.symm l).2) - (shift : EReal) := by
    rw [EReal.coe_sub]
    exact EReal.sub_le_sub hstar le_rfl
  have hpar : d * Real.log 2 ≤ (d : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) (by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hbudget := congrArg ((d : ℝ) * ·) (budget_shift (b := b) θ)
  calc _ ≤ ((b * (d * ∑ j, Real.softplus (θ j) - E - shift) : ℝ) : EReal) := by
            apply EReal.coe_le_coe_iff.2
            dsimp only [shift]
            linarith only [hE, hrate, hpar, hbudget]
       _ ≤ _ := by
            rw [EReal.coe_mul, EReal.coe_natCast]
            exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast Nat.zero_le b)

/-- The field-independent Boolean table required by the packing theorem at one width. -/
@[expose] def IsPackedVandermondeWitness (c d w : ℕ) (T : (Fin d → Fin (2 ^ (64 * w))) → Bool) :
    Prop :=
  let m := Nat.clog 2 d
  let b := m ^ 3
  let q := packingSlots w m
  let M : ℝ := 500 * m
  let θ := midpointGrid q M
  let V := fun _ : Fin d => retained (b := b) θ (4 * w)
  ∀ (K X : Type) [Field K] [Infinite K]
    [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace K X) (u : Fin d → X) (o : X),
    (∀ i, dist (u i) o = 1) → S.toPricedSpace.scale u ≤ c * Real.sqrt (Real.log d) →
    (Even (d * q) → 100 * Real.log (d * (q : ℝ)) ≤ M → ∃ ξ : Fin (d * q) → K,
      ((∑ l : Fin (d * q), Real.softplus (θ (finProdFinEquiv.symm l).2) -
        c * M * (1 + (d : ℝ) / q) * Real.log (d * (q : ℝ)) : ℝ) : EReal) ≤
          exteriorValue S.toPricedSpace (rectVandermonde ξ 1 (d * q / 2)).transpose
            (u ∘ siteOf) (fun l => θ (finProdFinEquiv.symm l).2)) →
    ∃ ξ : Fin (d * q) → K,
      let U := (packedExterior (rectVandermonde ξ 1 (d * q / 2)).transpose b).restrictIndex V
      U ≤ ({Index := fun _ => Fin (2 ^ (64 * w)), entry := fun x => if T x then 1 else 0} :
        PartyTensor K (Fin d)) ∧
      ((d * budget θ b 1 - 3 * d : ℝ) : EReal) ≤
        S.toPricedSpace.weightedPrice u U (fun _ v => weight θ v.val) ∧
      S.toPricedSpace.weightedPrice u U (fun _ v => weight θ v.val) ≤
        ((d * budget θ b 1 : ℝ) : EReal)

/-- **Packed binary witness from the exterior near-star estimate**
[OpenAI2026HamiltonianPermanent, Theorem 11.2].
The inputs are the Section 8 exterior deficit at the unit sites and the diagonal rate in a
unit ball. At all sufficiently large even dimensions the same explicit Boolean array
works for every field and placement, with a restriction of weighted price between `dF(1)-3d` and
`dF(1)`. The row partition and derivative estimates are supplied by
`RowLetters.mul_log_sum_exp_retained_le` and `RowLetters.eventually_packing_budget_bounds`. -/
theorem eventually_commonPackedEntry_witness (c : ℕ) :
    ∀ᶠ d : ℕ in atTop, Even d → ∀ w : ℕ, d * Nat.clog 2 d ≤ w → w ≤ d ^ 2 →
      IsPackedVandermondeWitness c d w commonPackedEntry := by
  filter_upwards [Nat.eventually_mul_pow_clog_le 1000 3 (by decide : 1 < 2),
    Nat.eventually_mul_pow_clog_le (4000 * c) 6 (by decide : 1 < 2),
    Nat.eventually_mul_pow_clog_le (2 * c) 2 (by decide : 1 < 2),
    eventually_ge_atTop 16] with d hbw hstar hrate hd
  intro heven w hwl hwr
  unfold IsPackedVandermondeWitness
  intro m b q M θ V
  have hdpos : 0 < d := by omega
  have : NeZero d := ⟨hdpos.ne'⟩
  have hm3 : 3 ≤ m := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 (by omega : 2 ^ 2 < d)
  have hm : 0 < m := by omega
  have hwidth := hbw.trans ((Nat.le_mul_of_pos_right d hm).trans hwl)
  have hlog := Nat.le_pow_clog (by decide : 1 < 2) d
  obtain ⟨hq, hM, hE, hR⟩ := packing_errors hm hdpos hlog hwl hwr hstar hrate
  have : NeZero q := ⟨hq.ne'⟩
  intro K X _ _ _ _ S u o hu hr hnear
  obtain ⟨ξ, hξ⟩ := hnear (heven.mul_right _) hM
  have hw3 : 3 * d ≤ w := by
    simpa only [Nat.mul_comm 3 d] using (Nat.mul_le_mul_left d hm3).trans hwl
  refine ⟨ξ, ?_, retained_price_of_star S u o hu θ (by dsimp [b]; positivity) ξ
    hw3 (packing_budget_bounds hm hwidth).2.1
    _ hE ?_ hξ⟩
  · simpa only [commonPackedEntry_eq_indexed] using
      packedVandermonde_le_commonSide hm hlog hwidth hwr 0 ξ
  · exact (mul_le_mul_of_nonneg_right hr (Real.log_nonneg (by
      linarith [Nat.cast_nonneg d (α := ℝ)]))).trans hR

/-- Existence form of the explicit common packing witness. -/
theorem eventually_packedVandermonde_witness (c : ℕ) :
    ∀ᶠ d : ℕ in atTop, Even d → ∀ w : ℕ, d * Nat.clog 2 d ≤ w → w ≤ d ^ 2 →
      ∃ T, IsPackedVandermondeWitness c d w T := by
  filter_upwards [eventually_commonPackedEntry_witness c] with d h
  exact fun he w hw hwd => ⟨_, h he w hw hwd⟩

end Cslib.Circuits
