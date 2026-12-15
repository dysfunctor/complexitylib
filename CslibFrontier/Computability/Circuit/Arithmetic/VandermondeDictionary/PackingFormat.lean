/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.PackedCompression
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.PackingScales
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.PackedLabel
import CslibFrontier.Foundations.Data.Nat.Asymptotics

/-!
# The common side of the packed binary witness

At the stated width and dimension the full labels fit into `2^(64w)` coordinates per row.
Unoccupied coordinates can be filled with zero [OpenAI2026HamiltonianPermanent, Theorem 11.2].

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Finset Matrix Cslib.PartyTensor RowLetters

private theorem packing_label_bounds {d w m : ℕ} (hm : 0 < m) (hlog : d ≤ 2 ^ m)
    (hw : 1000 * m ^ 3 ≤ w) (hwd : w ≤ d ^ 2) :
    let q := packingSlots w m
    let D := m ^ 3 * (d * q) ^ 2
    D + 1 ≤ 2 ^ (10 * m) ∧ D ^ 2 + 1 ≤ 2 ^ (20 * m) ∧ m * q ≤ 2 * w ∧ m ≤ w := by
  intro q D
  obtain ⟨_, hhi⟩ := packingSlots_bounds (w := w) hm
  change m ^ 2 * q < w + m ^ 2 at hhi
  have hm2 : m ≤ m ^ 2 := by simpa [pow_two] using Nat.le_mul_of_pos_right m hm
  have hm3 : m ^ 2 ≤ m ^ 3 := by rw [pow_succ m 2]; exact Nat.le_mul_of_pos_right _ hm
  have hmw : m ^ 2 ≤ w := hm3.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 1000)).trans hw)
  have hq : q ≤ w := by
    by_contra! h
    have hp := Nat.mul_le_mul_left (m ^ 2) (show w + 1 ≤ q from h)
    rw [Nat.mul_add, Nat.mul_one] at hp
    have := Nat.le_mul_of_pos_left w (show 0 < m ^ 2 by positivity)
    omega
  have hq2 : q ≤ (2 ^ m) ^ 2 := hq.trans (hwd.trans (Nat.pow_le_pow_left hlog 2))
  have hmexp : m ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
  have hD : D ≤ 2 ^ (9 * m) := by
    calc D ≤ (2 ^ m) ^ 3 * (2 ^ m * (2 ^ m) ^ 2) ^ 2 :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hmexp 3)
                (Nat.pow_le_pow_left (Nat.mul_le_mul hlog hq2) 2)
         _ = 2 ^ (9 * m) := by rw [← pow_succ', ← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  have hplus {a k : ℕ} (h : a ≤ 2 ^ k) : a + 1 ≤ 2 ^ (k + 1) := by
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := k)
    omega
  refine ⟨(hplus hD).trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_,
    (Nat.mul_le_mul_right q hm2).trans (by omega), hm2.trans hmw⟩
  have hsq := Nat.pow_le_pow_left hD 2
  rw [← pow_mul] at hsq
  exact (hplus hsq).trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- The binary tensor on the retained row alphabets fits in `64w` bits per row. -/
theorem card_packedVandermondeBinary_le {K : Type} [Field K] {d w m : ℕ}
    (hm : 0 < m) (hlog : d ≤ 2 ^ m) (hw : 1000 * m ^ 3 ≤ w) (hwd : w ≤ d ^ 2)
    (i₀ i : Fin d) :
    let q := packingSlots w m
    let θ := midpointGrid q (500 * m)
    let V := fun _ : Fin d => retained (b := m ^ 3) θ (4 * w)
    Fintype.card ((packedVandermondeBinary (K := K) i₀ V).Index i) ≤ 2 ^ (64 * w) := by
  intro q θ V
  let D := m ^ 3 * (d * q) ^ 2
  obtain ⟨hD, hS, hmq, hmw⟩ := packing_label_bounds hm hlog hw hwd
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hF := (packing_budget_bounds hm hw).1
  have hcard := card_retained_le (b := m ^ 3) θ (4 * w)
  have hV : (V i).card ≤ 2 ^ (10 * w) := by
    have hl : 1 / 2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hx : 4 * (w : ℝ) + budget θ (m ^ 3) 1 ≤ (10 * w : ℕ) * Real.log 2 := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg w), hF]
    have hh := hcard.trans (Real.exp_le_exp.2 hx)
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)] at hh
    change (((V i).card : ℝ) ≤ (2 : ℝ) ^ (10 * w)) at hh
    exact_mod_cast hh
  change m * q ≤ 2 * w at hmq
  rw [card_packedVandermondeBinary]
  calc _ ≤ (2 ^ (10 * w) * ((2 ^ (10 * m)) ^ q * 2 ^ (20 * m))) * (2 * 2 ^ (10 * m)) :=
            Nat.mul_le_mul (Nat.mul_le_mul hV (Nat.mul_le_mul (Nat.pow_le_pow_left hD q) hS))
              (Nat.mul_le_mul_left _ hD)
       _ ≤ _ := by
            rw [← pow_mul, ← pow_add, ← pow_add, ← pow_succ', ← pow_add]
            apply Nat.pow_le_pow_right (by decide)
            rw [Nat.mul_assoc]
            omega

/-- The binary table on the common side, indexed by ranks and positional digits. -/
theorem packedVandermonde_le_commonSide {K : Type} [Field K] [Infinite K] {d w m : ℕ} [NeZero d]
    (hm : 0 < m) (hlog : d ≤ 2 ^ m) (hw : 1000 * m ^ 3 ≤ w) (hwd : w ≤ d ^ 2)
    (ξ : Fin (d * packingSlots w m) → K) :
    let q := packingSlots w m
    let V := fun _ : Fin d => retained (midpointGrid q (500 * m)) (m ^ 3) (4 * w)
    (packedExterior (rectVandermonde ξ 1 (d * q / 2)).transpose (m ^ 3)).restrictIndex V ≤
      ({Index := fun _ => Fin (2 ^ (64 * w)), entry := fun y =>
        if indexedPackedEntry 0 q (m ^ 3) (500 * m) (4 * w) (fun i => (y i).val) then 1 else 0} :
        PartyTensor K (Fin d)) := by
  intro q V
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by
    have hlo := (packingSlots_bounds (w := w) hm).1
    change w ≤ m ^ 2 * q at hlo
    simp [h] at hlo
    omega
  apply (packedVandermonde_le_binary 0 ξ V).trans
  have hs : RowIndex.labelCount q (m ^ 3) (500 * m) (4 * w) (m ^ 3 * (d * q) ^ 2) ≤
      2 ^ (64 * w) := by
    rw [RowIndex.labelCount, RowIndex.count_eq_card_retained]
    have hh := card_packedVandermondeBinary_le (K := K) hm hlog hw hwd (0 : Fin d) 0
    dsimp only at hh
    rw [card_packedVandermondeBinary] at hh
    push_cast
    exact hh
  simpa only [Nat.cast_mul, Nat.cast_ofNat, V] using
    packedVandermondeBinary_le_indexed (K := K) (0 : Fin d) _ _ _ _ hs

/-- One Boolean table on the common side, with restrictions realizing every retained
Vandermonde specialization over every infinite field. The table precedes the field and
the specialization in the quantifiers. -/
theorem exists_padded_packedVandermonde {d w m : ℕ} [NeZero d] (hm : 0 < m) (hlog : d ≤ 2 ^ m)
    (hw : 1000 * m ^ 3 ≤ w) (hwd : w ≤ d ^ 2) :
    let q := packingSlots w m
    let θ := midpointGrid q (500 * m)
    let V := fun _ : Fin d => retained (b := m ^ 3) θ (4 * w)
    ∃ T : (Fin d → Fin (2 ^ (64 * w))) → Bool, ∀ (K : Type) [Field K] [Infinite K]
      (ξ : Fin (d * q) → K),
      (packedExterior (rectVandermonde ξ 1 (d * q / 2)).transpose (m ^ 3)).restrictIndex V ≤
        ({Index := fun _ => Fin (2 ^ (64 * w)), entry := fun x => if T x then 1 else 0} :
          PartyTensor K (Fin d)) := by
  intro q θ V
  exact ⟨fun y => indexedPackedEntry 0 q (m ^ 3) (500 * m) (4 * w) (fun i => (y i).val),
    fun _ _ _ ξ => packedVandermonde_le_commonSide hm hlog hw hwd ξ⟩

/-- The natural logarithm of the common side lies between `w` and `64w`. -/
theorem packing_commonSide_bounds (w : ℕ) :
    (w : ℝ) ≤ Real.log (2 ^ (64 * w) : ℕ) ∧ Real.log (2 ^ (64 * w) : ℕ) ≤ 64 * w := by
  push_cast
  rw [Real.log_pow]
  push_cast
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have hu := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg w),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg w)]

/-- For all sufficiently large dimensions and all widths in the paper's range, the
same Boolean tensor supplies the retained family on a common side of logarithmic size
between `w` and `64w`. -/
theorem eventually_padded_packedVandermonde :
    ∀ᶠ d : ℕ in Filter.atTop, ∀ w : ℕ, d * Nat.clog 2 d ≤ w → w ≤ d ^ 2 →
      let m := Nat.clog 2 d
      let q := packingSlots w m
      let V := fun _ : Fin d => retained (midpointGrid q (500 * m)) (m ^ 3) (4 * w)
      ∃ T : (Fin d → Fin (2 ^ (64 * w))) → Bool, ∀ (K : Type) [Field K] [Infinite K]
        (ξ : Fin (d * q) → K),
        (packedExterior (rectVandermonde ξ 1 (d * q / 2)).transpose (m ^ 3)).restrictIndex V ≤
          ({Index := fun _ => Fin (2 ^ (64 * w)), entry := fun x => if T x then 1 else 0} :
            PartyTensor K (Fin d)) := by
  filter_upwards [Nat.eventually_mul_pow_clog_le 1000 3 (by decide : 1 < 2),
    Filter.eventually_ge_atTop 2] with d hd hd2
  intro w hw hwd
  have : NeZero d := ⟨by omega⟩
  have hm : 0 < Nat.clog 2 d := Nat.clog_pos (by decide) hd2
  exact exists_padded_packedVandermonde hm (Nat.le_pow_clog (by decide) d)
    (hd.trans ((Nat.le_mul_of_pos_right d hm).trans hw)) hwd

end Cslib.Circuits
