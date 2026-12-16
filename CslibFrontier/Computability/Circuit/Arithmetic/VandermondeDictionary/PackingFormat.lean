/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.PackedLabel
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.PackingScales
import CslibFrontier.Tactic.NatLog

/-!
# The common side of the packed binary witness

This file proves the common-side step in the proof of
[OpenAI2026HamiltonianPermanent, Theorem 11.2], not the theorem itself. At width `w`, `m` bits
of dimension and the paper's scales, every packed row label fits into `2^(64w)` coordinates;
`2^(64w)` is this formalization's constant for the paper's bound `log q₀ ≤ Cw` on the side size.
Unused coordinates hold zero, so one Boolean table on rows of that size restricts to every
retained Vandermonde specialization over every infinite field.

## Main results

* `packedVandermonde_le_commonSide`: the retained packed Vandermonde tensor restricts from the
  indexed Boolean table with `2^(64w)` coordinates per row.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Matrix Cslib.PartyTensor RowLetters

/-- The exponent and coefficient ranges of a packed row label fit into `10m` and `20m` bits,
and the `q` slots of `m` bits fit into `2w`. -/
private theorem packing_label_bounds {d w m : ℕ} (hm : 0 < m) (hlog : d ≤ 2 ^ m)
    (hw : 1000 * m ^ 3 ≤ w) (hwd : w ≤ d ^ 2) :
    let q := packingSlots w m
    let D := m ^ 3 * (d * q) ^ 2
    D + 1 ≤ 2 ^ (10 * m) ∧ D ^ 2 + 1 ≤ 2 ^ (20 * m) ∧ m * q ≤ 2 * w ∧ m ≤ w := by
  intro q D
  obtain ⟨_, hhi⟩ := packingSlots_bounds (w := w) hm
  change m ^ 2 * q < w + m ^ 2 at hhi
  have hm2 : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
  have hm3 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm (by decide)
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
  exact ⟨by nat_log, by nat_log, (Nat.mul_le_mul_right q hm2).trans (by omega), hm2.trans hmw⟩

/-- At the paper's scales the retained row alphabet has at most `2^(10w)` letters. -/
private theorem card_retained_packing_le {w m : ℕ} (hm : 0 < m) (hw : 1000 * m ^ 3 ≤ w) :
    (retained (midpointGrid (packingSlots w m) (500 * m : ℕ)) (m ^ 3) (4 * w : ℕ)).card ≤
      2 ^ (10 * w) := by
  have hF := (packing_budget_bounds hm hw).1
  have hl : 1 / 2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hx : ((4 * w : ℕ) : ℝ) + budget (midpointGrid (packingSlots w m) (500 * m : ℕ)) (m ^ 3) 1 ≤
      (10 * w : ℕ) * Real.log 2 := by
    push_cast at hF ⊢
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg w), hF]
  have hh := (card_retained_le _ (m ^ 3) _).trans (Real.exp_le_exp.2 hx)
  rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)] at hh
  exact_mod_cast hh

/-- At the paper's scales one packed row has at most `2^(64w)` labels. -/
private theorem labelCount_packing_le {d w m : ℕ} (hm : 0 < m) (hlog : d ≤ 2 ^ m)
    (hw : 1000 * m ^ 3 ≤ w) (hwd : w ≤ d ^ 2) :
    let q := packingSlots w m
    RowIndex.labelCount q (m ^ 3) (500 * m) (4 * w) (m ^ 3 * (d * q) ^ 2) ≤ 2 ^ (64 * w) := by
  intro q
  obtain ⟨hD, hS, hmq, hmw⟩ := packing_label_bounds hm hlog hw hwd
  change m * q ≤ 2 * w at hmq
  rw [RowIndex.labelCount, RowIndex.count_eq_card_retained]
  calc _ ≤ (2 ^ (10 * w) * ((2 ^ (10 * m)) ^ q * 2 ^ (20 * m))) * (2 * 2 ^ (10 * m)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (card_retained_packing_le hm hw)
              (Nat.mul_le_mul (Nat.pow_le_pow_left hD q) hS)) (Nat.mul_le_mul_left _ hD)
       _ ≤ _ := by
            rw [← pow_mul, ← pow_add, ← pow_add, ← pow_succ', ← pow_add]
            apply Nat.pow_le_pow_right (by decide)
            rw [Nat.mul_assoc]
            omega

/-- The common-side step in the proof of [OpenAI2026HamiltonianPermanent, Theorem 11.2].
At width `w ≤ d²` with `d ≤ 2^m` and `1000m³ ≤ w`, the retained packed Vandermonde tensor
restricts from the indexed Boolean table with `2^(64w)` coordinates per row, for every choice
of nodes over every infinite field. The table depends only on `d`, `w`, `m` and the row
`i₀` that carries the coefficient digits. The side size `2^(64w)` is this formalization's
constant for the paper's `log q₀ ≤ Cw`. -/
theorem packedVandermonde_le_commonSide {K : Type*} [Field K] [Infinite K] {d w m : ℕ}
    (hm : 0 < m) (hlog : d ≤ 2 ^ m) (hw : 1000 * m ^ 3 ≤ w) (hwd : w ≤ d ^ 2)
    (i₀ : Fin d) (ξ : Fin (d * packingSlots w m) → K) :
    let q := packingSlots w m
    let V := fun _ : Fin d => retained (midpointGrid q (500 * m)) (m ^ 3) (4 * w)
    (packedExterior (rectVandermonde ξ 1 (d * q / 2)).transpose (m ^ 3)).restrictIndex V ≤
      ({Index := fun _ => Fin (2 ^ (64 * w)), entry := fun y =>
        if indexedPackedEntry i₀ q (m ^ 3) (500 * m) (4 * w) (fun i => (y i).val) then 1 else 0} :
        PartyTensor K (Fin d)) := by
  intro q V
  apply (packedVandermonde_le_binary i₀ ξ V).trans
  simpa only [Nat.cast_mul, Nat.cast_ofNat, V] using
    packedVandermondeBinary_le_indexed (K := K) i₀ _ _ _ _ (labelCount_packing_le hm hlog hw hwd)

end Cslib.Circuits
