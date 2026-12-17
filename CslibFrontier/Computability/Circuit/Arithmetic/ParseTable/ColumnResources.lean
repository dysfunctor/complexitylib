/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphAdviceResources
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower

/-!
# Numerical widths of the boundary-column queries

The coefficient field comes from a finite grid. The Frobenius power of the
actual column determines both the width needed for its powered product and the
size of its auxiliary torus field. Their binary widths have additive bounds in
the binary width of the grid and the polynomial degree and test-box parameters.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open FiniteField.Laurent

open CartierRow Turing.MultiTapeTM

/-- A grid bounded by `p * max D 1` has a logarithmic-size description. The
same width gives an explicit bound for the Frobenius power and the extension
used for every torus query. The natural powering operands have these widths
even when the defining polynomials have exponentially many coefficients. -/
theorem column_grid_power_widths {E : Type*} [Field E] [Finite E] {p : ℕ}
    [Fact p.Prime] [CharP E p] (D h d H S u : ℕ)
    (hgrid : Nat.card E ≤ p * max D 1)
    (hu : p ^ u ≤ Nat.card E * max 1 ((d + 1) ^ (h + 1) * ((h + 2) * H + S))) :
    let K := Nat.clog 2 p + Nat.clog 2 (max D 1)
    let V := K + (h + 1) * Nat.clog 2 (d + 1) + Nat.clog 2 (max 1 ((h + 2) * H + S))
    let C := K + V + Nat.clog 2 (S + 1)
    Nat.card E ≤ 2 ^ K ∧ p ^ u ≤ 2 ^ V ∧
      Nat.card (EvaluationField E p ((p ^ u - 1) * S)) ≤ 2 ^ C ∧
      (encNat (p ^ u)).length ≤ V + 1 := by
  intro K V C
  let q := p ^ u
  have hq : 1 ≤ q := Nat.pow_pos (Fact.out : p.Prime).pos
  have hK : Nat.card E ≤ 2 ^ K := by
    unfold K
    rw [pow_add]
    exact hgrid.trans (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
      (Nat.le_pow_clog Nat.one_lt_two _))
  have hpow : (d + 1) ^ (h + 1) ≤ 2 ^ ((h + 1) * Nat.clog 2 (d + 1)) := by
    rw [Nat.mul_comm (h + 1), pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
  have hV : q ≤ 2 ^ V := by
    apply hu.trans
    unfold V
    rw [Nat.add_assoc K, pow_add 2 K, pow_add 2 (_ * _)]
    refine Nat.mul_le_mul hK (max_le (Nat.one_le_iff_ne_zero.mpr (by positivity)) ?_)
    exact Nat.mul_le_mul hpow ((le_max_right ..).trans (Nat.le_pow_clog Nat.one_lt_two _))
  have hW : (q - 1) * S + 1 ≤ q * (S + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right S (Nat.sub_le q 1)) hq
  refine ⟨hK, hV, ?_, length_encNat_le_of_le_two_pow hV⟩
  unfold C
  rw [Nat.add_assoc K, pow_add 2 K, pow_add 2 V]
  exact (evaluationField_card_bounds E p _).2.trans <|
    Nat.mul_le_mul hK (hW.trans (Nat.mul_le_mul hV (Nat.le_pow_clog Nat.one_lt_two _)))


open MvPolynomial Turing.MultiTapeTM.Universal.Signed

universe v

variable {A : Type v} {Q β k : Type*} [Fintype A] [Fintype Q] [Field k] [Finite k]
  {p n s h b : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

end Cslib.Circuits.Arithmetic.ParseTable
