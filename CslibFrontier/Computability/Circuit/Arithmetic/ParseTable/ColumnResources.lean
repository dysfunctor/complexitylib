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

/-- The test-box dimension, including the basis index, is as in Section 18.
Its fixed-width representation includes one word for the signed time
coordinate, one for the basis index, and one for every ordinary coordinate. -/
theorem card_testIndices_with_fixed_width {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b H : ℕ) :
    let h := Fintype.card ι
    let w := Nat.clog 2 (max (2 * H + 1) b)
    Nat.card (Index ι (Fin b) H) = (2 * H + 1) * (H + 1) ^ h * b ∧
      Nat.card (Index ι (Fin b) H) ≤ 2 ^ ((h + 2) * w) := by
  intro h w
  have he : Nat.card (Index ι (Fin b) H) = (2 * H + 1) * (H + 1) ^ h * b := by
    rw [Index, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe,
      card_testBox]
  refine ⟨he, ?_⟩
  rw [he, Nat.mul_comm (h + 2), pow_mul, pow_add, pow_two]
  have hw : max (2 * H + 1) b ≤ 2 ^ w := Nat.le_pow_clog Nat.one_lt_two _
  have hH : 2 * H + 1 ≤ 2 ^ w := (le_max_left _ _).trans hw
  have hB : b ≤ 2 ^ w := (le_max_right _ _).trans hw
  have hO : H + 1 ≤ 2 ^ w := by omega
  have hcount := Nat.mul_le_mul (Nat.mul_le_mul hH (Nat.pow_le_pow_left hO h)) hB
  exact hcount.trans_eq (by ring)


open MvPolynomial Turing.MultiTapeTM.Universal.Signed

universe v

variable {A : Type v} {Q β k : Type*} [Fintype A] [Fintype Q] [Field k] [Finite k]
  {p n s h b : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- Replacing each entry witness by an equivalent type preserves the number of column paths. -/
theorem card_guessedColumnChoices_congr_entries
    {M I IBit MBit : Type*} [DecidableEq IBit]
    {valid : M → Prop} (rowCode : I ≃ IBit) (expCode : Subtype valid ≃ MBit)
    (C : I → M → Type*) {E E' : M → I → I → Type*} (e : ∀ m i j, E m i j ≃ E' m i j)
    (H₀ H : I) :
    Nat.card (GuessedColumnChoices valid rowCode expCode C E H₀ H) =
      Nat.card (GuessedColumnChoices valid rowCode expCode C E' H₀ H) := by
  apply Nat.card_congr
  apply Equiv.sumCongr (Equiv.refl _)
  apply Equiv.sigmaCongrRight
  intro row
  apply Equiv.sigmaCongrRight
  intro exp
  exact Equiv.prodCongr (Equiv.refl _) (e _ _ _)

/-- The signed-column discrepancy survives an exact replacement of each entry
by its ordinary-equation evaluator with canonical binary guesses. The
Frobenius encoding and auxiliary basis dimension are bounded by the grid
cardinality and the test-box parameters. -/
theorem exists_binary_local_column_of_grid
    (B : Module.Basis β (ZMod p) k) (eParam : Param (n * 2) s n ≃ Fin h)
    (basisIndex : β ≃ Fin b)
    (g : Param (n * 2) s n → MvPolynomial (Option (Param (n * 2) s n)) k)
    (D d : ℕ) (hgrid : Nat.card k ≤ p * max D 1)
    (hcol : HasSignedBinaryColumn.{_, v} Q B eParam basisIndex g d) :
    let S := ∑ i, (g i).totalDegree
    let L := Fintype.card Q * (2 * n - 1)
    let Hmax := 4 * (L + S + 2)
    let K := Nat.clog 2 p + Nat.clog 2 (max D 1)
    let V := K + (h + 1) * Nat.clog 2 (d + 1) + Nat.clog 2 (max 1 ((h + 2) * Hmax + S))
    let C := K + V + Nat.clog 2 (S + 1)
    let w := Nat.clog 2 (max (2 * Hmax + 1) b)
    let J := Index (Param (n * 2) s n) β Hmax
    ∃ (u b' : ℕ) (B' : Module.Basis (Fin b') (ZMod p) (EvaluationField k p ((p ^ u - 1) * S))),
      p ^ u ≤ 2 ^ V ∧ (encNat (p ^ u)).length ≤ V + 1 ∧ b' ≤ C ∧
      Nat.card J ≤ 2 ^ ((h + 2) * w) ∧
      ∃ (H₀ : J) (hH : 2 * Hmax < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w),
        ∀ word : J → A → Q → Fin n → Bool, ∃ H : J,
          (signedContraction (word H) : ZMod p) ≠
            (Nat.card (BinaryProcessorColumn eParam basisIndex w hH hb hL word
              (fun m => BinaryPolynomialEntryChoices B u S Hmax B' g (ambientExponent m)) H₀ H) :
              ZMod p) := by
  classical
  intro S L Hmax K V C w J
  obtain ⟨u, hu, H₀, hH, hb, hL, hcol⟩ := hcol
  obtain ⟨_, hV, hC, hlength⟩ := column_grid_power_widths D h d Hmax S u hgrid hu
  let F := EvaluationField k p ((p ^ u - 1) * S)
  let : Module.Finite (ZMod p) F := Module.Finite.of_finite
  let b' := Module.finrank (ZMod p) F
  let B' := Module.finBasis (ZMod p) F
  have he : Nat.card F = p ^ b' := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_eq_fintype_card (α := ZMod p), ZMod.card]
  have hb' : b' ≤ C := (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp <|
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le b').trans (he ▸ hC)
  have hJ : Nat.card J ≤ 2 ^ ((h + 2) * w) := by
    have hcard : Fintype.card (Param (n * 2) s n) = h := by
      rw [Fintype.card_congr eParam, Fintype.card_fin]
    change Nat.card (Index (Param (n * 2) s n) β Hmax) ≤ _
    rw [Nat.card_congr (Equiv.prodCongr (Equiv.refl _) basisIndex)]
    have h := (card_testIndices_with_fixed_width (ι := Param (n * 2) s n) b Hmax).2
    rwa [hcard] at h
  refine ⟨u, b', B', hV, hlength, hb', hJ, H₀, hH, hb, hL, fun word => ?_⟩
  obtain ⟨H, hd⟩ := hcol (A := fun _ => A) word
  refine ⟨H, ?_⟩
  let := Classical.decEq {bits : Fin (h + 2) → Cslib.BitString w //
      ValidIndexWords h b Hmax (fun j => (Cslib.BitString.equivFin w (bits j)).val)}
  have e := card_guessedColumnChoices_congr_entries
    (indexBitsEquiv eParam basisIndex w hH hb) (exponentBitsEquiv L w hL)
    (fun i m => ↥(wiringRecords s (word i) (codedExponent m)))
    (fun m i j => binaryPolynomialEntryChoicesEquiv B u S Hmax B' g (ambientExponent m) i j) H₀ H
  exact fun h => hd (h.trans (congrArg (fun c : ℕ => (c : ZMod p)) e.symm))

end Cslib.Circuits.Arithmetic.ParseTable
