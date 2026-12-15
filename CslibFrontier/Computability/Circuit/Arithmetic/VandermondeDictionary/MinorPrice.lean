/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.CenteredPacking
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Vandermonde minor-table price at a centered star

The matrix exterior estimate [OpenAI2026HamiltonianPermanent, Theorem 8.1] supplies the lower
price of a minor table in the no-ports dictionary bound. The positive-scale realization transfers
the parity correction [Anonymous, Lemma 15][Anonymous2026MonotoneCNF] to a spectral space,
including its zero-rate placements. Transport of the binary alphabet from the tip gives the upper
price.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 9][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Sections 8 and 11
  ][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Finset Matrix Cslib.PartyTensor

variable {K X : Type} [Field K] [PseudoMetricSpace X] [DecidableEq X] {k n d q : ℕ}

omit [DecidableEq X] in
private theorem price_const_le (P : PricedSpace K X) (o : X) {I : Type} [Fintype I]
    [DecidableEq I] (t : PartyTensor K I) : P.price (fun _ => o) t ≤ 0 := by
  by_cases h : ∃ y, t.entry y ≠ 0
  · obtain ⟨y, hy⟩ := h
    exact (P.price_const o hy).le
  · have ht (y : ∀ p, t.Index p) : t.entry y = 0 := not_not.mp (not_exists.mp h y)
    rw [PricedSpace.price, (P.point _).toUpperFunctional.eq_zero ht, Real.log_zero, mul_zero]

/-- In a spectral space, the parity correction for a matrix with its columns grouped at `d`
sites costs at most one bit per site. -/
theorem matrixExteriorValue_le_minorWeightedPrice (S : SpectralSpace K X) [NeZero d]
    (C : Matrix (Fin k) (Fin (d * q)) K) (u : Fin d → X) (o : X) (hu : ∀ i, dist (u i) o ≤ 1)
    (θ : Fin (d * q) → ℝ) :
    exteriorValue S.toPricedSpace C (u ∘ siteOf) θ ≤
      S.toPricedSpace.weightedPrice (u ∘ siteOf) (minorTensor C) (binaryWeights θ) +
        ((d * Real.log 2 : ℝ) : EReal) :=
  exteriorValue_le_weightedPrice_add S.toPricedSpace C u o hu θ

/-- In characteristic two all exterior signs vanish from the price comparison, for any
placement of the columns. -/
theorem matrixExteriorValue_le_minorWeightedPrice_of_charTwo [CharP K 2] (S : SpectralSpace K X)
    (C : Matrix (Fin k) (Fin n) K) (y : Fin n → X) (θ : Fin n → ℝ) :
    exteriorValue S.toPricedSpace C y θ ≤
      S.toPricedSpace.weightedPrice y (minorTensor C) (binaryWeights θ) :=
  exteriorValue_le_weightedPrice_of_charTwo S.toPricedSpace C y θ

omit [DecidableEq X] in
/-- Supplying every binary leg from a common point at distance one costs the sum of the
softplus functions of the biases. -/
theorem minorWeightedPrice_le_transportBudget [Nonempty (Fin n)] (P : PricedSpace K X)
    (C : Matrix (Fin k) (Fin n) K) (y : Fin n → X) (o : X) (hy : ∀ i, dist (y i) o = 1)
    (θ : Fin n → ℝ) :
    P.weightedPrice y (minorTensor C) (binaryWeights θ) ≤ (transportBudget θ : EReal) := by
  let V := fun _ : Fin n => (univ : Finset Bool)
  have hV (i : Fin n) : (V i).Nonempty := univ_nonempty
  have hb := P.weightedPrice_le y (fun _ => o) (minorTensor C) (binaryWeights θ)
    V hV (fun _ _ _ => mem_univ _) (price_const_le P o _)
  have hc (i : Fin n) : PricedSpace.legBound (dist (y i) o) (V i) (hV i) (binaryWeights θ i) =
      Real.softplus (θ i) := by
    rw [hy, PricedSpace.legBound, ite_eq_left one_pos]
    change 1 * Real.log (∑ b : Bool, Real.exp (binaryWeights θ i b / 1)) = _
    rw [Fintype.sum_bool]
    simp [binaryWeights, Real.softplus, add_comm]
  refine hb.trans_eq (congrArg (fun a : ℝ => (a : EReal)) ?_)
  rw [zero_add, transportBudget]
  exact sum_congr rfl fun i _ => hc i

open Cslib.SubspaceExpr Cslib.CAT0 RowLetters

/-- The lower-price input of `DictionaryPricing.Certifies` with the absolute constant `20000`.
The selected minor table has a finite weighted price in the full transport budget interval. -/
theorem exists_vandermonde_minorPrice [Infinite K] {Y : Type} [MetricSpace Y]
    [CompleteCAT0Space Y] [DecidableEq Y] (S : SpectralSpace K Y) (C : SiteCone Y)
    (hhom : S.HasHomogeneousPrice C) (hconv : S.HasConvexPrice C) (hd : 0 < d) (hq : 0 < q)
    (hev : Even (d * q)) (u : Fin d → Y) (hbar : IsBarycenter (fun _ => 1) u C.tip)
    (hunit : ∀ i, dist (u i) C.tip = 1) :
    ∃ ξ : Fin (d * q) → K, Function.Injective ξ ∧ ∃ H : ℝ,
      S.toPricedSpace.weightedPrice (u ∘ siteOf)
        (minorTensor (rectVandermonde ξ 1 (d * q / 2)).transpose) (binaryWeights (slotBias d q)) =
          (H : EReal) ∧
      transportBudget (slotBias d q) - 20000 * (d + (1 + (d : ℝ) / q) * Real.log (d * q) ^ 2) ≤ H ∧
      H ≤ transportBudget (slotBias d q) := by
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero (d * q) := ⟨(Nat.mul_pos hd hq).ne'⟩
  let θ := slotBias d q
  let L := Real.log (d * (q : ℝ))
  obtain ⟨ξ, hξ, hlow⟩ := exists_vandermonde_matrix_near_star S C hhom hconv hd hq hev
    u hbar hunit (M := 100 * L) le_rfl
  let A := (rectVandermonde ξ 1 (d * q / 2)).transpose
  let W := S.toPricedSpace.weightedPrice (u ∘ siteOf) (minorTensor A) (binaryWeights θ)
  change ((transportBudget θ - 200 * (100 * L) * (1 + (d : ℝ) / q) * L : ℝ) : EReal) ≤
    exteriorValue S.toPricedSpace A (u ∘ siteOf) θ at hlow
  have hpar := matrixExteriorValue_le_minorWeightedPrice S A u C.tip (fun i => (hunit i).le) θ
  have hup := minorWeightedPrice_le_transportBudget S.toPricedSpace A (u ∘ siteOf) C.tip
    (fun i => hunit _) θ
  change W ≤ _ at hup
  have hfin : W ≠ ⊤ := (hup.trans_lt (EReal.coe_lt_top _)).ne
  have h : ((transportBudget θ - 200 * (100 * L) * (1 + (d : ℝ) / q) * L : ℝ) : EReal) ≤
      W + ((d * Real.log 2 : ℝ) : EReal) := hlow.trans hpar
  have hbot : W ≠ ⊥ := by
    intro hbot
    rw [hbot, EReal.bot_add] at h
    exact EReal.coe_ne_bot _ (le_bot_iff.mp h)
  have hreal := EReal.coe_toReal hfin hbot
  refine ⟨ξ, hξ, W.toReal, hreal.symm, ?_, EReal.coe_le_coe_iff.mp (hreal.le.trans hup)⟩
  rw [← hreal, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  have hbit : (d : ℝ) * Real.log 2 ≤ d := by
    apply mul_le_of_le_one_right (Nat.cast_nonneg _)
    linarith [Real.log_two_lt_d9]
  change transportBudget θ - 20000 * (d + (1 + (d : ℝ) / q) * L ^ 2) ≤ _
  nlinarith only [h, hbit, Nat.cast_nonneg (α := ℝ) d]

end Cslib.Circuits
