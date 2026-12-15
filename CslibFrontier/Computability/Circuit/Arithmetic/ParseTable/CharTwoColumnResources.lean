/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedBorderColumn
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-! # The binary advice of the effective signed column -/

public noncomputable section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal.Signed

/-- Two length headers followed by the framed compressed cuts and the basis arithmetic
advice. Each bit of either encoding occupies one physical word. -/
@[expose] def graphColumnAdviceWords {I F : Type} [Fintype I] [Field F]
    {p b : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (B : Module.Basis (Fin b) (ZMod p) F) (a : GraphEvaluatorAdvice I F) : List ℕ :=
  let rows := encGraphEvaluatorAdvice (encBasisField B) a
  let arithmetic := basisArithmeticAdvice B
  [rows.length, arithmetic.length] ++ (rows.map Bool.toNat ++ arithmetic.map Bool.toNat)

/-- Exact word count of both encoded inputs and their length headers. -/
theorem graphColumnAdviceWords_length {I F : Type} [Fintype I] [Field F]
    {p b : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (B : Module.Basis (Fin b) (ZMod p) F) (a : GraphEvaluatorAdvice I F) :
    (graphColumnAdviceWords B a).length =
      2 + (encGraphEvaluatorAdvice (encBasisField B) a).length +
        (basisArithmeticAdvice B).length := by
  simp only [graphColumnAdviceWords, List.length_append, List.length_map,
    List.length_cons, List.length_nil, Nat.add_assoc, Nat.zero_add]
  omega

/-- A common parameter count bound at size `M`, including both children of every
coefficient field in the actual parse-table parameter space. -/
def columnParameterBudget (M : ℕ) : ℕ := 3 * (M + 1) ^ 5

theorem card_signedColumnParam_le {n s M : ℕ} (hn : n ≤ M) (hs : s ≤ M) :
    Fintype.card (Param (n * 2) s n) ≤ columnParameterBudget M := by
  rw [card_param]
  let B := M + 1
  have hS : s + 1 ≤ B := Nat.succ_le_succ hs
  have hN : n + 1 ≤ B := Nat.succ_le_succ hn
  have hB : 0 < B := Nat.succ_pos _
  have hFirst : (s + 1) * (n * 2) ≤ 2 * B ^ 5 := calc
    _ ≤ B * (B * 2) := Nat.mul_le_mul hS (Nat.mul_le_mul_right _ (Nat.le_of_succ_le hN))
    _ = 2 * B ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (by decide : 2 ≤ 5))
  have hSecond : (s + 1) ^ 3 * (n + 1) ^ 2 ≤ B ^ 5 := calc
    _ ≤ B ^ 3 * B ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hS _) (Nat.pow_le_pow_left hN _)
    _ = _ := by ring
  change _ ≤ 3 * B ^ 5
  omega

/-- A common bit budget for a fixed prime or the good prime obtained by descent.
In the latter case `M` also bounds the bit length of the exceptional factor. -/
def columnPrimeBits (M : ℕ) : ℕ :=
  let h := columnParameterBudget M
  let B := 1 + 2 * M + M * (M + 1) ^ 2
  2 * (M + B * (2 * M) + (2 * M + 1) * (h + 1) * (h + 1) * 3 + 8)

theorem le_columnPrimeBits (M : ℕ) : M ≤ columnPrimeBits M := by
  unfold columnPrimeBits
  dsimp only
  omega

/-- Public bit budget for the chosen grid field. -/
def columnGridWidth (M : ℕ) : ℕ :=
  let h := columnParameterBudget M
  let r := h * (2 * M + 1) + 2 * M + 2
  let u := r * (h + 2) + 4 * M + h + 8
  columnPrimeBits M + u * (2 * h + 2 * M + 5)

theorem signedColumn_gridBits_le {n s M : ℕ} (hn : n ≤ M) (hs : s ≤ M) :
    columnPrimeBits M + graphAdviceGridBits (n * 2) s n ≤ columnGridWidth M := by
  let a := Fintype.card (Param (n * 2) s n)
  let b := columnParameterBudget M
  have hab : a ≤ b := card_signedColumnParam_le hn hs
  have hMul : a * (2 * n + 1) ≤ b * (2 * M + 1) := Nat.mul_le_mul hab (by omega)
  have hR : graphRationalDegreeBudget (n * 2) s n ≤ b * (2 * M + 1) + 2 * M + 2 := by
    change a * (2 * n + 1) + 2 * n + 2 ≤ _
    omega
  have hBig := Nat.mul_le_mul hR (Nat.add_le_add_right hab 2)
  apply Nat.add_le_add_left
  change (graphRationalDegreeBudget (n * 2) s n * (a + 2) + 2 * n + n * 2 + a + 8) *
      (2 * a + n * 2 + 5) ≤
    ((b * (2 * M + 1) + 2 * M + 2) * (b + 2) + 4 * M + b + 8) * (2 * b + 2 * M + 5)
  exact Nat.mul_le_mul (by omega) (by omega)

/-- A public polynomial bound on the two genuinely encoded advice blocks and their
length headers. Field elements are measured in basis-coordinate bits. -/
def columnAdviceBudget (M : ℕ) : ℕ :=
  let h := columnParameterBudget M
  let K := columnGridWidth M
  let w := 5 * K
  let row := (h + 3) * (2 * w + 1)
  let rows := 2 * (h + 1) + 1 + (2 * (h * (2 * row + 1)) + 1) + h * (2 * w + 1)
  let P := columnPrimeBits M
  let arithmetic := 2 * (P + 1) + 1 + (K * K + 1) * (2 * (K * (2 * P + 1)) + 1)
  2 + rows + arithmetic

@[fun_prop] theorem polynomiallyBounded_columnParameterBudget :
    PolynomiallyBounded columnParameterBudget := by
  unfold columnParameterBudget
  fun_prop

@[fun_prop] theorem polynomiallyBounded_columnPrimeBits : PolynomiallyBounded columnPrimeBits := by
  unfold columnPrimeBits
  dsimp only
  fun_prop

@[fun_prop] theorem polynomiallyBounded_columnGridWidth : PolynomiallyBounded columnGridWidth := by
  unfold columnGridWidth
  dsimp only
  fun_prop

@[fun_prop] theorem polynomiallyBounded_columnAdviceBudget :
    PolynomiallyBounded columnAdviceBudget := by
  unfold columnAdviceBudget
  dsimp only
  fun_prop

attribute [local instance] degreeIndexFintype

/-- A bounded effective column supplies compressed graph and arithmetic advice whose
total word count is polynomial even when the prime varies with the input. -/
theorem HasEffectiveGraphColumn.exists_signedColumnAdvice.{v} {p : ℕ} [Fact p.Prime]
    {Q : Type*} [Fintype Q] {n s h M : ℕ} {eParam : Param (n * 2) s n ≃ Fin h}
    (eff : HasEffectiveGraphColumn.{v} Q eParam p) (hn : 1 ≤ n) (hnM : n ≤ M) (hsM : s ≤ M)
    (hp : p ≤ 2 ^ columnPrimeBits M) :
    let m := n * 2
    let F := graphAdviceField p m s n
    let B := Module.finBasis (ZMod p) F
    ∃ a : GraphEvaluatorAdvice (Param m s n) F,
      let g := a.equations
      HasSignedBinaryColumn.{0, v} Q B eParam (Equiv.refl _) g (2 * n) ∧
      (∑ i, (g i).totalDegree) ≤ h * (2 * n) ∧
      Nat.card F ≤ p * max (graphAdviceFieldBudget m s n) 1 ∧
      Module.finrank (ZMod p) F ≤ columnGridWidth M ∧
      (graphColumnAdviceWords B a).length ≤ columnAdviceBudget M := by
  intro m F B
  have hK : columnPrimeBits M + graphAdviceGridBits m s n ≤ columnGridWidth M :=
    signedColumn_gridBits_le hnM hsM
  have hDim := (graphAdviceField_width m s n hp).2.trans hK
  have hCard : h ≤ columnParameterBudget M := by
    have he := (Fintype.card_congr eParam).trans (Fintype.card_fin h)
    exact he ▸ card_signedColumnParam_le hnM hsM
  have hLog : Nat.clog 2 h ≤ columnParameterBudget M :=
    ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.lt_two_pow_self (n := h)).le).trans hCard
  obtain ⟨a, hCol, hDegree, hRows, hArithmetic⟩ :=
    eff.exists_encoded_advice hp hn
  refine ⟨a, hCol, hDegree, (graphAdviceField_card p m s n).2, hDim, ?_⟩
  rw [graphColumnAdviceWords_length]
  apply (Nat.add_le_add (Nat.add_le_add_left hRows 2) hArithmetic).trans
  unfold columnAdviceBudget
  dsimp only
  gcongr

/-- A characteristic-two signed degree-component border circuit supplies the actual
compressed graph and basis encodings for its disagreeing column. Their total physical
length is bounded by a fixed polynomial in the original public dimensions. -/
theorem exists_charTwo_signedColumnAdvice {K : Type} [Field K] [CharP K 2]
    {Q : Type*} [Fintype Q] {n s h M : ℕ}
    (hn : 1 ≤ n) (hnM : n ≤ M) (hsM : s ≤ M)
    (eParam : Param (n * 2) s n ≃ Fin h)
    (hc : ApproximatedWithinDegree
      (MvPolynomial.map (Int.castRingHom K) (polynomial n)) n s) :
    letI : Fact (Nat.Prime 2) := ⟨by decide⟩
    let m := n * 2
    let F := graphAdviceField 2 m s n
    let B := Module.finBasis (ZMod 2) F
    ∃ a : GraphEvaluatorAdvice (Param m s n) F,
      let g := a.equations
      HasSignedBinaryColumn Q B eParam (Equiv.refl _) g (2 * n) ∧
      (∑ i, (g i).totalDegree) ≤ h * (2 * n) ∧
      Nat.card F ≤ 2 * max (graphAdviceFieldBudget m s n) 1 ∧
      Module.finrank (ZMod 2) F ≤ columnGridWidth M ∧
      (graphColumnAdviceWords B a).length ≤ columnAdviceBudget M := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact (effective_column_of_signed_border_charP (Q := Q) hn eParam hc).exists_signedColumnAdvice
    hn hnM hsM (Nat.le_self_pow (Nat.ne_of_gt (hn.trans (hnM.trans (le_columnPrimeBits M)))) _)

end Cslib.Circuits.Arithmetic.ParseTable
