/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import CslibFrontier.Computability.Circuit.Arithmetic.NonscalarCost
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Prod

/-!
# Strassen bi-homogeneous rank extraction from matrix-multiplication circuits

Converse to Strassen's block recursion (`admissibleExponent_of_rank`): over any commutative semiring
`K`, an arithmetic circuit
`C : Circuit (arithSignature K) (n * n + n * n) (n * n)` computing `n × n` matrix multiplication
yields a bilinear algorithm of rank at most `2 * C.nonscalarMulCost` — and hence at
most `2 * C.size` — for `Tensor.mm n n n` (see `rank_mm_two_mul_nonscalarMulCost`,
[Strassen][Strassen1973b];
[Bürgisser, Clausen and Shokrollahi][BurgisserClausenShokrollahi1997], Chapter 14).
A gate contributes only if both input wires compute nonconstant formal polynomials.

Feeding `(s • A, t • B)` in the bivariate polynomial ring `K[t][s]` isolates the `(1, 1)`
bi-homogeneous component of every wire, where each nonscalar product contributes at most two
rank-one bilinear products `(L_A(x) · R_B(y)) + (L_A(y) · R_B(x))`. Since the circuit computes
the product formally (`ComputesMatMul`), its output is `s t (A * B)`, whose `(1, 1)`
component is `A * B`. Consequently (`exists_rank_mm_le_rpow`), over any commutative semiring `K` and
every `τ > omega K`, there exists `c > 0` such that `Tensor.mm D D D` has rank at most `c * D ^ τ`
for every `D ≥ 1`. Together with block recursion this identifies `omega K` with the rank exponent
`rankExponent K` over every nontrivial commutative semiring (`omega_eq_rankExponent`).

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.two_le_omega`: over a nontrivial commutative
  semiring `K`, `2 ≤ omega K`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.rank_mm_two_mul_nonscalarMulCost`:
  `ComputesMatMul K C` implies `Tensor.Rank (2 * C.nonscalarMulCost) (Tensor.mm n n n)` over a
  commutative semiring `K`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.rank_mm_two_mul_size`: `ComputesMatMul K C`
  implies `Tensor.Rank (2 * C.size) (Tensor.mm n n n)` over a commutative semiring `K`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.exists_rank_mm_le_rpow`: for every `τ > omega K`,
  `Tensor.mm D D D` has rank `O(D ^ τ)`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.rankExponent`,
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega_eq_rankExponent`: `omega K` is the rank
  exponent over every nontrivial commutative semiring.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.rpow_omega_le_of_rank_mm` and
  `ComputesMatMul.rpow_omega_le_two_mul_nonscalarMulCost`:
  lower bounds at every side length for rank and nonscalar multiplication gates.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.le_omega_iff_forall_nonscalarMulCost` gives
  an exact criterion for an exponent lower bound in terms of gates at all positive sizes.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.div_le_omega_iff_rank_pow` expresses a rational
  lower bound on the exponent as an integer inequality for every square rank decomposition.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega_eq_three_iff`: the exponent is cubic
  exactly when `1` has no additive inverse.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.rankExponent_le_of_rank`: comparison of rank
  exponents.

## References

* [V. Strassen, *Vermeidung von Divisionen*][Strassen1973b]
* [P. Bürgisser, M. Clausen, M. A. Shokrollahi, *Algebraic Complexity
  Theory*][BurgisserClausenShokrollahi1997], Chapter 14
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Circuits Cslib.Tensor

/-- Over any nontrivial commutative semiring `K`, the matrix-multiplication exponent is at least
`2`. -/
theorem two_le_omega (K : Type*) [CommSemiring K] [Nontrivial K] : 2 ≤ omega K :=
  le_csInf ⟨3, admissibleExponent_three (K := K)⟩ fun _ h => two_le_of_admissibleExponent h

/-! ### Strassen `(1, 1)` bi-homogeneous rank extraction -/

/-- Bivariate polynomials `K[t][s]`, with outer variable `s` and inner variable `t`. -/
private abbrev Biv (K : Type*) [CommSemiring K] := Polynomial (Polynomial K)

/-- The `(i, j)` coefficient of `P(s, t) ∈ K[t][s]` (degree `i` in `s`, degree `j` in `t`). -/
private def bivCoeff {K : Type*} [CommSemiring K] (i j : ℕ) (P : Biv K) : K :=
  (P.coeff i).coeff j

private theorem bivCoeff_add {K : Type*} [CommSemiring K] (i j : ℕ) (P Q : Biv K) :
    bivCoeff i j (P + Q) = bivCoeff i j P + bivCoeff i j Q := by
  simp [bivCoeff]

private theorem bivCoeff_const {K : Type*} [CommSemiring K] (c : K) :
    bivCoeff 0 0 (Polynomial.C (Polynomial.C c) : Biv K) = c ∧
      bivCoeff 1 0 (Polynomial.C (Polynomial.C c) : Biv K) = 0 ∧
      bivCoeff 0 1 (Polynomial.C (Polynomial.C c) : Biv K) = 0 ∧
      bivCoeff 1 1 (Polynomial.C (Polynomial.C c) : Biv K) = 0 := by
  simp [bivCoeff]

private theorem bivCoeff_mul_00 {K : Type*} [CommSemiring K] (P Q : Biv K) :
    bivCoeff 0 0 (P * Q) = bivCoeff 0 0 P * bivCoeff 0 0 Q := by
  simp [bivCoeff]

private theorem bivCoeff_mul_10 {K : Type*} [CommSemiring K] (P Q : Biv K) :
    bivCoeff 1 0 (P * Q) = bivCoeff 0 0 P * bivCoeff 1 0 Q + bivCoeff 1 0 P * bivCoeff 0 0 Q := by
  simp [bivCoeff, Polynomial.mul_coeff_one]

private theorem bivCoeff_mul_01 {K : Type*} [CommSemiring K] (P Q : Biv K) :
    bivCoeff 0 1 (P * Q) = bivCoeff 0 0 P * bivCoeff 0 1 Q + bivCoeff 0 1 P * bivCoeff 0 0 Q := by
  simp [bivCoeff, Polynomial.mul_coeff_one]

private theorem bivCoeff_mul_11 {K : Type*} [CommSemiring K] (P Q : Biv K) :
    bivCoeff 1 1 (P * Q) =
      bivCoeff 0 0 P * bivCoeff 1 1 Q + bivCoeff 1 1 P * bivCoeff 0 0 Q +
        bivCoeff 1 0 P * bivCoeff 0 1 Q + bivCoeff 0 1 P * bivCoeff 1 0 Q := by
  simp only [bivCoeff, Polynomial.mul_coeff_one, Polynomial.coeff_add]
  ring

/-- Bivariate inputs `(s • A, t • B)` to an `n × n` matrix multiplication circuit. -/
private noncomputable def bivMatInputs {K : Type*} [CommSemiring K] {n : ℕ}
    (A B : Fin n × Fin n → K) : Fin (n * n + n * n) → Biv K :=
  matrixInputs (Biv K)
    (Matrix.of fun i j => Polynomial.C (Polynomial.C (A (i, j))) * Polynomial.X)
    (Matrix.of fun i j => Polynomial.C (Polynomial.C (B (i, j)) * Polynomial.X))

private theorem trace_gate_op {K : Type*} [CommSemiring K] {m p : ℕ}
    (C : Circuit (arithSignature K) m p) (I : Interpretation (arithSignature K) (Biv K))
    (inp : Fin m → Biv K) (k : Fin C.size) {op : ArithOp K}
    (hop : (C.program.lines k).op = op) :
    C.program.trace I inp (.gate k) =
      I op (fun i => C.program.trace I inp
        ((C.program.lines k).wires (Fin.cast (congrArg (ArithOp.arity K) hop.symm) i))) := by
  rw [C.program.trace_gate]
  revert hop
  rcases C.program.lines k with ⟨op', wires⟩
  rintro rfl
  rfl

private theorem trace_biv_const {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (arithSignature K) (n * n + n * n) g) (A B : Fin n × Fin n → K)
    (w : Wire (n * n + n * n) g) {d : K}
    (hd : MvPolynomial.C d = p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X w) :
    p.trace (arithInterpretationWith K (Polynomial.C ∘ Polynomial.C)) (bivMatInputs A B) w =
      Polynomial.C (Polynomial.C d) := by
  let c : Circuit (arithSignature K) (n * n + n * n) 1 := ⟨p, fun _ => w⟩
  have e := c.eval₂_arithInterpretationWith_mvPolynomial id (Polynomial.C.comp Polynomial.C)
    (bivMatInputs A B) 0
  rw [Function.comp_id, Function.comp_id] at e
  change MvPolynomial.C d = c.eval (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X 0 at hd
  rw [← hd, MvPolynomial.eval₂_C] at e
  exact e.symm

open scoped Matrix in
/-- The `(1, 1)` component of each wire is a linear combination of the same
`2 * C.nonscalarMulCost` bilinear products. The encoder matrices are shared by all wires,
and each wire has its own decoder row. -/
private theorem exists_biv_wire_decomp {K : Type*} [CommSemiring K] {n : ℕ}
    (C : Circuit (arithSignature K) (n * n + n * n) (n * n)) :
    ∃ α β : Matrix (Fin (2 * C.nonscalarMulCost)) (Fin n × Fin n) K,
      ∀ w : Wire (n * n + n * n) C.size,
        ∃ γ : Fin (2 * C.nonscalarMulCost) → K, ∀ A B : Fin n × Fin n → K,
          bivCoeff 1 1 (C.program.trace
            (arithInterpretationWith K (Polynomial.C ∘ Polynomial.C))
            (bivMatInputs A B) w) =
              γ ⬝ᵥ (Tensor.unit _).bil (α *ᵥ A) (β *ᵥ B) := by
  classical
  set I := arithInterpretationWith K (Polynomial.C ∘ Polynomial.C : K → Biv K)
  have hI_add (v) : I .add v = v 0 + v 1 := rfl
  have hI_mul (v) : I .mul v = v 0 * v 1 := rfl
  have hI_const (c) (v) : I (.const c) v = Polynomial.C (Polynomial.C c) := rfl
  have hlin : ∀ w : Wire (n * n + n * n) C.size,
      (∃ c₀ : K, ∀ A B, bivCoeff 0 0 (C.program.trace I (bivMatInputs A B) w) = c₀) ∧
      (∃ fA : Fin n × Fin n → K, ∀ A B,
        bivCoeff 1 0 (C.program.trace I (bivMatInputs A B) w) = fA ⬝ᵥ A) ∧
      (∃ fB : Fin n × Fin n → K, ∀ A B,
        bivCoeff 0 1 (C.program.trace I (bivMatInputs A B) w) = fB ⬝ᵥ B) := by
    refine C.program.wire_induction ?_ ?_
    · refine Fin.addCases (fun i => ?_) (fun j => ?_)
      · refine ⟨⟨0, fun A B => ?_⟩, ⟨Pi.single (finProdFinEquiv.symm i) 1, fun A B => ?_⟩,
          ⟨0, fun A B => ?_⟩⟩ <;> simp [Program.trace, bivMatInputs, matrixInputs, entry, bivCoeff]
      · refine ⟨⟨0, fun A B => ?_⟩, ⟨0, fun A B => ?_⟩,
          ⟨Pi.single (finProdFinEquiv.symm j) 1, fun A B => ?_⟩⟩ <;>
          simp [Program.trace, bivMatInputs, matrixInputs, entry, bivCoeff, -Fin.natAdd_eq_addNat]
    · intro k ih
      rcases hop : (C.program.lines k).op with _ | _ | c
      · obtain ⟨⟨c0, hc0⟩, ⟨fA0, hfA0⟩, ⟨fB0, hfB0⟩⟩ :=
          ih (Fin.cast (congrArg (ArithOp.arity K) hop.symm) 0)
        obtain ⟨⟨c1, hc1⟩, ⟨fA1, hfA1⟩, ⟨fB1, hfB1⟩⟩ :=
          ih (Fin.cast (congrArg (ArithOp.arity K) hop.symm) 1)
        exact ⟨⟨c0 + c1, fun A B => by
            rw [trace_gate_op C I _ k hop, hI_add, bivCoeff_add, hc0, hc1]⟩,
          ⟨fA0 + fA1, fun A B => by
            rw [trace_gate_op C I _ k hop, hI_add, bivCoeff_add, hfA0, hfA1, add_dotProduct]⟩,
          ⟨fB0 + fB1, fun A B => by
            rw [trace_gate_op C I _ k hop, hI_add, bivCoeff_add, hfB0, hfB1, add_dotProduct]⟩⟩
      · obtain ⟨⟨c0, hc0⟩, ⟨fA0, hfA0⟩, ⟨fB0, hfB0⟩⟩ :=
          ih (Fin.cast (congrArg (ArithOp.arity K) hop.symm) 0)
        obtain ⟨⟨c1, hc1⟩, ⟨fA1, hfA1⟩, ⟨fB1, hfB1⟩⟩ :=
          ih (Fin.cast (congrArg (ArithOp.arity K) hop.symm) 1)
        exact ⟨⟨c0 * c1, fun A B => by
            rw [trace_gate_op C I _ k hop, hI_mul, bivCoeff_mul_00, hc0, hc1]⟩,
          ⟨c0 • fA1 + c1 • fA0, fun A B => by
            simp [trace_gate_op C I _ k hop, hI_mul, bivCoeff_mul_10, hc0, hc1,
              hfA0, hfA1, mul_comm c1]⟩,
          ⟨c0 • fB1 + c1 • fB0, fun A B => by
            simp [trace_gate_op C I _ k hop, hI_mul, bivCoeff_mul_01, hc0, hc1,
              hfB0, hfB1, mul_comm c1]⟩⟩
      · obtain ⟨h00, h10, h01, -⟩ := bivCoeff_const c
        exact ⟨⟨c, fun A B => by rw [trace_gate_op C I _ k hop, hI_const, h00]⟩,
          ⟨0, fun A B => by simp [trace_gate_op C I _ k hop, hI_const, h10]⟩,
          ⟨0, fun A B => by simp [trace_gate_op C I _ k hop, hI_const, h01]⟩⟩
  choose hc hA hB using hlin
  choose c₀ hc₀ using hc
  choose fA hfA using hA
  choose fB hfB using hB
  let MulGate := {k : Fin C.size // C.program.IsNonscalarMulGate k}
  set m := C.nonscalarMulCost
  have hcard_mul : Fintype.card MulGate = m := by
    rw [Fintype.card_subtype, Finset.card_filter]
    rfl
  let e : (Fin 2 × MulGate) ≃ Fin (2 * m) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, hcard_mul])
  let mulWire (g : MulGate) (i : Fin 2) : Wire (n * n + n * n) C.size :=
    (C.program.lines g.val).mulWire g.property.choose i
  let α : Matrix (Fin (2 * m)) (Fin n × Fin n) K := Matrix.of fun ν =>
    fA (mulWire (e.symm ν).2 (e.symm ν).1)
  let β : Matrix (Fin (2 * m)) (Fin n × Fin n) K := Matrix.of fun ν =>
    fB (mulWire (e.symm ν).2 (if (e.symm ν).1 = 0 then 1 else 0))
  refine ⟨α, β, C.program.wire_induction ?_ ?_⟩
  · refine Fin.addCases (fun i => ⟨0, fun A B => ?_⟩) (fun j => ⟨0, fun A B => ?_⟩) <;>
      simp [Program.trace, bivMatInputs, matrixInputs, entry, bivCoeff, -Fin.natAdd_eq_addNat]
  · intro k ih
    rcases hop : (C.program.lines k).op with _ | _ | c
    · obtain ⟨γ0, hγ0⟩ := ih (Fin.cast (congrArg (ArithOp.arity K) hop.symm) 0)
      obtain ⟨γ1, hγ1⟩ := ih (Fin.cast (congrArg (ArithOp.arity K) hop.symm) 1)
      exact ⟨γ0 + γ1, fun A B => by
        rw [trace_gate_op C I _ k hop, hI_add, bivCoeff_add, hγ0, hγ1, add_dotProduct]⟩
    · obtain ⟨γ0, hγ0⟩ := ih (Fin.cast (congrArg (ArithOp.arity K) hop.symm) 0)
      obtain ⟨γ1, hγ1⟩ := ih (Fin.cast (congrArg (ArithOp.arity K) hop.symm) 1)
      by_cases hns : C.program.IsNonscalarMulGate k
      case neg =>
        -- Multiplication by a scalar only rescales a previous linear combination.
        let arg := (C.program.lines k).mulWire hop
        let P := C.program.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X
        have h : P (arg 0) ∈ Set.range MvPolynomial.C ∨ P (arg 1) ∈ Set.range MvPolynomial.C := by
          by_contra! hn
          exact hns ⟨hop, hn⟩
        dsimp only [arg, Line.mulWire] at h
        rcases h with ⟨d, hd⟩ | ⟨d, hd⟩
        · refine ⟨d • γ1, fun A B => ?_⟩
          rw [trace_gate_op C I _ k hop, hI_mul, trace_biv_const _ _ _ _ hd, bivCoeff_mul_11,
            hγ1]
          simp [bivCoeff]
        · refine ⟨d • γ0, fun A B => ?_⟩
          rw [trace_gate_op C I _ k hop, hI_mul, trace_biv_const _ _ _ _ hd, mul_comm,
            bivCoeff_mul_11, hγ0]
          simp [bivCoeff]
      let g : MulGate := ⟨k, hns⟩
      refine ⟨c₀ (mulWire g 0) • γ1 + c₀ (mulWire g 1) • γ0 +
        Pi.single (e (0, g)) 1 + Pi.single (e (1, g)) 1, fun A B => ?_⟩
      rw [trace_gate_op C I _ k hop, hI_mul, bivCoeff_mul_11,
        hc₀, hc₀, hfA, hfB, hfA, hfB, hγ0, hγ1]
      simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, single_one_dotProduct,
        bil_unit, Matrix.mulVec, α, β, Matrix.of_apply, e.symm_apply_apply, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide]
      rw [mul_comm _ (c₀ _), mul_comm (fB _ ⬝ᵥ B)]
      rfl
    · obtain ⟨-, -, -, h11⟩ := bivCoeff_const c
      exact ⟨0, fun A B => by simp [trace_gate_op C I _ k hop, hI_const, h11]⟩

/-- **Strassen `(1, 1)` bi-homogeneous rank extraction (nonscalar count).** Over any
commutative semiring `K`, an arithmetic circuit computing
`n × n` matrix multiplication with `m = C.nonscalarMulCost` nonscalar multiplications
yields a bilinear algorithm of rank at most `2 * m` for `Tensor.mm n n n`. -/
theorem rank_mm_two_mul_nonscalarMulCost {K : Type*} [CommSemiring K] {n : ℕ}
    {C : Circuit (arithSignature K) (n * n + n * n) (n * n)} (hC : ComputesMatMul K C) :
    Rank (2 * C.nonscalarMulCost) (mm n n n : Tensor K _ _ _) := by
  obtain ⟨α, β, hwire⟩ := exists_biv_wire_decomp C
  choose γ hγ using fun c : Fin n × Fin n => hwire (C.outputs (finProdFinEquiv c))
  refine ⟨α, β, Matrix.of γ, Tensor.ext_of_bil fun A B => ?_⟩
  funext c
  rw [bil_restrict, bil_mm]
  refine (hγ c A B).symm.trans ?_
  set P : Biv K := C.eval (arithInterpretationWith K (Polynomial.C ∘ Polynomial.C))
    (bivMatInputs A B) (finProdFinEquiv c)
  change bivCoeff 1 1 P = ∑ j, A (c.1, j) * B (j, c.2)
  set val : K := ∑ j, A (c.1, j) * B (j, c.2)
  -- the inputs `(s • A, t • B)` are matrices over the `K`-algebra `K[t][s]`
  have hmap : (Polynomial.C ∘ Polynomial.C : K → Biv K) = algebraMap K (Biv K) :=
    funext fun k => by simp [Polynomial.algebraMap_apply]
  have hP : P = Polynomial.C (Polynomial.C val * Polynomial.X) * Polynomial.X := by
    dsimp only [P]
    rw [bivMatInputs, hmap, hC.eval_algebra]
    simp only [entry, Equiv.symm_apply_apply, Matrix.mul_apply, Matrix.of_apply, val, map_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul]
    ring
  rw [hP]
  simp [bivCoeff]

/-- **Strassen `(1, 1)` bi-homogeneous rank extraction (circuit size).** Over any
commutative semiring `K`, an arithmetic circuit of size `s`
computing `n × n` matrix multiplication yields a bilinear algorithm of rank at most `2 * s` for
`Tensor.mm n n n`. -/
theorem rank_mm_two_mul_size {K : Type*} [CommSemiring K] {n : ℕ}
    {C : Circuit (arithSignature K) (n * n + n * n) (n * n)} (hC : ComputesMatMul K C) :
    Rank (2 * C.size) (mm n n n : Tensor K _ _ _) := by
  exact (rank_mm_two_mul_nonscalarMulCost hC).mono
    (Nat.mul_le_mul_left 2 C.nonscalarMulCost_le_size)

private theorem exists_circuit_bound (K : Type*) [CommSemiring K] {τ : ℝ} (hτ : omega K < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ C : Circuit (arithSignature K) (n * n + n * n) (n * n),
        ComputesMatMul K C ∧ 2 * (C.size : ℝ) ≤ c * (n : ℝ) ^ τ := by
  set ε : ℝ := (τ - omega K) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hne : {τ' : ℝ | AdmissibleExponent K τ'}.Nonempty := ⟨3, admissibleExponent_three (K := K)⟩
  obtain ⟨τ₀, hτ₀_adm, hτ₀_lt⟩ := exists_lt_of_csInf_lt hne (by dsimp only [ε]; linarith :
    omega K < omega K + ε)
  have hadm : AdmissibleExponent K (omega K + ε) := hτ₀_adm.mono hτ₀_lt.le
  obtain ⟨c₀, hc₀, hC⟩ := hadm ε hε
  have hτ_eq : omega K + ε + ε = τ := by dsimp only [ε]; ring
  refine ⟨2 * c₀, by positivity, fun D hD => ?_⟩
  obtain ⟨C, hcomp, hsize⟩ := hC D hD
  rw [hτ_eq] at hsize
  exact ⟨C, hcomp, by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsize (by norm_num)⟩

open Filter in
/-- A strict saving in the exponent absorbs every constant factor, in particular the
factor two in bilinear rank extraction. Keep the actual circuit as witness. -/
private theorem exists_circuit_two_mul_size_lt (K : Type*) [CommSemiring K] {τ : ℝ}
    (hτ : omega K < τ) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ C : Circuit (arithSignature K) (n * n + n * n) (n * n),
      ComputesMatMul K C ∧ 2 * (C.size : ℝ) < (n : ℝ) ^ τ := by
  obtain ⟨s, hs, hst⟩ := exists_between hτ
  obtain ⟨c, _, hC⟩ := exists_circuit_bound K hs
  have h := (tendsto_rpow_atTop (sub_pos.mpr hst)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hcn⟩ :=
    ((eventually_ge_atTop (2 : ℕ)).and (h.eventually (eventually_gt_atTop c))).exists
  obtain ⟨C, hc, hsize⟩ := hC n (by lia)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by lia : 0 < n)
  refine ⟨n, hn, C, hc, hsize.trans_lt ?_⟩
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos hn' s)).mp
    (by rw [← Real.rpow_sub hn']; exact hcn)

/-- **From `omega K` to bilinear rank of square matrix multiplication.** Over a commutative semiring
`K`, for every `τ > omega K` there exists `c > 0` such that for all `D ≥ 1`, `Tensor.mm D D D` has
rank `r ≤ c * D ^ τ`. -/
theorem exists_rank_mm_le_rpow (K : Type*) [CommSemiring K] {τ : ℝ} (hτ : omega K < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ D : ℕ, 1 ≤ D →
      ∃ r : ℕ, (r : ℝ) ≤ c * (D : ℝ) ^ τ ∧ Rank r (mm D D D : Tensor K _ _ _) := by
  obtain ⟨c, hc, hC⟩ := exists_circuit_bound K hτ
  refine ⟨c, hc, fun D hD => ?_⟩
  obtain ⟨C, hcomp, hsize⟩ := hC D hD
  exact ⟨2 * C.size, by simpa using hsize, rank_mm_two_mul_size hcomp⟩

/-! ### The exponent is the rank exponent -/

/-- The *rank exponent* of matrix multiplication over `K`: `sInf` of the set of `τ` such that, for
some `v ≥ 2`, the tensor `⟨v, v, v⟩` has a rank decomposition with at most `v ^ τ` terms.

It is meant for a nontrivial `K`. Then the set is nonempty and bounded below by `2` (the flattening
bound), so `rankExponent K` is its infimum (`omega_eq_rankExponent`). Over the zero ring,
`Rank 0 (mm v v v)` holds, every real `τ` is in the set, and `sInf` returns Lean's junk value `0`
for a set that is not bounded below. -/
noncomputable def rankExponent (K : Type*) [CommSemiring K] : ℝ :=
  sInf {τ : ℝ | ∃ v r : ℕ, 2 ≤ v ∧ Rank r (mm v v v : Tensor K _ _ _) ∧ (r : ℝ) ≤ (v : ℝ) ^ τ}

private theorem rankExponent_set_nonempty (K : Type*) [CommSemiring K] :
    {τ : ℝ | ∃ v r : ℕ, 2 ≤ v ∧ Rank r (mm v v v : Tensor K _ _ _) ∧
      (r : ℝ) ≤ (v : ℝ) ^ τ}.Nonempty :=
  ⟨3, 2, 2 * 2 * 2, le_rfl, rank_mm 2 2 2, by norm_num⟩

/-- Every exponent of a rank decomposition of `⟨v, v, v⟩`, `v ≥ 2`, is at least `2`
(`Tensor.mul_self_le_of_rank_mm`). -/
private theorem two_le_of_mem_rankExponent_set {K : Type*} [CommSemiring K] [Nontrivial K] {τ : ℝ}
    (hτ : τ ∈ {τ : ℝ | ∃ v r : ℕ, 2 ≤ v ∧ Rank r (mm v v v : Tensor K _ _ _) ∧
      (r : ℝ) ≤ (v : ℝ) ^ τ}) : 2 ≤ τ := by
  obtain ⟨v, r, hv, hr, hrτ⟩ := hτ
  have hv1 : (1 : ℝ) < v := by exact_mod_cast hv
  have h2 : (v : ℝ) ^ (2 : ℝ) ≤ (v : ℝ) ^ τ := by
    rw [Real.rpow_two, sq]
    exact le_trans (by exact_mod_cast mul_self_le_of_rank_mm hr) hrτ
  exact (Real.rpow_le_rpow_left_iff hv1).1 h2

/-- **Strassen's characterization of the exponent** ([Bürgisser, Clausen and
Shokrollahi][BurgisserClausenShokrollahi1997], §15.1, Proposition (15.1), p. 376): over every
nontrivial commutative semiring, the exponent of matrix multiplication by circuits is the rank
exponent. Block recursion (`admissibleExponent_of_rank`) gives `omega K ≤ rankExponent K`, and the
rank extraction on a circuit below each strict upper exponent gives the converse.

Source and model. The source states the equality over a field. There, `ω` is defined by the
number of arithmetic operations of division-free formal computations, and the rank side by the
asymptotic bound `R(⟨h, h, h⟩) = O(h ^ τ)`. Here:
* `omega K` counts all gates of division-free formal circuits (`ComputesMatMul`): additions,
  multiplications and constants, each of cost one;
* `rankExponent K` takes the infimum over the `τ` for which a single format `v ≥ 2` has
  `R(⟨v, v, v⟩) ≤ v ^ τ`. This single-format infimum equals the source's asymptotic one (tensor
  powers give one direction, a large `h` the other), but this file proves the equality with
  `omega K` for the single-format version directly;
* here `K` is any nontrivial commutative semiring, a library generalization. Extraction runs
  in `K[t][s]` (`rank_mm_two_mul_size`), and the lower bound `2 ≤ τ` uses either matrix rank or
  the sharp cubic bound when `1` has no additive inverse
  (`Tensor.mul_self_le_of_rank_mm`). -/
theorem omega_eq_rankExponent (K : Type*) [CommSemiring K] [Nontrivial K] :
    omega K = rankExponent K := by
  have hbdd : BddBelow {τ : ℝ | ∃ v r : ℕ, 2 ≤ v ∧ Rank r (mm v v v : Tensor K _ _ _) ∧
      (r : ℝ) ≤ (v : ℝ) ^ τ} := ⟨2, fun _ hτ => two_le_of_mem_rankExponent_set hτ⟩
  refine le_antisymm (le_csInf (rankExponent_set_nonempty K) fun τ hτ => ?_)
    (le_of_forall_pos_le_add fun ε hε => ?_)
  · -- block recursion at every exponent `τ + ε`
    have h2 := two_le_of_mem_rankExponent_set hτ
    obtain ⟨v, r, hv, hr, hrτ⟩ := hτ
    refine le_of_forall_pos_le_add fun ε hε => omega_le_of_admissibleExponent
      (admissibleExponent_of_rank hv hr (hrτ.trans ?_) (by linarith))
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ v)) (by linarith)
  · obtain ⟨v, hv, C, hC, hsize⟩ := exists_circuit_two_mul_size_lt K
      (lt_add_of_pos_right (omega K) hε)
    exact csInf_le hbdd ⟨v, 2 * C.size, hv, rank_mm_two_mul_size hC, by simpa using hsize.le⟩

/-- A strict saving in the exponent is witnessed by a single square format of side at least two
with a strict saving in the number of bilinear terms. -/
theorem omega_lt_iff_exists_rank (K : Type*) [CommSemiring K] [Nontrivial K] {τ : ℝ} :
    omega K < τ ↔ ∃ n r : ℕ, 2 ≤ n ∧ Rank r (mm n n n : Tensor K _ _ _) ∧
      (r : ℝ) < (n : ℝ) ^ τ := by
  rw [omega_eq_rankExponent, rankExponent]
  constructor
  · intro h
    obtain ⟨t, ⟨n, r, hn, hr, ht⟩, htτ⟩ := exists_lt_of_csInf_lt (rankExponent_set_nonempty K) h
    have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
    exact ⟨n, r, hn, hr, ht.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn₁ htτ)⟩
  · rintro ⟨n, r, hn, hr, hτ⟩
    have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
    have hn₀ : 0 < n := Nat.zero_lt_of_lt hn
    have hr₀ : (0 : ℝ) < r := by
      exact_mod_cast (Nat.mul_pos hn₀ hn₀).trans_le (mul_self_le_of_rank_mm hr)
    refine (csInf_le ⟨2, fun _ ht => two_le_of_mem_rankExponent_set ht⟩
      ⟨n, r, hn, hr, (Real.rpow_logb (zero_lt_one.trans hn₁) hn₁.ne' hr₀).ge⟩).trans_lt ?_
    exact (Real.logb_lt_iff_lt_rpow hn₁ hr₀).mpr hτ

/-- Every square rank decomposition pays the circuit exponent at its own side length,
including the degenerate sides zero and one. -/
theorem rpow_omega_le_of_rank_mm {K : Type*} [CommSemiring K] [Nontrivial K] {n r : ℕ}
    (hr : Rank r (mm n n n : Tensor K _ _ _)) : (n : ℝ) ^ omega K ≤ r := by
  have hpos : 0 < omega K := lt_of_lt_of_le (by norm_num) (two_le_omega K)
  rcases n with _ | _ | n
  · simp [Real.zero_rpow hpos.ne']
  · simpa using (show (1 : ℝ) * 1 ≤ r by exact_mod_cast mul_self_le_of_rank_mm hr)
  · exact le_of_not_gt fun h =>
      (lt_irrefl (omega K)) ((omega_lt_iff_exists_rank K).mpr ⟨_, _, by lia, hr, h⟩)

/-- A formal division-free matrix multiplication circuit at side `n` needs at least
`n ^ omega K / 2` nonscalar multiplication gates. -/
theorem ComputesMatMul.rpow_omega_le_two_mul_nonscalarMulCost {K : Type*}
    [CommSemiring K] [Nontrivial K]
    {n : ℕ} {C : Circuit (arithSignature K) (n * n + n * n) (n * n)} (hC : ComputesMatMul K C) :
    (n : ℝ) ^ omega K ≤ 2 * (C.nonscalarMulCost : ℝ) := by
  simpa using rpow_omega_le_of_rank_mm (rank_mm_two_mul_nonscalarMulCost hC)

/-- An exponent lower bound is equivalent to a uniform finite lower bound on the
number of nonscalar multiplications in formal division-free circuits. -/
theorem le_omega_iff_forall_nonscalarMulCost (K : Type*) [CommSemiring K] [Nontrivial K] (τ : ℝ) :
    τ ≤ omega K ↔ ∀ n : ℕ, 1 ≤ n →
      ∀ C : Circuit (arithSignature K) (n * n + n * n) (n * n), ComputesMatMul K C →
        (n : ℝ) ^ τ ≤ 2 * (C.nonscalarMulCost : ℝ) := by
  refine ⟨fun h n hn C hc => (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h).trans
    hc.rpow_omega_le_two_mul_nonscalarMulCost, fun h => le_of_not_gt fun hτ => ?_⟩
  obtain ⟨n, hn, C, hc, hsize⟩ := exists_circuit_two_mul_size_lt K hτ
  exact hsize.not_ge ((h n (by lia) C hc).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast C.nonscalarMulCost_le_size) (by norm_num)))

/-- A rational lower bound on the exponent is equivalent to an integer inequality for every
square rank decomposition. At `a = 9`, `b = 4` the inequality is the per-size rank bound
in [OpenAI][OpenAI2026MatrixExponentNineFourths], §2.4, Corollary 1.2. -/
theorem div_le_omega_iff_rank_pow (K : Type*) [CommSemiring K] [Nontrivial K] (a b : ℕ)
    (hb : 0 < b) :
    (a : ℝ) / b ≤ omega K ↔
      ∀ n r : ℕ, 2 ≤ n → Rank r (mm n n n : Tensor K _ _ _) → n ^ a ≤ r ^ b := by
  have threshold (n r : ℕ) : (r : ℝ) < (n : ℝ) ^ ((a : ℝ) / b) ↔ r ^ b < n ^ a := by
    have heq : ((n : ℝ) ^ ((a : ℝ) / b)) ^ b = (n : ℝ) ^ a := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),
        div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne'), Real.rpow_natCast]
    rw [← pow_lt_pow_iff_left₀ (Nat.cast_nonneg (α := ℝ) r)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) hb.ne', heq]
    norm_cast
  rw [← not_lt, omega_lt_iff_exists_rank]
  simp only [threshold, not_exists, not_and, not_lt]

/-- Over a nontrivial commutative semiring, formal division-free matrix multiplication has
exponent three exactly when `1` has no additive inverse. This library deduction compares
the seven-product identity with the obstruction to any saving at any size. -/
theorem omega_eq_three_iff (K : Type*) [CommSemiring K] [Nontrivial K] :
    omega K = 3 ↔ ¬ IsAddUnit (1 : K) := by
  have h : 3 ≤ omega K ↔ ∀ n r : ℕ, 2 ≤ n → Rank r (mm n n n : Tensor K _ _ _) → n ^ 3 ≤ r := by
    simpa using div_le_omega_iff_rank_pow K 3 1 (by decide)
  rw [le_antisymm_iff, and_iff_right (omega_le_of_admissibleExponent admissibleExponent_three), h]
  constructor
  · exact fun hb hu => (by decide : ¬ 2 ^ 3 ≤ 7)
      (hb 2 7 le_rfl (rank_seven_mm_two_iff.mpr hu))
  · intro hn n _ _ hr
    simpa only [pow_succ n 2, sq] using mul_mul_le_of_rank_mm hn hr

/-- If every rank decomposition of `⟨v, v, v⟩` over `L` gives one with as many terms over `K`,
then the rank exponent of `K` is at most that of `L`. -/
theorem rankExponent_le_of_rank {K L : Type*} [CommSemiring K] [Nontrivial K] [CommSemiring L]
    (h : ∀ v r : ℕ, Rank r (mm v v v : Tensor L _ _ _) → Rank r (mm v v v : Tensor K _ _ _)) :
    rankExponent K ≤ rankExponent L :=
  csInf_le_csInf ⟨2, fun _ hτ => two_le_of_mem_rankExponent_set hτ⟩ (rankExponent_set_nonempty L)
    fun _ ⟨v, r, hv, hr, hrτ⟩ => ⟨v, r, hv, h v r hr, hrτ⟩

end Cslib.Circuits.Arithmetic.MatrixMultiplication
