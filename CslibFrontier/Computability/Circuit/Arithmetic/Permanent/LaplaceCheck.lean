/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.BalancedSum
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.IntPIT
public import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Foundations.Data.Matrix.Permanent
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Checking permanent circuits by Laplace expansion

The permanent of a `(k + 1) × (k + 1)` matrix is determined by the permanents of its `k × k`
minors: expanding along row `0`,
`perm A = ∑ j, A 0 j * perm (A with row 0 and column j deleted)`
(`Matrix.permanent_succ_row_zero`). So a sequence of arithmetic circuits `C 0, …, C m`, where
`C k` has `k * k` inputs and is claimed to compute the permanent of the generic `k × k` matrix, can
be checked without knowing the permanent: `C 0` must compute `1`, and each `C (k + 1)` must agree,
as a polynomial, with the expansion assembled from copies of `C k`. Each condition says that a
circuit built from the candidates computes the zero polynomial, that is, it is an instance of
polynomial identity testing. This is the self-reducibility check of the permanent on which the
argument of [Kabanets and Impagliazzo][KabanetsImpagliazzo2004] rests.

This module builds the check circuits, proves that they vanish exactly on correct chains, and
shows that their codes are computed in polynomial time from the codes of the candidates.

* `laplaceBaseCircuit C` computes `C - 1`.
* `laplaceStepCircuit k C C'` computes
  `C' - ∑ j, X₀ⱼ * C(minor₀ⱼ)`, where `X` is the generic `(k + 1) × (k + 1)` matrix and
  `C(minor₀ⱼ)` is `C` run on the entries of `X` outside row `0` and column `j`. It consists of
  `C'`, one copy of `C` per column and `2 * k + 4` further gates (`size_laplaceStepCircuit`).
* `laplaceCheck C` lists the `m + 1` check circuits of a chain `C 0, …, C m`; all of them compute
  zero if and only if every `C k` computes the generic permanent
  (`forall_polynomial_laplaceCheck_eq_zero_iff`, over any commutative ring, and
  `forall_laplaceCheck_mem_IntPIT_iff` for integer circuits and `IntPIT`).

A machine handles circuits as raw codes. `laplaceBaseCode` and `laplaceStepCode` build the codes of
the check circuits from raw codes; they are total on raw data and agree with the typed
constructions on codes of circuits (`code_laplaceBaseCircuit`, `code_laplaceStepCircuit`). They
are computable in polynomial time for any encoding of the operations, with the dimension `k` in
unary (`computableInPolyTime_laplaceBaseCode`, `computableInPolyTime_laplaceStepCode`). No bound
on the candidates is assumed, so the encoded check is polynomially long in the encoded candidates
whatever their size (`exists_length_encCode_laplaceStepCode_le`).

All results are original library infrastructure; no cited theorem is formalized here.

## Main definitions

* `Cslib.Circuits.Arithmetic.minorIndex`: the variable renaming onto the minor deleting row `0`
  and column `j`.
* `Cslib.Circuits.Arithmetic.subCircuit`, `Cslib.Circuits.Arithmetic.subCode`: shared-input
  circuit difference and its raw code.
* `Cslib.Circuits.Arithmetic.minorCode`: row-`0`, column-`j` minor raw-code wrapper.
* `Cslib.Circuits.Arithmetic.laplaceBaseCircuit`, `Cslib.Circuits.Arithmetic.laplaceStepCircuit`,
  `Cslib.Circuits.Arithmetic.laplaceCheck`: the check circuits.
* `Cslib.Circuits.Arithmetic.laplaceBaseCode`, `Cslib.Circuits.Arithmetic.laplaceStepCode`: their
  raw codes.

## Main results

* `Cslib.Circuits.Arithmetic.minorIndex_finProdFinEquiv`,
  `Cslib.Circuits.Arithmetic.minorIndex_injective`: coordinate action and injectivity of
  `minorIndex`.
* `Cslib.Circuits.Arithmetic.polynomial_subCircuit`, `Cslib.Circuits.Arithmetic.code_subCircuit`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_subCode`: polynomial, code, and polytime laws
  for `subCircuit` / `subCode`.
* `Cslib.Circuits.Arithmetic.code_minorWiring`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_minorCode`: code and polytime compilation for
  `minorCode`.
* `Cslib.Circuits.Arithmetic.size_laplaceBaseCircuit`: the base check adds four gates to `C`.
* `Cslib.Circuits.Arithmetic.polynomial_laplaceStepCircuit`: the polynomial of the step check.
* `Cslib.Circuits.Arithmetic.polynomial_laplaceStepCircuit_eq_zero_iff`: after a correct `C`, the
  step check vanishes exactly when `C'` computes the next permanent.
* `Cslib.Circuits.Arithmetic.laplaceCheck_zero`, `Cslib.Circuits.Arithmetic.laplaceCheck_succ`:
  defining equations for the chain checks at `0` and `k.succ`.
* `Cslib.Circuits.Arithmetic.forall_polynomial_laplaceCheck_eq_zero_iff`: all checks of a chain
  over any commutative ring vanish if and only if the chain computes the permanents.
* `Cslib.Circuits.Arithmetic.forall_laplaceCheck_mem_IntPIT_iff`: the checks of an integer chain
  all lie in `IntPIT` if and only if the chain computes the permanents.
* `Cslib.Circuits.Arithmetic.computableInPolyTime_laplaceStepCode`: the step check code is
  computable in polynomial time.
* `Cslib.Circuits.Arithmetic.exists_length_encCode_laplaceStepCode_le`: its encoding is
  polynomially long.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

universe u

/-! ### The minor of the generic matrix -/

section Minor

variable {R : Type u} [CommSemiring R]

/-- The variable renaming that reads a `k × k` matrix off the minor of a `(k + 1) × (k + 1)` matrix
deleting row `0` and column `j`: variable `(a, b)` of the generic `k × k` matrix goes to variable
`(a + 1, j.succAbove b)` of the generic `(k + 1) × (k + 1)` matrix. -/
def minorIndex (k : ℕ) (j : Fin (k + 1)) (p : Fin (k * k)) : Fin ((k + 1) * (k + 1)) :=
  finProdFinEquiv ((finProdFinEquiv.symm p).1.succ, j.succAbove (finProdFinEquiv.symm p).2)

/-- Renaming the generic `k × k` matrix by `minorIndex k j` gives the minor of the generic
`(k + 1) × (k + 1)` matrix deleting row `0` and column `j`. -/
private theorem map_rename_minorIndex_genericMatrix (k : ℕ) (j : Fin (k + 1)) :
    (genericMatrix R k).map (rename (minorIndex k j)) =
      (genericMatrix R (k + 1)).submatrix Fin.succ j.succAbove := by
  ext a b : 1
  simp [genericMatrix, minorIndex]

/-- Renaming the generic `k × k` permanent by `minorIndex k j` gives the permanent of the minor of
the generic `(k + 1) × (k + 1)` matrix deleting row `0` and column `j`. -/
theorem rename_minorIndex_permanent (k : ℕ) (j : Fin (k + 1)) :
    rename (minorIndex k j) (genericMatrix R k).permanent =
      ((genericMatrix R (k + 1)).submatrix Fin.succ j.succAbove).permanent := by
  rw [← map_rename_minorIndex_genericMatrix, AlgHom.map_permanent]

/-- `minorIndex k j` maps `(a, b)` of the generic `k × k` matrix to `(a.succ, j.succAbove b)` of
the generic `(k + 1) × (k + 1)` matrix. -/
theorem minorIndex_finProdFinEquiv (k : ℕ) (j : Fin (k + 1)) (a b : Fin k) :
    minorIndex k j (finProdFinEquiv (a, b)) = finProdFinEquiv (a.succ, j.succAbove b) := by
  simp [minorIndex]

/-- The minor variable renaming `minorIndex k j` is injective. -/
theorem minorIndex_injective (k : ℕ) (j : Fin (k + 1)) :
    Function.Injective (minorIndex k j) := by
  intro p q hpq
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨a', b'⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [minorIndex_finProdFinEquiv, minorIndex_finProdFinEquiv] at hpq
  have hpair := finProdFinEquiv.injective hpq
  simp only [Prod.mk.injEq] at hpair
  rw [Fin.succ_injective k hpair.1, Fin.succAbove_right_injective hpair.2]

end Minor

/-! ### Differences of circuits -/

section Sub

variable {R : Type u} [CommRing R] {n : ℕ}

private theorem append_zero {U : Type*} (u v : Fin 1 → U) : Fin.append u v 0 = u 0 :=
  Fin.append_left u v 0

private theorem append_one {U : Type*} (u v : Fin 1 → U) : Fin.append u v 1 = v 0 :=
  Fin.append_right u v 0

/-- The difference `A - B` of two single-output arithmetic circuits on shared inputs, computed as
`A + (-1) * B` with three gates. -/
def subCircuit (A B : Circuit (arithSignature R) n 1) : Circuit (arithSignature R) n 1 :=
  (Circuit.oneGate (σ := arithSignature R) ArithOp.add _root_.id).comp
    (A.append ((Circuit.oneGate (σ := arithSignature R) ArithOp.mul _root_.id).comp
      ((Circuit.oneGate (σ := arithSignature R) (ArithOp.const (-1)) Fin.elim0).append B)))

theorem polynomial_subCircuit (A B : Circuit (arithSignature R) n 1) :
    (subCircuit A B).polynomial 0 = A.polynomial 0 - B.polynomial 0 := by
  simp [subCircuit, Circuit.polynomial, append_zero, append_one, sub_eq_add_neg]

private theorem size_subCircuit (A B : Circuit (arithSignature R) n 1) :
    (subCircuit A B).size = A.size + B.size + 3 := by
  simp only [subCircuit, Circuit.size_comp, Circuit.size_append, Circuit.size_oneGate]
  omega

/-- The raw code of `subCircuit`: on `n` shared inputs, the code `a`, then the constant `-1`, the
code `b`, their product and the final sum. -/
def subCode (n : ℕ) (a b : List (ArithOp R × List ℕ) × List ℕ) :
    List (ArithOp R × List ℕ) × List ℕ :=
  Circuit.compCode n ([(ArithOp.add, [0, 1])], [2])
    (Circuit.appendCode n a (Circuit.compCode n ([(ArithOp.mul, [0, 1])], [2])
      (Circuit.appendCode n ([(ArithOp.const (-1), [])], [n]) b)))

theorem code_subCircuit (A B : Circuit (arithSignature R) n 1) :
    (subCircuit A B).code = subCode n A.code B.code := by
  simp only [subCircuit, subCode, Circuit.code_comp, Circuit.code_append, Circuit.code_oneGate]
  rfl

end Sub

/-! ### The check circuits -/

section Circuits

variable {R : Type u} [CommRing R] {n k : ℕ}

/-- The base check `C - 1`. On `0` inputs it computes zero exactly when `C` computes the
permanent of the empty matrix. -/
def laplaceBaseCircuit (C : Circuit (arithSignature R) n 1) : Circuit (arithSignature R) n 1 :=
  subCircuit C (Circuit.oneGate (σ := arithSignature R) (ArithOp.const 1) Fin.elim0)

/-- The base check computes `C - 1`. -/
theorem polynomial_laplaceBaseCircuit (C : Circuit (arithSignature R) n 1) :
    (laplaceBaseCircuit C).polynomial 0 = C.polynomial 0 - 1 := by
  rw [laplaceBaseCircuit, polynomial_subCircuit]
  simp [Circuit.polynomial]

/-- The base check has the gates of `C` and four additional gates. -/
theorem size_laplaceBaseCircuit (C : Circuit (arithSignature R) n 1) :
    (laplaceBaseCircuit C).size = C.size + 4 := by
  rw [laplaceBaseCircuit, size_subCircuit]
  simp

/-- Summand `j` of the Laplace expansion along row `0`: the entry `(0, j)` of the generic
`(k + 1) × (k + 1)` matrix times the circuit `C` run on the minor deleting row `0` and
column `j`. -/
private def laplaceTermCircuit (k : ℕ) (C : Circuit (arithSignature R) (k * k) 1)
    (j : Fin (k + 1)) :
    Circuit (arithSignature R) ((k + 1) * (k + 1)) 1 :=
  (Circuit.oneGate (σ := arithSignature R) ArithOp.mul _root_.id).comp
    ((Circuit.wiring (arithSignature R)
        fun _ : Fin 1 => finProdFinEquiv ((0 : Fin (k + 1)), j)).append
      (C.comp (Circuit.wiring (arithSignature R) (minorIndex k j))))

/-- Summand `j` computes the entry `(0, j)` times the polynomial of `C` renamed to the minor. -/
private theorem polynomial_laplaceTermCircuit (k : ℕ) (C : Circuit (arithSignature R) (k * k) 1)
    (j : Fin (k + 1)) :
    (laplaceTermCircuit k C j).polynomial 0 =
      genericMatrix R (k + 1) 0 j * rename (minorIndex k j) (C.polynomial 0) := by
  have hren : rename (minorIndex k j) (C.polynomial 0) =
      C.eval (arithInterpretationWith R MvPolynomial.C) (fun p => X (minorIndex k j p)) 0 := by
    rw [rename_eq_aeval]
    exact C.aeval_polynomial_mvPolynomial _ 0
  rw [hren]
  simp only [laplaceTermCircuit, Circuit.polynomial, Circuit.eval_comp, Circuit.eval_append,
    Circuit.eval_oneGate, id_eq, arithInterpretationWith_mul, append_zero, append_one]
  rfl

/-- The step check: the candidate `C'` for the `(k + 1) × (k + 1)` permanent minus the Laplace
expansion along row `0` assembled from the candidate `C` for the `k × k` permanent. -/
def laplaceStepCircuit (k : ℕ) (C : Circuit (arithSignature R) (k * k) 1)
    (C' : Circuit (arithSignature R) ((k + 1) * (k + 1)) 1) :
    Circuit (arithSignature R) ((k + 1) * (k + 1)) 1 :=
  subCircuit C' (sumCircuit (List.ofFn (laplaceTermCircuit k C)))

/-- The step check computes the polynomial of `C'` minus the Laplace expansion along row `0`
with the polynomial of `C` at every minor. -/
theorem polynomial_laplaceStepCircuit (k : ℕ) (C : Circuit (arithSignature R) (k * k) 1)
    (C' : Circuit (arithSignature R) ((k + 1) * (k + 1)) 1) :
    (laplaceStepCircuit k C C').polynomial 0 =
      C'.polynomial 0 - ∑ j : Fin (k + 1),
        genericMatrix R (k + 1) 0 j * rename (minorIndex k j) (C.polynomial 0) := by
  rw [laplaceStepCircuit, polynomial_subCircuit, polynomial_sumCircuit, List.map_ofFn,
    List.sum_ofFn]
  simp only [Function.comp_def, polynomial_laplaceTermCircuit]

/-- When `C` computes the `k × k` permanent, the step check computes zero exactly when `C'`
computes the `(k + 1) × (k + 1)` permanent. -/
theorem polynomial_laplaceStepCircuit_eq_zero_iff {C : Circuit (arithSignature R) (k * k) 1}
    (hC : C.polynomial 0 = (genericMatrix R k).permanent)
    (C' : Circuit (arithSignature R) ((k + 1) * (k + 1)) 1) :
    (laplaceStepCircuit k C C').polynomial 0 = 0 ↔
      C'.polynomial 0 = (genericMatrix R (k + 1)).permanent := by
  rw [polynomial_laplaceStepCircuit, hC, sub_eq_zero, Matrix.permanent_succ_row_zero]
  simp only [rename_minorIndex_permanent]

/-- The step check has the gates of `C'`, a copy of `C` for each of the `k + 1` columns, and
`2 * k + 4` further gates. -/
theorem size_laplaceStepCircuit (k : ℕ) (C : Circuit (arithSignature R) (k * k) 1)
    (C' : Circuit (arithSignature R) ((k + 1) * (k + 1)) 1) :
    (laplaceStepCircuit k C C').size = C'.size + (k + 1) * (C.size + 2) + 2 := by
  have hterm (j : Fin (k + 1)) : (laplaceTermCircuit k C j).size = C.size + 1 := by
    simp [laplaceTermCircuit, Circuit.size_comp, Circuit.size_append]
  rw [laplaceStepCircuit, size_subCircuit, size_sumCircuit (by simp), List.map_ofFn]
  simp only [Function.comp_def, hterm, List.ofFn_const, List.sum_replicate, List.length_ofFn,
    smul_eq_mul]
  ring_nf
  omega

/-- The identity-testing instances that check a chain `C 0, …, C m` of candidate permanent
circuits: the base check of `C 0`, and for every `k < m` the step check of `C k` and
`C (k + 1)`. -/
def laplaceCheck {m : ℕ} (C : (k : Fin (m + 1)) → Circuit (arithSignature R) (k * k) 1) :
    (k : Fin (m + 1)) → Circuit (arithSignature R) (k * k) 1
  | ⟨0, h⟩ => laplaceBaseCircuit (C ⟨0, h⟩)
  | ⟨k + 1, h⟩ => laplaceStepCircuit k (C ⟨k, by omega⟩) (C ⟨k + 1, h⟩)

/-- Index `0` of `laplaceCheck C` is the base check of `C 0`. -/
@[simp] theorem laplaceCheck_zero {m : ℕ}
    (C : (k : Fin (m + 1)) → Circuit (arithSignature R) (k * k) 1) :
    laplaceCheck C 0 = laplaceBaseCircuit (C 0) := by
  rfl

/-- Index `k.succ` of `laplaceCheck C` is the step check from `C k.castSucc` to `C k.succ`. -/
@[simp] theorem laplaceCheck_succ {m : ℕ}
    (C : (k : Fin (m + 1)) → Circuit (arithSignature R) (k * k) 1) (k : Fin m) :
    laplaceCheck C k.succ = laplaceStepCircuit k (C k.castSucc) (C k.succ) := by
  rfl

/-- **Laplace check of a permanent chain.** Every check circuit of the chain `C 0, …, C m`
computes the zero polynomial if and only if every `C k` computes the permanent of the generic
`k × k` matrix. -/
theorem forall_polynomial_laplaceCheck_eq_zero_iff {m : ℕ}
    (C : (k : Fin (m + 1)) → Circuit (arithSignature R) (k * k) 1) :
    (∀ k, (laplaceCheck C k).polynomial 0 = 0) ↔
      ∀ k, (C k).polynomial 0 = (genericMatrix R k).permanent := by
  refine ⟨fun h k => ?_, fun h k => ?_⟩
  · obtain ⟨k, hk⟩ := k
    induction k with
    | zero =>
      have h0 := h ⟨0, hk⟩
      rw [laplaceCheck, polynomial_laplaceBaseCircuit, sub_eq_zero] at h0
      rw [h0, Matrix.permanent_isEmpty]
    | succ k ih =>
      exact (polynomial_laplaceStepCircuit_eq_zero_iff (ih (by omega)) _).mp (h ⟨k + 1, hk⟩)
  · match k with
    | ⟨0, hk⟩ =>
      rw [laplaceCheck, polynomial_laplaceBaseCircuit, h, Matrix.permanent_isEmpty, sub_self]
    | ⟨k + 1, hk⟩ =>
      exact (polynomial_laplaceStepCircuit_eq_zero_iff (h ⟨k, by omega⟩) _).mpr (h _)

/-- **Laplace check of an integer permanent chain as identity tests.** All `m + 1` check circuits
of a chain of integer circuits lie in `IntPIT` if and only if every `C k` computes the permanent
of the generic `k × k` matrix. -/
theorem forall_laplaceCheck_mem_IntPIT_iff {m : ℕ}
    (C : (k : Fin (m + 1)) → Circuit (arithSignature ℤ) (k * k) 1) :
    (∀ k : Fin (m + 1),
        (⟨k * k, laplaceCheck C k⟩ : Σ n, Circuit (arithSignature ℤ) n 1) ∈ IntPIT) ↔
      ∀ k, (C k).polynomial 0 = (genericMatrix ℤ k).permanent :=
  forall_polynomial_laplaceCheck_eq_zero_iff C

end Circuits

/-! ### Raw codes of the check circuits -/

section Codes

variable {R : Type u} [CommRing R] {n k : ℕ}

/-- The wire number of `minorIndex k j p` among the `(k + 1) * (k + 1)` inputs. -/
private def minorWire (k j p : ℕ) : ℕ :=
  (if p % k < j then p % k else p % k + 1) + (k + 1) * (p / k + 1)

/-- `minorWire` computes the wire number of `minorIndex`. -/
private theorem val_minorIndex (k : ℕ) (j : Fin (k + 1)) (p : Fin (k * k)) :
    (minorIndex k j p).val = minorWire k j.val p.val := by
  simp only [minorIndex, minorWire, finProdFinEquiv_apply_val, finProdFinEquiv_symm_apply,
    Fin.val_succ, Fin.coe_divNat, Fin.coe_modNat, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

/-- The raw code composing `c` after the `k × k` minor wire routing for row `0` and column `j`. -/
def minorCode (k j : ℕ) (c : List (ArithOp R × List ℕ) × List ℕ) :
    List (ArithOp R × List ℕ) × List ℕ :=
  Circuit.compCode ((k + 1) * (k + 1)) c ([], (List.range (k * k)).map (minorWire k j))

omit [CommRing R] in
/-- The serialized code of restricting `C` to minor `(0, j)` is `minorCode k j C.code`. -/
theorem code_minorWiring (k : ℕ) (j : Fin (k + 1)) (C : Circuit (arithSignature R) (k * k) 1) :
    (C.comp (Circuit.wiring (arithSignature R) (minorIndex k j))).code = minorCode k j C.code := by
  rw [minorCode, Circuit.code_comp,
    Circuit.code_wiring_eq_map (g := minorWire k j) (val_minorIndex k j)]

/-- The raw code of the base check of the raw code `c` on `n` inputs. -/
def laplaceBaseCode (n : ℕ) (c : List (ArithOp R × List ℕ) × List ℕ) :
    List (ArithOp R × List ℕ) × List ℕ :=
  subCode n c ([(ArithOp.const 1, [])], [n])

/-- The serialized code of the base check of `C` is `laplaceBaseCode` of the code of `C`. -/
theorem code_laplaceBaseCircuit (C : Circuit (arithSignature R) n 1) :
    (laplaceBaseCircuit C).code = laplaceBaseCode n C.code := by
  rw [laplaceBaseCircuit, code_subCircuit, Circuit.code_oneGate]
  rfl

/-- The raw code of summand `j` of the Laplace expansion for the raw code `c` of a candidate for
the `k × k` permanent. -/
private def laplaceTermCode (k j : ℕ) (c : List (ArithOp R × List ℕ) × List ℕ) :
    List (ArithOp R × List ℕ) × List ℕ :=
  Circuit.compCode ((k + 1) * (k + 1)) ([(ArithOp.mul, [0, 1])], [2])
    (Circuit.appendCode ((k + 1) * (k + 1)) ([], [j]) (minorCode k j c))

omit [CommRing R] in
/-- The serialized code of summand `j` is `laplaceTermCode` of the code of `C`. -/
private theorem code_laplaceTermCircuit (k : ℕ) (C : Circuit (arithSignature R) (k * k) 1)
    (j : Fin (k + 1)) :
    (laplaceTermCircuit k C j).code = laplaceTermCode k j C.code := by
  rw [laplaceTermCircuit, Circuit.code_comp, Circuit.code_append, Circuit.code_comp,
    Circuit.code_oneGate, Circuit.code_wiring_eq_map (g := minorWire k j) (val_minorIndex k j),
    Circuit.code_wiring]
  simp [laplaceTermCode, minorCode]

/-- The raw code of the step check for the raw codes `c` and `c'` of candidates for the `k × k`
and `(k + 1) × (k + 1)` permanents. The construction is total on raw data; it is the code of the
step check when `c` and `c'` are codes of circuits. -/
def laplaceStepCode (k : ℕ) (c c' : List (ArithOp R × List ℕ) × List ℕ) :
    List (ArithOp R × List ℕ) × List ℕ :=
  subCode ((k + 1) * (k + 1)) c'
    (Circuit.balancedCode ((k + 1) * (k + 1)) ([(ArithOp.add, [0, 1])], [2])
      ([(ArithOp.const 0, [])], [(k + 1) * (k + 1)])
      ((List.range (k + 1)).map fun j => laplaceTermCode k j c))

/-- The serialized code of the step check of `C` and `C'` is `laplaceStepCode` of their codes. -/
theorem code_laplaceStepCircuit (k : ℕ) (C : Circuit (arithSignature R) (k * k) 1)
    (C' : Circuit (arithSignature R) ((k + 1) * (k + 1)) 1) :
    (laplaceStepCircuit k C C').code = laplaceStepCode k C.code C'.code := by
  have hleaves : (List.ofFn (laplaceTermCircuit k C)).map Circuit.code =
      (List.range (k + 1)).map fun j => laplaceTermCode k j C.code :=
    List.ext_getElem (by simp) fun j _ _ => by
      simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range, code_laplaceTermCircuit]
  rw [laplaceStepCircuit, code_subCircuit]
  unfold sumCircuit
  rw [Circuit.code_balanced, hleaves, Circuit.code_oneGate, Circuit.code_oneGate]
  rfl

end Codes

/-! ### Polynomial-time compilation -/

section PolyTime

variable {R : Type} [CommRing R] {encOp : ArithOp R ↪ List Bool} {α : Type} {enc : α ↪ List Bool}

theorem computableInPolyTime_subCode {n : α → ℕ}
    {a b : α → List (ArithOp R × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime n enc encNat)
    (ha : ComputableInPolyTime a enc (Circuit.encCode encOp))
    (hb : ComputableInPolyTime b enc (Circuit.encCode encOp)) :
    ComputableInPolyTime (fun x => subCode (n x) (a x) (b x)) enc (Circuit.encCode encOp) := by
  polytime [subCode]

/-- The base check code is polynomial-time in the binary input count and the encoded code. -/
theorem computableInPolyTime_laplaceBaseCode {n : α → ℕ}
    {c : α → List (ArithOp R × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime n enc encNat)
    (hc : ComputableInPolyTime c enc (Circuit.encCode encOp)) :
    ComputableInPolyTime (fun x => laplaceBaseCode (n x) (c x)) enc (Circuit.encCode encOp) :=
  computableInPolyTime_subCode hn hc (by polytime)

omit [CommRing R] in
attribute [local fun_prop] binary_mod' binary_div' in
/-- The minor-restricted raw code `minorCode` is polynomial-time in the unary dimension `k`, the
binary column `j`, and the encoded code. -/
theorem computableInPolyTime_minorCode {k j : α → ℕ}
    {c : α → List (ArithOp R × List ℕ) × List ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hj : ComputableInPolyTime j enc encNat)
    (hc : ComputableInPolyTime c enc (Circuit.encCode encOp)) :
    ComputableInPolyTime (fun x => minorCode (k x) (j x) (c x))
      enc (Circuit.encCode encOp) := by
  have hkb : ComputableInPolyTime k enc encNat := unary_to_binary.comp hk
  have hwire : ComputableInPolyTime
      (fun p : α × ℕ => minorWire (k p.1) (j p.1) p.2) (encProd enc encNat) encNat := by
    have hk' : ComputableInPolyTime (fun p : α × ℕ => k p.1) (encProd enc encNat) encNat :=
      hkb.comp (fst enc encNat)
    have hj' : ComputableInPolyTime (fun p : α × ℕ => j p.1) (encProd enc encNat) encNat :=
      hj.comp (fst enc encNat)
    polytime [minorWire]
  have hrange : ComputableInPolyTime (fun x => List.range (k x * k x)) enc (encList encNat) := by
    simpa [Function.comp_def] using unary_to_binary.map.comp (range.comp (unary_mul' hk hk))
  have hwires : ComputableInPolyTime
      (fun x => (List.range (k x * k x)).map (minorWire (k x) (j x))) enc (encList encNat) :=
    mapWithInput hrange hwire
  have hn : ComputableInPolyTime (fun x => (k x + 1) * (k x + 1)) enc encNat := by polytime
  polytime [minorCode]

omit [CommRing R] in
/-- The code of a summand is polynomial-time in the unary dimension `k`, the binary column `j`
and the encoded code. -/
private theorem computableInPolyTime_laplaceTermCode {k j : α → ℕ}
    {c : α → List (ArithOp R × List ℕ) × List ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hj : ComputableInPolyTime j enc encNat)
    (hc : ComputableInPolyTime c enc (Circuit.encCode encOp)) :
    ComputableInPolyTime (fun x => laplaceTermCode (k x) (j x) (c x))
      enc (Circuit.encCode encOp) := by
  have hn : ComputableInPolyTime (fun x => (k x + 1) * (k x + 1)) enc encNat := by polytime
  have _ := computableInPolyTime_minorCode hk hj hc
  polytime [laplaceTermCode]

/-- **Polynomial-time compilation of the step check.** The raw code of the step check is
computable in time polynomial in the dimension `k` given in unary and the encoded lengths of the
two candidate codes, for any encoding of the operations. -/
theorem computableInPolyTime_laplaceStepCode {k : α → ℕ}
    {c c' : α → List (ArithOp R × List ℕ) × List ℕ}
    (hk : ComputableInPolyTime k enc encUnary)
    (hc : ComputableInPolyTime c enc (Circuit.encCode encOp))
    (hc' : ComputableInPolyTime c' enc (Circuit.encCode encOp)) :
    ComputableInPolyTime (fun x => laplaceStepCode (k x) (c x) (c' x))
      enc (Circuit.encCode encOp) := by
  have hkb : ComputableInPolyTime k enc encNat := unary_to_binary.comp hk
  have hn : ComputableInPolyTime (fun x => (k x + 1) * (k x + 1)) enc encNat := by polytime
  have hleaves : ComputableInPolyTime
      (fun x => (List.range (k x + 1)).map fun j => laplaceTermCode (k x) j (c x))
      enc (encList (Circuit.encCode encOp)) :=
    mapWithInput (range.comp (unary_succ.comp hk))
      (computableInPolyTime_laplaceTermCode (hk.comp (fst enc encUnary))
        (unary_to_binary.comp (snd enc encUnary)) (hc.comp (fst enc encUnary)))
  have hzero : ComputableInPolyTime
      (fun x => (([(ArithOp.const 0, [])], [(k x + 1) * (k x + 1)]) :
        List (ArithOp R × List ℕ) × List ℕ))
      enc (Circuit.encCode encOp) := by
    polytime
  exact computableInPolyTime_subCode hn hc'
    (Circuit.computableInPolyTime_balancedCode hn (const _) hzero hleaves)

/-- **Encoded length of the step check.** The encoded step check code is polynomially long in the
dimension `k` and the encoded lengths of the two candidate codes, uniformly over all raw codes:
candidate chains of any size are compiled to instances polynomially larger. -/
theorem exists_length_encCode_laplaceStepCode_le (encOp : ArithOp R ↪ List Bool) :
    ∃ c d : ℕ, ∀ (k : ℕ) (a b : List (ArithOp R × List ℕ) × List ℕ),
      (Circuit.encCode encOp (laplaceStepCode k a b)).length ≤
        c * (k + (Circuit.encCode encOp a).length + (Circuit.encCode encOp b).length + 1) ^ d := by
  obtain ⟨c, d, h⟩ := (computableInPolyTime_laplaceStepCode (encOp := encOp)
    (enc := encProd encUnary (encProd (Circuit.encCode encOp) (Circuit.encCode encOp)))
    (k := fun p => p.1) (c := fun p => p.2.1) (c' := fun p => p.2.2)
    (by polytime) (by polytime) (by polytime)).polyBounded_length.exists_le
  refine ⟨c * 3 ^ d, d, fun k a b => (h (k, a, b)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  enc_len

end PolyTime

end Cslib.Circuits.Arithmetic
