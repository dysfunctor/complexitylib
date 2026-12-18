/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Computability.Circuit.Boolean.ACC0
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CNFCheck
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.ACC0.EvalTable

/-!
# Tests for `ACC⁰`, CNF violation checks, fan-in normalization, and `evalTable`
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.ACC0

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-! ### Concrete gate evaluations -/

example : modGate 0 3 ![false, true, false] = true := by decide
example : modGate 0 3 ![false, false, false] = false := by decide
example : modGate 1 3 ![true, true, true] = false := by decide
example : modGate 2 3 ![true, false, true] = false := by decide
example : modGate 2 3 ![true, true, true] = true := by decide
example : modGate 6 4 ![true, true, true, false] = true := by decide

-- Non-vacuity of `SIZEMod`: for every modulus `q`, every `c ≥ 1`, and every degree `k`,
-- `Language.ofSlices (modGate q)` belongs to `SIZEMod q (fun n => c * (n + 1) ^ k)`.
theorem modGate_mem_SIZEMod (q : ℕ) {c : ℕ} (hc : 1 ≤ c) (k : ℕ) :
    Language.ofSlices (modGate q) ∈ SIZEMod q fun n => c * (n + 1) ^ k := by
  intro n
  refine ⟨Circuit.oneGate (σ := Unbounded.extSignature) (.gate n) id, ?_, ?_⟩
  · intro x
    funext j
    rw [Language.slice_ofSlices]
    rfl
  · rw [Circuit.size_oneGate]
    exact Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (Nat.succ_ne_zero n)))

/-! ### Symmetric functions with fan-in two -/

-- The fan-in-two circuit for "the weight is 2 modulo 3" on five bits, evaluated through its
-- public specification, with its size and depth bounds at `k = 5`.
example : (symmetricDeMorganCircuit 5 fun c => c % 3 == 2).eval Boolean.interpretation
    ![true, false, false, false, true] 0 = true := by
  rw [computes_symmetricDeMorganCircuit]
  decide
example : (symmetricDeMorganCircuit 5 fun c => c % 3 == 2).eval Boolean.interpretation
    ![true, false, true, true, true] 0 = false := by
  rw [computes_symmetricDeMorganCircuit]
  decide
example : (symmetricDeMorganCircuit 5 fun c => c % 3 == 2).size ≤ 2520 ∧
    (symmetricDeMorganCircuit 5 fun c => c % 3 == 2).depth ≤ 65 :=
  ⟨size_symmetricDeMorganCircuit_le 5 _,
    (depth_symmetricDeMorganCircuit_le 5 _).trans (by decide)⟩

example : ∃ L : Language Bool, (L : Set (List Bool)) ∈ SigmaP 2 encBits ∧
    (∀ c, L ∉ SIZEMod 6 fun n => c * (n + 1) ^ 3) ∧
    L ≠ Language.ofSlices (modGate 6) := by
  obtain ⟨L, hL₂, hnot⟩ := exists_mem_SigmaP_two_notMem_SIZEMod 6 3
  refine ⟨L, hL₂, hnot, ?_⟩
  rintro rfl
  exact hnot 1 (modGate_mem_SIZEMod 6 (by decide) 3)

example : ∃ L : Language Bool, (L : Set (List Bool)) ∈ P encBits ∧
    L ∉ AC0Mod 3 ∧ L ∉ AC0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨L, hP, hnot3⟩ := exists_mem_P_notMem_AC0Mod (p := 3)
  exact ⟨L, hP, hnot3, fun hAC0 => hnot3 (AC0_subset_AC0Mod 3 hAC0)⟩

/-- Boundary witness: `DepthClass` with `D = Nat.log 2` matches `NC 1` and admits constant-depth
languages at `n = 0, 1` where `Nat.log 2 n = 0`. -/
example : DepthClass Boolean.interpretation (Nat.log 2) = NC 1 ∧
    (⊤ : Language Bool) ∈ DepthClass Unbounded.interpretation (Nat.log 2) :=
  ⟨(polylogDepth_one_eq_depthClass_log Boolean.interpretation).symm,
    (DepthClass.mono_depth (D := fun _ => 0) fun _ => Nat.zero_le _)
      ((DepthClass.eq_add_one Unbounded.interpretation (fun _ => 0)).symm ▸
        ConstDepth.top_mem (Signature.Hom.id _))⟩

end CslibFrontierTests.Computability.Circuit.Boolean.ACC0

end

namespace CslibFrontierTests.Computability.Circuit.Boolean.ACC0.CNFCheck

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded

/-- The clause `x₀ ∨ ¬x₁`: literals `(variable, sign)`. -/
def phi : Cslib.Logic.PL.CNF ℕ := [[(0, true), (1, false)]]

/-- The clause is falsified by `x₀ = false, x₁ = true`, so a violation is reported. -/
example : (cnfCheck 2 phi).eval (extInterpretation (modGate 2)) ![false, true] 0 = true := by
  rw [eval_cnfCheck 2 2 phi (by decide)]
  decide

/-- The clause is satisfied by `x₀ = true`, so no violation is reported. -/
example : (cnfCheck 2 phi).eval (extInterpretation (modGate 3)) ![true, true] 0 = false := by
  rw [eval_cnfCheck 3 2 phi (by decide)]
  decide

/-- Boundary witness: for `Φ = x₅` and `n = 1` the range hypothesis of `eval_cnfCheck` fails
(the literal is dropped by the circuit, which then reports a violation on every input although
`Φ` is satisfiable), while for `n = 6` it holds and the satisfying input is accepted. -/
example : ¬ ∀ c ∈ ([[(5, true)]] : Cslib.Logic.PL.CNF ℕ), ∀ l ∈ c, l.1 < 1 := by decide

example : (cnfCheck 6 [[(5, true)]]).eval (extInterpretation (modGate 2))
    ![false, false, false, false, false, true] 0 = false := by
  rw [eval_cnfCheck 2 6 _ (by decide)]
  decide

end CslibFrontierTests.Computability.Circuit.Boolean.ACC0.CNFCheck

namespace CslibFrontierTests.Computability.Circuit.Boolean.ACC0.CodeLength

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded

/-- The extra gate of `k` arguments reading the single input `k` times. -/
private def repeated (k : ℕ) : Circuit extSignature 1 1 :=
  Circuit.oneGate (σ := extSignature) (ExtOp.gate k) fun _ => 0

/-- Four reads of the input have multiplicity `0` modulo two: the normalized gate reads nothing. -/
example : extSignature.Arity ((modCircuit 2 (repeated 4)).program.lines
    (Fin.cast (size_modCircuit 2 _).symm (Fin.last 0))).op = 0 :=
  (arity_lines_modCircuit_last 2 .empty _ (repeated 4).outputs rfl).trans (by simp)

/-- Five reads have multiplicity `1` modulo two: the normalized gate keeps one live read. -/
example : extSignature.Arity ((modCircuit 2 (repeated 5)).program.lines
    (Fin.cast (size_modCircuit 2 _).symm (Fin.last 0))).op = 1 :=
  (arity_lines_modCircuit_last 2 .empty _ (repeated 5).outputs rfl).trans (by simp)

/-- Normalization keeps the function: four reads of an input bit are an even count, so the output
is false for both inputs. -/
example (x : BitString 1) :
    (modCircuit 2 (repeated 4)).eval (extInterpretation (modGate 2)) x 0 = false := by
  rw [eval_modCircuit]
  cases h : x 0 <;> simp [repeated, modGate, h]

/-- With five reads the normalized circuit outputs the input bit. -/
example (x : BitString 1) :
    (modCircuit 2 (repeated 5)).eval (extInterpretation (modGate 2)) x 0 = x 0 := by
  rw [eval_modCircuit]
  cases h : x 0 <;> simp [repeated, modGate, h]

end CslibFrontierTests.Computability.Circuit.Boolean.ACC0.CodeLength

namespace CslibFrontierTests.Computability.Circuit.Boolean.ACC0.EvalTable

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded

/-- The `AND` of its two inputs: the hardwired prefix bit and the live bit. -/
def andTwo : Circuit extSignature (1 + 1) 1 :=
  Circuit.oneGate (σ := extSignature) (.ac (.and 2)) id

/-- The table of two prefixes. -/
def table : Fin 2 → BitString 1 := ![![true], ![false]]

/-- Prefix `true`: the `AND` returns the live input. -/
example : (evalTable andTwo 2 table).eval (extInterpretation (modGate 2)) ![true] 0 = true ∧
    (evalTable andTwo 2 table).eval (extInterpretation (modGate 2)) ![false] 0 = false := by
  rw [eval_evalTable, eval_evalTable]
  decide +kernel

/-- Prefix `false`: the `AND` is `false` whatever the live input. -/
example : (evalTable andTwo 2 table).eval (extInterpretation (modGate 2)) ![true] 1 = false ∧
    (evalTable andTwo 2 table).eval (extInterpretation (modGate 2)) ![false] 1 = false := by
  rw [eval_evalTable, eval_evalTable]
  decide +kernel

end CslibFrontierTests.Computability.Circuit.Boolean.ACC0.EvalTable
