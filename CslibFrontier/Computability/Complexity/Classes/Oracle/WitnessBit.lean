/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Complexity.Classes.Oracle.SelfReduction
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.PH.Kannan
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.SuccPow
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Witness bits in `E ^ NP`

The witness bit of a formula `φ` and a variable `v` (`Cslib.Complexity.SAT.witnessBit`) is the
value that the self-reduction of `φ` against the oracle `encCNF '' SAT` fixes for `v`, read as
`Cslib.Complexity.SAT.verifier` reads its certificate. It is polynomial time relative to that oracle
(`Cslib.Complexity.SAT.computableInPolyTimeWithOracle_witnessBit`), and when `φ` is satisfiable the
witness bits form a satisfying assignment of `φ` (`Cslib.Complexity.SAT.eval_witnessBit`).

After a preparation of the formula and the variable within time `O(2 ^ (d * n))`, the witness bits
of a family of formulas of size `2 ^ O(n)` form a problem in `E ^ NP`
(`Cslib.Complexity.preimage_witnessBit_mem_ENP`), by
`Cslib.Complexity.preimage_mem_EWithOracle`. This is the witness language in the folklore
lemma that circuits for `E ^ NP` give witness circuits for `NTIME (2 ^ n)`
[Williams, Lemma 3.2][Williams2010]. There the witness is the lexicographically smallest one,
found by binary search with `NP` queries; here it is the assignment found by the self-reduction.
Any witness that is canonical and computable with an `NP` oracle serves that argument.

## Main definitions

* `Cslib.Complexity.SAT.witnessBit`: the value the self-reduction fixes for a variable.

## Main results

* `Cslib.Complexity.SAT.computableInPolyTimeWithOracle_witnessBit`: the witness bit is in
  polynomial time relative to `encCNF '' SAT`.
* `Cslib.Complexity.SAT.eval_witnessBit`: the witness bits satisfy every satisfiable formula.
* `Cslib.Complexity.preimage_witnessBit_mem_ENP`: witness bits of exponentially prepared formulas
  form a problem in `E ^ NP`.
* `Cslib.Complexity.preimage_witnessBit_mem_ENP_of_computableInO_pad`: the same for formulas
  prepared on exponentially padded inputs.

## References

* [R. Williams, *Improving exhaustive search implies superpolynomial lower bounds*][Williams2010]
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

namespace SAT

open Classical in
/-- **The witness bit** of a formula `φ` and a variable `v`: the value that the self-reduction of
`φ` against the oracle `encCNF '' SAT` fixes for `v`, read at the first occurrence of `v` as
`Cslib.Complexity.SAT.verifier` reads its certificate. -/
noncomputable def witnessBit (p : CNF ℕ × ℕ) : Bool :=
  assignment p.1 (search (fun ψ => decide (encCNF ψ ∈ encCNF '' SAT)) p.1) p.2

/-- **The witness bits satisfy every satisfiable formula.** -/
theorem eval_witnessBit {φ : CNF ℕ} (hφ : φ ∈ SAT) : φ.eval (fun v => witnessBit (φ, v)) = true :=
  (verifier_search_image φ).mpr hφ

open Classical in
/-- **The witness bit is polynomial time relative to `encCNF '' SAT`**: run the self-reduction,
asking the oracle, and read the bit of the variable. -/
theorem computableInPolyTimeWithOracle_witnessBit :
    ComputableInPolyTimeWithOracle (encCNF '' SAT) witnessBit (encProd encCNF encNat) encBool := by
  have _ := computableInPolyTime_assignment
  exact ((computableInPolyTimeWithOracle_search (encCNF '' SAT)).preprocess
    (ComputableInPolyTime.fst encCNF encNat)).map_with
      (g := fun p w => assignment p.1 w p.2) (by polytime)

end SAT

/-- **Witness bits of exponentially prepared formulas are in `E ^ NP`.** If `prepare` computes a
formula and a variable from an instance within time `O(2 ^ (d * n))`, then the instances whose
prepared variable has witness bit `true` form a problem in `E ^ NP`: prepare, then run the
self-reduction against the oracle `encCNF '' SAT`, which is in `NP`. -/
theorem preimage_witnessBit_mem_ENP {α : Type} {enc : α ↪ List Bool} {prepare : α → CNF ℕ × ℕ}
    {S : α → ℕ} {d : ℕ}
    (hprepare : ComputableInOWithOutput prepare enc (encProd encCNF encNat)
      (fun a => 2 ^ (d * (enc a).length)) S) :
    {a | SAT.witnessBit (prepare a) = true} ∈ ENP enc :=
  mem_ENP.mpr ⟨encCNF '' SAT, image_SAT_mem_NP,
    preimage_mem_EWithOracle (M := {p | SAT.witnessBit p = true})
      ⟨SAT.witnessBit, SAT.computableInPolyTimeWithOracle_witnessBit, fun _ => Iff.rfl⟩
      hprepare⟩

/-- **Witness bits of formulas prepared on padded inputs are in `E ^ NP`.** Suppose `prepare`
computes a formula and a variable from an instance `x` of length `n` within time
`C * 2 ^ (D * ν x) * (n + 1) ^ D`, where `ν x ≤ a * n + b`. This is the time bound that
`Turing.MultiTapeTM.ComputableInPolyTime.exists_computableInO_pad` gives for a polynomial-time
computation on inputs padded by `2 ^ ν x`. Then the instances whose prepared variable has witness
bit `true` form a problem in `E ^ NP`. -/
theorem preimage_witnessBit_mem_ENP_of_computableInO_pad {α : Type} {enc : α ↪ List Bool}
    {prepare : α → CNF ℕ × ℕ} {ν S : α → ℕ} {a b C D : ℕ}
    (hν : ∀ x, ν x ≤ a * (enc x).length + b)
    (hpad : ComputableInOWithOutput prepare enc (encProd encCNF encNat)
      (fun x => C * 2 ^ (D * ν x) * ((enc x).length + 1) ^ D) S) :
    {x | SAT.witnessBit (prepare x) = true} ∈ ENP enc := by
  have hT (x : α) : C * 2 ^ (D * ν x) * ((enc x).length + 1) ^ D ≤
      C * 2 ^ (D * b) * (2 ^ (D * (a + 1) * (enc x).length) + 1) := by
    set n := (enc x).length
    have h1 : 2 ^ (D * ν x) ≤ 2 ^ (D * b) * 2 ^ (D * a * n) := by
      rw [← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have := Nat.mul_le_mul_left D (hν x)
      linarith
    have h2 : 2 ^ (D * a * n) * 2 ^ (D * n) = 2 ^ (D * (a + 1) * n) := by
      rw [← pow_add]
      congr 1
      ring
    calc C * 2 ^ (D * ν x) * (n + 1) ^ D
        ≤ C * (2 ^ (D * b) * 2 ^ (D * a * n)) * 2 ^ (D * n) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (Nat.succ_pow_le_two_pow_mul n D)
      _ = C * 2 ^ (D * b) * 2 ^ (D * (a + 1) * n) := by rw [← h2]; ring
      _ ≤ C * 2 ^ (D * b) * (2 ^ (D * (a + 1) * n) + 1) := by gcongr; omega
  exact preimage_witnessBit_mem_ENP (d := D * (a + 1)) (hpad.mono_time _ hT)

end Cslib.Complexity
