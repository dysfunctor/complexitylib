/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayVerdict
import CslibFrontier.Tactic.PolyTime

/-!
# Padding exponential time into polynomial time

A problem decidable in exponential time is decidable in polynomial time on instances padded to
exponential length, by the padding technique of
[Arora and Barak, Section 2.6.2, web draft 2007-01-08][AroraBarak07]: if a deterministic machine
decides `A` within `c₁ * 2 ^ (n ^ k) + c₂` steps, then the machine that runs it for as many steps
as its input is long is a polynomial-time machine, and on `delimit (enc a) ++ u` with
`2 ^ f n ≤ |u|` it agrees with the decider of `A` on `a`, for `f n = n ^ k + c₁ + c₂`. This is the
deterministic analogue of `Cslib.Complexity.exists_mem_NP_delimit_append_mem_iff_of_mem_NTIME` for
`NTIME` in `CslibFrontier.Computability.Complexity.Classes.Padding`.

## Main results

* `Cslib.Complexity.exists_mem_P_delimit_append_mem_iff_of_mem_EXP`: every problem in `EXP` is
  decided on exponentially padded instances by a problem in `P`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, 2007 web draft][AroraBarak07]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {enc : α ↪ List Bool}

/-- `c₁ * 2 ^ m + c₂` is at most `2 ^ (m + c₁ + c₂)`. -/
private theorem mul_two_pow_add_le (c₁ c₂ m : ℕ) : c₁ * 2 ^ m + c₂ ≤ 2 ^ (m + c₁ + c₂) := by
  have h₁ : c₁ + c₂ < 2 ^ (c₁ + c₂) := Nat.lt_two_pow_self
  have h₂ : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  calc c₁ * 2 ^ m + c₂ ≤ (c₁ + c₂) * 2 ^ m := by nlinarith
    _ ≤ 2 ^ (c₁ + c₂) * 2 ^ m := Nat.mul_le_mul_right _ h₁.le
    _ = 2 ^ (m + c₁ + c₂) := by rw [← pow_add]; congr 1; omega

/-- **Padding into `P`.** A problem `A ∈ EXP enc` is decided on padded instances by a problem
`B ∈ P`: for some `f` computable in unary in polynomial time, the word `delimit (enc a) ++ u` is
in `B` exactly when `a ∈ A`, for every padding `u` of length at least `2 ^ f |enc a|`. The
problem `B` consists of the words `z` such that the decider of `A` accepts `undelimit z` within
`|z|` steps. -/
theorem exists_mem_P_delimit_append_mem_iff_of_mem_EXP {A : Set α} (hA : A ∈ EXP enc) :
    ∃ B ∈ P encBits, ∃ f : ℕ → ℕ, ComputableInPolyTime f encUnary encUnary ∧
      ∀ (a : α) (u : List Bool), 2 ^ f (enc a).length ≤ u.length →
        (delimit (enc a) ++ u ∈ B ↔ a ∈ A) := by
  obtain ⟨k, c₁, c₂, hdec⟩ := mem_EXP_iff.mp hA
  obtain ⟨g, ⟨k', State, hfin, tm, htm⟩, hg⟩ := decidableInTimeAndSpace_iff.mp hdec
  -- the clocked run: `tm` on `undelimit z`, for `|z|` steps
  let Ψ : List Bool → Bool := fun z =>
    decide ((MultiTapePTM.ofDeterministic tm).runClosedCoins (List.replicate z.length true)
      (undelimit z) = [true])
  have hrun : ComputableInPolyTime Ψ encBits encBool := by polytime [Ψ]
  refine ⟨{z | Ψ z = true}, ⟨Ψ, hrun, fun _ => Iff.rfl⟩, fun n => n ^ k + c₁ + c₂,
    by fun_prop, fun a u hu => ?_⟩
  have hle : c₁ * 2 ^ (enc a).length ^ k + c₂ ≤ (delimit (enc a) ++ u).length :=
    (mul_two_pow_add_le c₁ c₂ _).trans (hu.trans (by simp))
  -- the clocked run on the padded instance is the answer of the decider
  have hrun' : (MultiTapePTM.ofDeterministic tm).runClosedCoins
      (List.replicate (delimit (enc a) ++ u).length true) (undelimit (delimit (enc a) ++ u)) =
        [g a] := by
    rw [MultiTapePTM.runClosedCoins_ofDeterministic, List.length_replicate,
      undelimit_delimit_append]
    simpa only [encBool_apply] using ((htm a).runFrom_of_le hle).2
  change Ψ (delimit (enc a) ++ u) = true ↔ a ∈ A
  simp only [Ψ, decide_eq_true_eq]
  rw [hrun', hg a]
  simp

end Cslib.Complexity
