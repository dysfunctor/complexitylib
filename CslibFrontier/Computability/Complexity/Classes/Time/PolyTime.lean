/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Complexity.Classes.NP.Nondeterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayVerdict
import CslibFrontier.Computability.Probabilistic.Sampling.Verifier
import CslibFrontier.Foundations.Analysis.ENNRealFraction
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Polynomial-time classes as unions of time classes

Each polynomial-time class of the library is the union of the corresponding parametric time
classes of time `O(n ^ k)`, as in [Arora and Barak, Definition 1.13, Theorem 2.6,
Definition 7.2][AroraBarak09]:

* `Cslib.Complexity.mem_P_iff_exists_mem_DTIME`: `P = ⋃ k, DTIME (n ^ k)`.
* `Cslib.Complexity.mem_NP_iff_exists_mem_NTIME`: `NP = ⋃ k, NTIME (n ^ k)`, through the machine
  characterization `Cslib.Complexity.mem_NP_iff_decidableInPolyTime`.
* `Cslib.Complexity.mem_BPP_iff_exists_mem_BPTIME`: `BPP = ⋃ k, BPTIME (n ^ k)`, where a verifier
  is run on sampled coins by a fair-coin machine compiled with a halting polynomial clock
  (`Cslib.Probability.IsPPTOn.exists_halting_machine`), and a fair-coin machine halting within `T`
  steps is a verifier replaying `T` coins
  (`Turing.MultiTapePTM.computableInPolyTime_decide_runClosedCoins`).

## Main results

* `Cslib.Complexity.mem_P_iff_exists_mem_DTIME`, `Cslib.Complexity.mem_NP_iff_exists_mem_NTIME`,
  `Cslib.Complexity.mem_BPP_iff_exists_mem_BPTIME`: the polynomial classes are unions of time
  classes.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Probability
open scoped ENNReal

variable {α : Type*}

/-- A bound `O(n ^ k)` is polynomially bounded. -/
private theorem polyBounded_linear_pow (enc : α ↪ List Bool) (c₁ c₂ k : ℕ) :
    PolyBounded (fun a => (enc a).length) fun a => c₁ * (enc a).length ^ k + c₂ := by growth_poly

/-- **`P` is the union of the classes `DTIME (n ^ k)`**, the definition of `P` in the classes
proposed upstream [Arora and Barak, Definition 1.13][AroraBarak09]. -/
theorem mem_P_iff_exists_mem_DTIME {α : Type*} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ P enc ↔ ∃ k, A ∈ DTIME enc (· ^ k) := by
  constructor
  · intro hA
    obtain ⟨t, s, ⟨d, hd⟩, -, h⟩ := mem_P_iff_exists_decidableInTimeAndSpace.mp hA
    exact ⟨d, DTIME_mono_of_eventually_le hd (mem_DTIME_of_decidableInTimeAndSpace h)⟩
  · rintro ⟨k, c₁, c₂, h⟩
    exact mem_P_of_decidableInTimeAndSpace (t := fun n => c₁ * n ^ k + c₂)
      (.of_forall_le (c₁ + c₂) k fun n => by
        have h₁ : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
        have h₂ : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos n)
        nlinarith) h

/-- **`NP` is the union of the classes `NTIME (n ^ k)`**, through the characterisation of `NP` by
nondeterministic machines [Arora and Barak, Theorem 2.6][AroraBarak09]. -/
theorem mem_NP_iff_exists_mem_NTIME {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ NP enc ↔ ∃ k, A ∈ NTIME enc (· ^ k) := by
  rw [mem_NP_iff_decidableInPolyTime]
  constructor
  · rintro ⟨t, ht, k, State, hfinite, ntm, hA⟩
    obtain ⟨c, d, hle⟩ := ht.exists_le
    exact ⟨d, c * 2 ^ d, c, k, State, hfinite, ntm,
      hA.mono fun a => (hle a).trans (Nat.mul_add_one_pow_le_two_pow c d _)⟩
  · rintro ⟨d, c₁, c₂, hA⟩
    exact ⟨_, polyBounded_linear_pow enc c₁ c₂ d, hA⟩

/-- The right answer of a bounded-error verifier, on at least two thirds of the random strings. -/
private theorem DecidesWithBoundedError.two_mul_le {α : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool} {A : Set α}
    (h : DecidesWithBoundedError enc p V A) (a : α) :
    2 * 2 ^ p.eval (enc a).length ≤ 3 * (Finset.univ.filter fun r : Fin (p.eval (enc a).length) →
      Bool => V (a, List.ofFn r) = MultiTapeTM.indicator A a).card := by
  by_cases ha : a ∈ A
  · simpa [MultiTapeTM.indicator, ha] using (h a).1 ha
  · simpa [MultiTapeTM.indicator, ha] using (h a).2 ha

/-- **`BPP` is the union of the classes `BPTIME (n ^ k)`** [Arora and Barak, Definition 7.2,
Section 7.1][AroraBarak09]: a polynomial-time verifier run on uniformly sampled random strings is
a fair-coin machine halting within a polynomial clock, and a fair-coin machine halting within the
clock `T` is a verifier replaying random strings of length `T`. -/
theorem mem_BPP_iff_exists_mem_BPTIME {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ BPP enc ↔ ∃ k, A ∈ BPTIME enc (· ^ k) := by
  rw [mem_BPP]
  constructor
  · rintro ⟨p, V, hV, hA⟩
    -- sample a random string and run the verifier on it
    obtain ⟨k, State, hfinite, machine, c, d, heval, hhalt⟩ :=
      (isPPTOn_sampleVerify p hV).exists_halting_machine
    refine ⟨d, c * 2 ^ d, c, k, State, hfinite, machine,
      MultiTapePTM.DecidesWithBoundedErrorInTime.mono (t := fun a => c * ((enc a).length + 1) ^ d)
        (fun a => ⟨hhalt (enc a), ?_⟩) fun a => Nat.mul_add_one_pow_le_two_pow c d _⟩
    rw [← heval a, show [MultiTapeTM.indicator A a] = encBool (MultiTapeTM.indicator A a) from rfl,
      Probability.PMF.map_apply_of_injective _ encBool.injective, ProbComp.eval_map,
      BitString.eval_sampleList, BitString.uniformList_map_apply]
    exact ENNReal.two_div_three_le_natCast_div_two_pow_iff.mpr (hA.two_mul_le a)
  · rintro ⟨d, c₁, c₂, k, State, hfinite, machine, hA⟩
    -- replay the coins
    refine ⟨Polynomial.C c₁ * Polynomial.X ^ d + Polynomial.C c₂,
      fun x => decide (machine.runClosedCoins x.2 (enc x.1) = [true]),
      MultiTapePTM.computableInPolyTime_decide_runClosedCoins machine, fun a => ?_⟩
    have heval : (Polynomial.C c₁ * Polynomial.X ^ d + Polynomial.C c₂).eval (enc a).length =
        c₁ * (enc a).length ^ d + c₂ := by
      simp
    have hprob := (hA a).2
    rw [MultiTapePTM.eval_runClosed_eq_map_coins, BitString.uniformList_map_apply,
      ENNReal.two_div_three_le_natCast_div_two_pow_iff] at hprob
    dsimp only [DecidesWithBoundedError, PromiseProblem.SolvesWithBoundedError, BoundedErrorAt]
    rw [heval]
    constructor
    · intro (ha : a ∈ A)
      simpa [MultiTapeTM.indicator, ha] using hprob
    · intro (ha : a ∉ A)
      refine hprob.trans (Nat.mul_le_mul_left 3 (Finset.card_le_card fun r => ?_))
      simp only [MultiTapeTM.indicator, ha, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_false_iff_not]
      intro hr
      rw [hr]
      decide

end Cslib.Complexity
