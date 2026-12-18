/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.LinearReduction
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.FineGrained.CircuitCounting
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr

/-!
# The algorithmic method for linear-size circuits

If every language in `NTIME (2 ^ n)` has a `LinearReduction`, then some language in `E ^ NP` has no
circuits of size `C * n + C`, for any `C`: one language, chosen before `C`. The proof is Williams's
witness-circuit argument ([Williams2010], proof of Theorem 6.1, printed pp. 20–21, with Lemma 3.2
and Theorem 3.2): a nondeterministic machine guesses a circuit for the witness language, builds the
violated-clause circuit (`AlgorithmsToLowerBounds.smallWitnessLanguage_mem_NTIME_of_polyTime`) and
decides its unsatisfiability with the subexponential circuit-satisfiability algorithm of
`CircuitCounting.decidableInSubexpTime_CircuitSAT_size`. This puts a language of `NTIME (2 ^ n)`
into `NTIME (2 ^ n / (n + 1) ^ k)`, against the fine hierarchy
(`Cslib.Complexity.exists_NTIME_two_pow_div_pow_ssubset`).

The reduction's clause addresses have linearly many bits, not `n + O(log n)`: this is enough here
because the satisfiability algorithm saves `2 ^ (δ * size)` for **every** `δ > 0`, so `δ` is chosen
after the size constant. A single polynomial saving would not suffice
(see the scope note in `Cslib.Complexity.AlgorithmsToLowerBounds`).

**This is a step, not the cited result.** The theorems assume a `LinearReduction` for every
language in `NTIME (2 ^ n)`, which is the construction a faithful proof must supply. The reduction
itself is built from the succinct tableau in `AlgorithmsToLowerBounds.nonempty_linearReduction`,
which gives the hypothesis-free `Cslib.Complexity.exists_mem_ENP_forall_not_mem_SIZE_linear`
([#1539](https://github.com/cslib-community/cslib-frontier/issues/1539), Corollary C.1).

## Main results

* `Cslib.Complexity.AlgorithmsToLowerBounds.LinearReduction.witnessLanguage_not_mem_SIZE`: for one
  reduction of a language outside `NTIME (2 ^ n / (n + 1) ^ k)`, its witness language is not in
  `SIZE (C * n + C)`, for every `C`.
* `Cslib.Complexity.AlgorithmsToLowerBounds.exists_mem_ENP_forall_not_mem_SIZE_of_linearReduction`:
  with a `LinearReduction` for every `H ∈ NTIME (2 ^ n)`, one language in `E ^ NP` is outside
  `SIZE (C * n + C)` for every `C`.

## References

* [R. Williams, *Improving Exhaustive Search Implies Superpolynomial Lower Bounds*][Williams2010],
  author's May 4, 2010 version.
-/

public section

namespace Cslib.Complexity.AlgorithmsToLowerBounds

open Cslib Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
  Cslib.Logic.PL Filter

/-- **A total decider with time in the number of gates.** For every `δ > 0` one machine decides
`CircuitSAT` on every circuit, within time `c * (2 ^ (δ * size) * (|enc| + 1) ^ e) + c`. -/
private theorem exists_totalDecider {δ : ℝ} (hδ : 0 < δ) :
    ∃ (sat : (Σ n, Circuit signature n 1) → Bool) (TS SS : (Σ n, Circuit signature n 1) → ℕ)
      (c e : ℕ), ComputableInOWithOutput sat (Boolean.encCircuit 1) encBool TS SS ∧
      (∀ x, sat x = true ↔ x ∈ CircuitSAT) ∧
      ∀ x, (TS x : ℝ) ≤
        c * (2 ^ (δ * (x.2.size : ℝ)) * (((Boolean.encCircuit 1 x).length : ℝ) + 1) ^ e) + c := by
  obtain ⟨e, h⟩ := CircuitCounting.decidableInSubexpTime_CircuitSAT_size δ hδ
  obtain ⟨g, t, c, hg, hA, ht⟩ := h.exists_computableInO
  exact ⟨g, t, t, c, e, hg, fun x => (hA x).symm, ht⟩


namespace LinearReduction

/-- Hardwiring the instance into a small circuit for the canonical witness slice
gives a satisfying assignment within the guessed gate budget. Each of the two
hardwired Boolean values costs one gate. -/
theorem smallWitnessLanguage_eq_of_slice_complexity_le {H : Set (List Bool)}
    (R : LinearReduction H) {s : List Bool → ℕ}
    (hsize : ∀ x ∈ H, complexity interpretation
      (single (R.witnessLanguage.slice ((delimit x).length + R.variableBits x))) + 2 ≤ s x) :
    smallWitnessLanguage R.decoder s = H := by
  ext x
  constructor
  · rintro ⟨W, -, hW⟩
    exact (R.mem_iff x).2 ⟨_, hW⟩
  · intro hx
    obtain ⟨Cf, hCf, heq⟩ := exists_computes_size_eq_complexity
      (I := interpretation)
      (f := single (R.witnessLanguage.slice ((delimit x).length + R.variableBits x)))
    refine ⟨prefixCircuit (delimit x) Cf, ?_, ?_⟩
    · simpa only [size_prefixCircuit, heq, Nat.add_comm] using hsize x hx
    · have hsat := SAT.eval_witnessBit (R.expand_mem_SAT hx)
      rw [R.expand_eq_relabel, CNF.eval_relabel] at hsat
      rw [← R.expand_eq_relabel] at hsat
      have hW : (fun y => (prefixCircuit (delimit x) Cf).eval interpretation y 0) =
          (fun v => SAT.witnessBit (R.expand x, v)) ∘ (Fin.val ∘ Cslib.BitString.equivFin _) := by
        funext y
        exact R.eval_prefixCircuit_witnessLanguage x Cf hCf y
      rw [hW]
      exact hsat

/-- **A step of the algorithmic method, for one reduction and one constant.** Let `R` be a
`LinearReduction` of a language `H` that is not in `NTIME (2 ^ n / (n + 1) ^ k)`. Then the witness
language of `R` has no circuits of size `C * n + C`, for every `C`. Only the constants `A`, `s` and
the exponent of the SAT algorithm depend on `C`; `H`, `k` and `R` are fixed first, so the witness
language is one language for all `C` (`exists_mem_ENP_forall_not_mem_SIZE_of_linearReduction`). -/
theorem witnessLanguage_not_mem_SIZE {H : Set (List Bool)} (R : LinearReduction H) {k : ℕ}
    (hHnot : H ∉ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ k)) (C : ℕ) :
    (R.witnessLanguage : Language Bool) ∉ SIZE (fun n => C * n + C) := by
  intro hwit
  apply hHnot
  -- the constants
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 10 * (R.lin + 1) * (C + 1) + 20 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by omega
  -- the gate budget of the guessed circuit
  obtain ⟨s, hs_def⟩ : ∃ s : List Bool → ℕ, ∀ x, s x =
      C * (2 * x.length + 1 + R.variableBits x) + C + 2 := ⟨_, fun _ => rfl⟩
  have hs : ComputableInPolyTime s encBits encUnary := by
    have hvb := R.variableBits_polyTime
    have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary := by
      fun_prop
    have hfun : s = fun x : List Bool =>
        C * (2 * x.length + 1 + R.variableBits x) + C + 2 :=
      funext hs_def
    rw [hfun]
    fun_prop
  have hHeq := R.smallWitnessLanguage_eq_of_slice_complexity_le (s := s) fun x _ => by
    rw [hs_def, ← length_delimit]
    exact Nat.add_le_add_right (hwit _) 2
  -- the size of the query circuits
  have hsize_query : ∀ x : List Bool, (R.decoder x).size + 3 * s x + 17 ≤ A * x.length + A := by
    intro x
    have h1 := R.size_decoder_le x
    have h2 := R.variableBits_le x
    have h3 : C * R.variableBits x ≤ C * (R.lin * x.length + R.lin) :=
      Nat.mul_le_mul_left C h2
    rw [hs_def, hA]
    nlinarith [Nat.zero_le (C * R.lin * x.length), Nat.zero_le (C * x.length),
      Nat.zero_le (R.lin * x.length), Nat.zero_le (C * R.lin), Nat.zero_le x.length,
      Nat.zero_le C, Nat.zero_le R.lin]
  -- the SAT algorithm, with the exponent chosen after the size constant
  have hδ : (0 : ℝ) < 1 / (4 * (A : ℝ)) := by
    have : (1 : ℝ) ≤ A := by exact_mod_cast hA1
    positivity
  obtain ⟨sat, TS, SS, c0, e, hsatO, hspec, hTS⟩ := exists_totalDecider hδ
  -- the time bound
  obtain ⟨Benc, hBenc, hlenBound⟩ := exists_polynomiallyBounded_length_encCircuit 1
    (q := fun n => R.lin * n + R.lin) (g := fun n => A * n + A) (by fun_prop) (by fun_prop)
  obtain ⟨t, ht_def⟩ : ∃ t : ℕ → ℕ, ∀ n,
      t n = c0 * (2 ^ ((n + 1) / 4 + 1) * (Benc n + 1) ^ e) + c0 := ⟨_, fun _ => rfl⟩
  have ht : ∀ x (c : Σ n, Circuit signature n 1), c.1 = R.addressBits x →
      c.2.size ≤ (R.decoder x).size + 3 * s x + 17 → TS c ≤ t (encBits x).length := by
    intro x c hc1 hcs
    simp only [encBits_apply]
    set n := x.length with hn
    have hq : c.1 ≤ R.lin * n + R.lin := hc1 ▸ R.addressBits_le x
    have hsz := hcs.trans (hsize_query x)
    have hlen := hlenBound n c hq hsz
    have h1 := hTS c
    have hexp : (1 / (4 * (A : ℝ))) * (c.2.size : ℝ) ≤ ((((n + 1) / 4 + 1 : ℕ)) : ℝ) := by
      have hszr : (c.2.size : ℝ) ≤ (A : ℝ) * ((n : ℝ) + 1) := by cast_linarith
      have hA0 : (0 : ℝ) < 4 * (A : ℝ) := by cast_linarith
      calc (1 / (4 * (A : ℝ))) * (c.2.size : ℝ)
          ≤ (1 / (4 * (A : ℝ))) * ((A : ℝ) * ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hszr (by positivity)
        _ = ((n : ℝ) + 1) / 4 := by field_simp
        _ ≤ ((((n + 1) / 4 + 1 : ℕ)) : ℝ) := by
            cast_linarith [show n + 1 ≤ 4 * ((n + 1) / 4) + 3 by omega]
    have hpow : (2 : ℝ) ^ ((1 / (4 * (A : ℝ))) * (c.2.size : ℝ)) ≤ (2 : ℝ) ^ ((n + 1) / 4 + 1) := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      rwa [Real.rpow_natCast] at this
    have hlenr : ((encCircuit 1 c).length : ℝ) + 1 ≤ (Benc n : ℝ) + 1 := by cast_linarith
    have hc0 : (0 : ℝ) ≤ c0 := Nat.cast_nonneg _
    have h2 : (TS c : ℝ) ≤ (c0 : ℝ) * ((2 : ℝ) ^ ((n + 1) / 4 + 1) * ((Benc n : ℝ) + 1) ^ e) + c0 :=
      h1.trans (by gcongr)
    rw [ht_def]
    exact_mod_cast h2
  have hq := R.addressBits_polyTime
  have hr := R.variableBits_polyTime
  obtain ⟨p, hp, hNTIME⟩ := AlgorithmsToLowerBounds.smallWitnessLanguage_mem_NTIME_of_polyTime
    (D := R.decoder) (s := s) (enc := encBits) (t := t) (sat := sat) (TS := TS) (SS := SS)
    hq hr hs R.decoder_polyTime hsatO hspec ht
  rw [hHeq] at hNTIME
  refine NTIME_mono_of_eventually_le ?_ hNTIME
  have henv := PolynomiallyBounded.eventually_add_two_pow_half_mul_le_div_pow
    (p := fun n => p n + c0) (q := fun n => c0 * (Benc n + 1) ^ e) (by fun_prop) (by fun_prop) k
  filter_upwards [henv, eventually_ge_atTop 5] with n hn hlarge
  rw [ht_def]
  apply le_trans _ hn
  have hpow : 2 ^ ((n + 1) / 4 + 1) ≤ 2 ^ (n / 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.mul_assoc, Nat.mul_left_comm,
    Nat.mul_comm] using Nat.add_le_add_left (Nat.mul_le_mul_left (c0 * (Benc n + 1) ^ e) hpow)
      (p n + c0)

end LinearReduction

/-- **A step, not the cited result: `E ^ NP ⊄ SIZE (O (n))` given linear-size reductions.** If every
language in `NTIME (2 ^ n)` has a `LinearReduction`, then one language in `E ^ NP` has, for every
`C`, no circuits of size `C * n + C`: it is the witness language of a reduction of a language
outside `NTIME (2 ^ n / (n + 1) ^ k)`, fixed before `C`. The reductions are constructed from the
succinct tableau in `AlgorithmsToLowerBounds.nonempty_linearReduction`, which removes the
hypothesis: `Cslib.Complexity.exists_mem_ENP_forall_not_mem_SIZE_linear`
([#1539](https://github.com/cslib-community/cslib-frontier/issues/1539), Corollary C.1). -/
theorem exists_mem_ENP_forall_not_mem_SIZE_of_linearReduction
    (hred : ∀ H ∈ NTIME encBits (fun n => 2 ^ n), Nonempty (LinearReduction H)) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
      ∀ C : ℕ, L ∉ SIZE (fun n => C * n + C) := by
  obtain ⟨k, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH, hHnot⟩ := Set.exists_of_ssubset hss
  obtain ⟨R⟩ := hred H hH
  exact ⟨R.witnessLanguage, R.witnessLanguage_mem_ENP,
    fun C => R.witnessLanguage_not_mem_SIZE hHnot C⟩

end Cslib.Complexity.AlgorithmsToLowerBounds
