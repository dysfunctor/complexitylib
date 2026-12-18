/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MillerRabin
public import CslibFrontier.Languages.Probabilistic.Retry
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Probabilistic.Retry
import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Foundations.Analysis.ENNRealOneSubInvPow
import CslibFrontier.Foundations.NumberTheory.PrimeDensity
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.RealizePPT

/-!
# Random prime and modulus generation

This file implements the random prime generator of [KatzLindell2020], Algorithm 9.34 (locator not
verified), on top of the Miller–Rabin test of `CslibFrontier/Crypto/Computational/MillerRabin.lean`.
On input `n`, given in unary, it draws up to `3 n²` uniform `n`-bit candidates, runs the
Miller–Rabin test with `n` rounds on each, and returns the first candidate that passes, or `none`
when every candidate fails.

The guarantees of [KatzLindell2020], Section 9.2.1 (locator not verified), proved here are:

* the generator returns a number that is not prime with probability at most `3 n² 2⁻ⁿ`: by a
  union bound over the attempts, each of which passes a composite with probability at most `2⁻ⁿ`;
* it returns `none` with probability at most `ρ ^ (3 n²)`, where `ρ` is the probability that a
  uniform `n`-bit candidate is not prime, since a prime candidate always passes;
* for `n > 1`, `ρ ≤ 1 - 1 / (3 n)` by the density of the `n`-bit primes ([KatzLindell2020],
  Theorem 9.32, locator not verified, in
  `CslibFrontier/Foundations/NumberTheory/PrimeDensity.lean`), so the generator returns `none`
  with probability at most `2⁻ⁿ`;
* every output is an `n`-bit number, and all `n`-bit primes are returned with the same
  probability, so conditioned on returning a prime the output is a uniform `n`-bit prime;
* the generator is a strict PPT program in `n`.

Two independent runs of the generator, multiplied, give the modulus generator `GenModulus` that
[KatzLindell2020], Section 9.2.3 (locator not verified), suggests: it returns `(p q, p, q)` for
`n`-bit primes `p` and `q` except with probability at most `2 ρ ^ (3 n²) + 6 n² 2⁻ⁿ`, hence at
most `(6 n² + 2) 2⁻ⁿ`, and it is a strict PPT program in `n`.

## Main definitions

* `Cslib.Crypto.primeCandidate`: a uniform `n`-bit number.
* `Cslib.Crypto.primeAttempt`: a candidate together with the verdict of the test on it.
* `Cslib.Crypto.randomPrime`: the generator of Algorithm 9.34.
* `Cslib.Crypto.genModulus`: the modulus generator of Section 9.2.3.

## Main results

* `Cslib.Crypto.eval_primeCandidate_apply`: candidates are uniform over the `n`-bit numbers.
* `Cslib.Crypto.toOuterMeasure_randomPrime_not_prime_le`: the generator returns a number that is
  not prime with probability at most `3 n² 2⁻ⁿ`.
* `Cslib.Crypto.eval_randomPrime_none_le`: the generator fails with probability at most
  `ρ ^ (3 n²)`.
* `Cslib.Crypto.inv_three_mul_le_toOuterMeasure_primeCandidate_prime`: for `n > 1`, a candidate is
  prime with probability at least `1 / (3 n)`.
* `Cslib.Crypto.eval_randomPrime_none_le_inv_two_pow`: for `n > 1`, the generator fails with
  probability at most `2⁻ⁿ`.
* `Cslib.Crypto.mem_support_randomPrime`: every output is an `n`-bit number.
* `Cslib.Crypto.eval_randomPrime_some_eq`: all `n`-bit primes are equally likely outputs.
* `Cslib.Crypto.isPPTOn_randomPrime`: the generator is a strict PPT program in `n`.
* `Cslib.Crypto.toOuterMeasure_genModulus_invalid_le`: the modulus generator returns `(p q, p, q)`
  for `n`-bit primes `p` and `q` except with probability at most `2 ρ ^ (3 n²) + 6 n² 2⁻ⁿ`.
* `Cslib.Crypto.toOuterMeasure_genModulus_invalid_le_inv_two_pow`: this probability is at most
  `(6 n² + 2) 2⁻ⁿ`.
* `Cslib.Crypto.isPPTOn_genModulus`: the modulus generator is a strict PPT program in `n`.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 9.2 (locators not verified).
-/

public section

namespace Cslib.Crypto

open Turing.MultiTapeTM
open scoped ENNReal

/-- A **uniform `n`-bit candidate**: `n - 1` fair coins below a leading one, read least
significant bit first. For `n = 0` the candidate is `1`. -/
@[expose] noncomputable def primeCandidate (n : ℕ) : ProbComp ℕ := do
  let low ← BitString.sampleList (n - 1)
  return ofBits (low ++ [true])

/-- One **attempt** of the generator: a uniform `n`-bit candidate `p` and the verdict of the
Miller–Rabin test with `n` rounds on `p`. -/
@[expose] noncomputable def primeAttempt (n : ℕ) : ProbComp (ℕ × Bool) := do
  let p ← primeCandidate n
  let verdict ← millerRabinTest p n
  return (p, verdict)

/-- The random prime generator of [KatzLindell2020], Algorithm 9.34 (locator not verified; source
audit tracked in #6060): up to `3 n²` attempts, returning the first candidate that passes the test,
or `none` when every attempt fails. -/
@[expose] noncomputable def randomPrime (n : ℕ) : ProbComp (Option ℕ) := do
  let found ← OracleComp.retry (fun attempt : ℕ × Bool => attempt.2 = true) (primeAttempt n)
    (3 * n ^ 2)
  return found.map Prod.fst

/-- The modulus generator suggested in [KatzLindell2020], Section 9.2.3 (locator not verified;
source audit tracked in #6060): two independent runs of the random prime generator, multiplied. It
returns `(N, p, q)` with `N = p q`, or `none` when either run fails. -/
@[expose] noncomputable def genModulus (n : ℕ) : ProbComp (Option (ℕ × ℕ × ℕ)) := do
  let first ← randomPrime n
  let second ← randomPrime n
  return first.bind fun p => second.map fun q => (p * q, p, q)

/-! ### Candidates -/

/-- Reading `low ++ [true]` least significant bit first puts a one above `low`. -/
private theorem ofBits_append_true (low : List Bool) :
    ofBits (low ++ [true]) = 2 ^ low.length + ofBits low := by
  rw [ofBits_append, ofBits_eq_lsbValue [true], BitString.lsbValue_singleton, Bool.toNat_true,
    mul_one, add_comm]

/-- `2 ^ n` is twice `2 ^ (n - 1)` for positive `n`. -/
private theorem two_pow_eq_two_mul {n : ℕ} (hn : 0 < n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  rw [← pow_succ']
  congr 1
  omega

/-- The law of a candidate. -/
theorem eval_primeCandidate (n : ℕ) :
    ProbComp.eval (primeCandidate n) =
      (BitString.uniformList (n - 1)).map fun low => ofBits (low ++ [true]) := by
  simp only [primeCandidate, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
  rfl

/-- **Every candidate is an `n`-bit number.** -/
theorem mem_support_primeCandidate {n p : ℕ} (hn : 0 < n)
    (hp : p ∈ (ProbComp.eval (primeCandidate n)).support) : 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n := by
  rw [eval_primeCandidate, PMF.support_map] at hp
  obtain ⟨low, hlow, rfl⟩ := hp
  rw [BitString.mem_support_uniformList_iff] at hlow
  have hlt : ofBits low < 2 ^ (n - 1) := hlow ▸ ofBits_lt_two_pow low
  have hpow := two_pow_eq_two_mul hn
  simp only [ofBits_append_true, hlow]
  omega

/-- **Candidates are uniform** over the `n`-bit numbers. -/
theorem eval_primeCandidate_apply {n p : ℕ} (hlow : 2 ^ (n - 1) ≤ p)
    (hhigh : p < 2 ^ n) : ProbComp.eval (primeCandidate n) p = (2 ^ (n - 1))⁻¹ := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
    subst h
    simp only [zero_tsub, pow_zero] at hlow hhigh
    omega
  have hlt : p - 2 ^ (n - 1) < 2 ^ (n - 1) := by
    have hpow := two_pow_eq_two_mul hn
    omega
  have hcard : (Finset.univ.filter fun r : Fin (n - 1) → Bool =>
      ofBits (List.ofFn r ++ [true]) = p).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨(BitString.equivFin (n - 1)).symm ⟨p - 2 ^ (n - 1), hlt⟩, ?_⟩
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      ofBits_append_true, List.length_ofFn, ofBits_ofFn, Equiv.eq_symm_apply, Fin.ext_iff]
    omega
  rw [eval_primeCandidate, BitString.uniformList_map_apply, hcard, Nat.cast_one, one_div]

/-! ### Attempts -/

/-- The law of an attempt: a candidate `p`, then the verdict of the test on `p`. -/
theorem eval_primeAttempt (n : ℕ) :
    ProbComp.eval (primeAttempt n) =
      (ProbComp.eval (primeCandidate n)).bind fun p =>
        (ProbComp.eval (millerRabinTest p n)).map fun verdict => (p, verdict) := by
  simp only [primeAttempt, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- An attempt returns `(p, b)` with the probability of the candidate `p` times the probability
of the verdict `b` on `p`. -/
private theorem eval_primeAttempt_apply (n p : ℕ) (b : Bool) :
    ProbComp.eval (primeAttempt n) (p, b) =
      ProbComp.eval (primeCandidate n) p * ProbComp.eval (millerRabinTest p n) b :=
  eval_primeAttempt n ▸ Probability.PMF.bind_map_apply_eq_of_unique _ rfl fun _ _ _ _ h =>
    Prod.mk.inj h

/-- An attempt passes the test on a number that is not prime with probability at most `4⁻ⁿ`. -/
private theorem toOuterMeasure_primeAttempt_not_prime_le (n : ℕ) :
    (ProbComp.eval (primeAttempt n)).toOuterMeasure {a | a.2 = true ∧ ¬ a.1.Prime} ≤
      (4 ^ n)⁻¹ := by
  rw [eval_primeAttempt]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun p => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases hp : p.Prime
  · simp [Set.preimage, hp]
  · have hset : (fun verdict => (p, verdict)) ⁻¹' {a : ℕ × Bool | a.2 = true ∧ ¬ a.1.Prime} =
        {true} := Set.ext fun _ => by simp [hp]
    rw [hset, PMF.toOuterMeasure_apply_singleton]
    exact eval_millerRabinTest_le_quarter_pow_of_not_prime hp n

/-- An attempt on a prime candidate passes, so an attempt fails with at most the probability
that the candidate is not prime. -/
private theorem toOuterMeasure_primeAttempt_fail_le (n : ℕ) :
    (ProbComp.eval (primeAttempt n)).toOuterMeasure {a | ¬ a.2 = true} ≤
      (ProbComp.eval (primeCandidate n)).toOuterMeasure {p | ¬ p.Prime} := by
  rw [eval_primeAttempt]
  refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {p | ¬ p.Prime} _ 0
    fun p _ hp => ?_).trans (add_zero _).le
  simp only [Set.mem_ofPred_eq, not_not] at hp
  rw [PMF.toOuterMeasure_map_apply, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff,
    (PMF.apply_eq_one_iff _ _).1 (eval_millerRabinTest_of_prime hp n)]
  simp

/-! ### The generator -/

/-- The law of the generator: the first entries of the retry loop over attempts. -/
private theorem eval_randomPrime (n : ℕ) :
    ProbComp.eval (randomPrime n) =
      (ProbComp.eval (OracleComp.retry (fun attempt : ℕ × Bool => attempt.2 = true)
        (primeAttempt n) (3 * n ^ 2))).map fun found => found.map Prod.fst := by
  simp only [randomPrime, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- The retry loop over attempts returns a passing attempt `a` with the probability that one
attempt returns `a`, times the expected number of attempts. -/
private theorem eval_retry_primeAttempt_some (n : ℕ) (a : ℕ × Bool) :
    ProbComp.eval (OracleComp.retry (fun attempt : ℕ × Bool => attempt.2 = true)
        (primeAttempt n) (3 * n ^ 2)) (some a) =
      (if a.2 = true then ProbComp.eval (primeAttempt n) a else 0) *
        ∑ i ∈ Finset.range (3 * n ^ 2),
          (ProbComp.eval (primeAttempt n)).toOuterMeasure {a | ¬ a.2 = true} ^ i :=
  OracleComp.evalWith_retry_some _ _ _ _ _

/-- The generator returns a number that is not prime with probability at most `3 n² 2⁻ⁿ`
([KatzLindell2020], Section 9.2.1, locator not verified; source audit tracked in #6060): by a union
bound, each of the `3 n²` attempts passes the test on a number that is not prime with probability
at most `4⁻ⁿ ≤ 2⁻ⁿ`. -/
theorem toOuterMeasure_randomPrime_not_prime_le (n : ℕ) :
    (ProbComp.eval (randomPrime n)).toOuterMeasure {found | ∃ p, found = some p ∧ ¬ p.Prime} ≤
      3 * n ^ 2 * (2 ^ n)⁻¹ := by
  have hpre : (fun found : Option (ℕ × Bool) => found.map Prod.fst) ⁻¹'
      {found | ∃ p, found = some p ∧ ¬ p.Prime} = some '' {a : ℕ × Bool | ¬ a.1.Prime} := by
    ext found
    rcases found with _ | ⟨q, _ | _⟩ <;> simp
  have h : (ProbComp.eval (OracleComp.retry (fun attempt : ℕ × Bool => attempt.2 = true)
      (primeAttempt n) (3 * n ^ 2))).toOuterMeasure (some '' {a : ℕ × Bool | ¬ a.1.Prime}) ≤
      (3 * n ^ 2 : ℕ) * (2 ^ n)⁻¹ :=
    OracleComp.toOuterMeasure_evalWith_retry_le _ _ _ _
      ((toOuterMeasure_primeAttempt_not_prime_le n).trans (by gcongr; norm_num)) _
  rw [eval_randomPrime, PMF.toOuterMeasure_map_apply, hpre]
  simpa using h

/-- **The generator fails with probability at most `ρ ^ (3 n²)`**, where `ρ` is the probability
that a uniform `n`-bit candidate is not prime: an attempt on a prime candidate always passes. -/
theorem eval_randomPrime_none_le (n : ℕ) :
    ProbComp.eval (randomPrime n) none ≤
      (ProbComp.eval (primeCandidate n)).toOuterMeasure {p | ¬ p.Prime} ^ (3 * n ^ 2) := by
  rw [eval_randomPrime, Probability.PMF.map_apply_eq_of_unique _ (f := Option.map Prod.fst)
    (a₀ := none) (b := none) rfl fun _ _ h => Option.map_eq_none_iff.mp h]
  exact OracleComp.evalWith_retry_none_le _ _ _ (toOuterMeasure_primeAttempt_fail_le n) _

/-- The probability that a uniform `n`-bit candidate satisfies `P` is the number of `n`-bit
numbers satisfying `P` divided by `2 ^ (n - 1)`. -/
private theorem toOuterMeasure_primeCandidate {n : ℕ} (hn : 0 < n) (P : ℕ → Prop)
    [DecidablePred P] :
    (ProbComp.eval (primeCandidate n)).toOuterMeasure {p | P p} =
      ((Finset.Ico (2 ^ (n - 1)) (2 ^ n)).filter P).card * (2 ^ (n - 1))⁻¹ := by
  have hset : {p | P p} ∩ (ProbComp.eval (primeCandidate n)).support =
      ↑((Finset.Ico (2 ^ (n - 1)) (2 ^ n)).filter P) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Ico]
    refine ⟨fun h => ⟨mem_support_primeCandidate hn h.2, h.1⟩, fun h => ⟨h.2, ?_⟩⟩
    rw [PMF.mem_support_iff, eval_primeCandidate_apply h.1.1 h.1.2]
    simp
  rw [← PMF.toOuterMeasure_apply_inter_support, hset, PMF.toOuterMeasure_apply_finset,
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_filter, Finset.mem_Ico] at hp
  exact eval_primeCandidate_apply hp.1.1 hp.1.2

/-- A uniform `n`-bit candidate is prime with probability at least `1 / (3 n)` for `1 < n`, by
the density of the `n`-bit primes ([KatzLindell2020], Theorem 9.32, locator not verified; source
audit tracked in #6060). -/
theorem inv_three_mul_le_toOuterMeasure_primeCandidate_prime {n : ℕ} (hn : 1 < n) :
    (3 * n : ℝ≥0∞)⁻¹ ≤ (ProbComp.eval (primeCandidate n)).toOuterMeasure {p | p.Prime} := by
  have hle : ((2 ^ (n - 1) : ℕ) : ℝ≥0∞) ≤
      (((Finset.Ico (2 ^ (n - 1)) (2 ^ n)).filter Nat.Prime).card * (3 * n) : ℕ) := by
    exact_mod_cast (Nat.two_pow_sub_one_le_three_mul_card_primes hn).trans_eq (mul_comm _ _)
  push_cast at hle
  rw [toOuterMeasure_primeCandidate (by omega), ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm ((3 : ℝ≥0∞) * n)⁻¹,
    ← div_eq_mul_inv,
    ENNReal.div_le_iff_le_mul (by simp) (Or.inl (ENNReal.mul_ne_top (by simp) (by simp)))]
  exact hle

/-- A uniform `n`-bit candidate is not prime with probability at most `1 - 1 / (3 n)` for
`1 < n`. -/
theorem toOuterMeasure_primeCandidate_not_prime_le {n : ℕ} (hn : 1 < n) :
    (ProbComp.eval (primeCandidate n)).toOuterMeasure {p | ¬ p.Prime} ≤ 1 - (3 * n : ℝ≥0∞)⁻¹ :=
  Probability.PMF.toOuterMeasure_compl_le_one_sub _ {p : ℕ | p.Prime}
    (inv_three_mul_le_toOuterMeasure_primeCandidate_prime hn)

/-- `ρ ^ (3 n²) ≤ 2⁻ⁿ` for `1 < n`, where `ρ` is the probability that a uniform `n`-bit
candidate is not prime. -/
private theorem toOuterMeasure_primeCandidate_not_prime_pow_le {n : ℕ} (hn : 1 < n) :
    (ProbComp.eval (primeCandidate n)).toOuterMeasure {p | ¬ p.Prime} ^ (3 * n ^ 2) ≤
      (2 ^ n)⁻¹ := by
  have hk := ENNReal.one_sub_inv_pow_le_inv_two (k := 3 * n) (by omega)
  push_cast at hk
  calc _ ≤ (1 - (3 * n : ℝ≥0∞)⁻¹) ^ (3 * n ^ 2) := by
        gcongr
        exact toOuterMeasure_primeCandidate_not_prime_le hn
    _ = ((1 - (3 * n : ℝ≥0∞)⁻¹) ^ (3 * n)) ^ n := by
        rw [← pow_mul, show 3 * n * n = 3 * n ^ 2 by ring]
    _ ≤ 2⁻¹ ^ n := by gcongr
    _ = (2 ^ n)⁻¹ := ENNReal.inv_pow.symm

/-- **For `1 < n`, the generator fails with probability at most `2⁻ⁿ`.** A candidate is prime
with probability at least `1 / (3 n)`, so all `3 n²` attempts fail with probability at most
`(1 - 1 / (3 n)) ^ (3 n²) ≤ 2⁻ⁿ`. -/
theorem eval_randomPrime_none_le_inv_two_pow {n : ℕ} (hn : 1 < n) :
    ProbComp.eval (randomPrime n) none ≤ (2 ^ n)⁻¹ :=
  (eval_randomPrime_none_le n).trans (toOuterMeasure_primeCandidate_not_prime_pow_le hn)

/-- **Every output of the generator is an `n`-bit number.** -/
theorem mem_support_randomPrime {n p : ℕ}
    (hp : some p ∈ (ProbComp.eval (randomPrime n)).support) : 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [randomPrime] at hp
  rw [eval_randomPrime, PMF.support_map] at hp
  rcases hp with ⟨_ | ⟨q, b⟩, hfound, hmap⟩
  · simp at hmap
  obtain rfl : q = p := by simpa using hmap
  rw [PMF.mem_support_iff, eval_retry_primeAttempt_some] at hfound
  have hattempt : ProbComp.eval (primeAttempt n) (q, b) ≠ 0 := by
    split_ifs at hfound
    · exact left_ne_zero_of_mul hfound
    · simp at hfound
  rw [eval_primeAttempt_apply] at hattempt
  exact mem_support_primeCandidate hn ((PMF.mem_support_iff _ _).2 (left_ne_zero_of_mul hattempt))

/-- **The probability of returning an `n`-bit prime `p`** is the probability `2⁻⁽ⁿ⁻¹⁾` of drawing
`p` as a candidate, times the expected number of attempts. It does not depend on `p`. -/
theorem eval_randomPrime_some {n p : ℕ} (hlow : 2 ^ (n - 1) ≤ p) (hhigh : p < 2 ^ n)
    (hp : p.Prime) :
    ProbComp.eval (randomPrime n) (some p) =
      (2 ^ (n - 1))⁻¹ * ∑ i ∈ Finset.range (3 * n ^ 2),
        (ProbComp.eval (primeAttempt n)).toOuterMeasure {a | ¬ a.2 = true} ^ i := by
  have hpre : {found : Option (ℕ × Bool) | found.map Prod.fst = some p} =
      ↑({some (p, true), some (p, false)} : Finset (Option (ℕ × Bool))) := by
    ext found
    rcases found with _ | ⟨q, _ | _⟩ <;> simp
  have hne : (some (p, true) : Option (ℕ × Bool)) ≠ some (p, false) := by simp
  rw [eval_randomPrime, Probability.PMF.map_apply_eq_toOuterMeasure, hpre,
    PMF.toOuterMeasure_apply_finset, Finset.sum_pair hne, eval_retry_primeAttempt_some,
    eval_retry_primeAttempt_some, eval_primeAttempt_apply, eval_primeCandidate_apply hlow hhigh,
    eval_millerRabinTest_of_prime hp]
  simp

/-- Conditioned on returning a prime, the output is a uniform `n`-bit prime ([KatzLindell2020],
Section 9.2.1, locator not verified; source audit tracked in #6060): any two `n`-bit primes are
returned with the same probability. -/
theorem eval_randomPrime_some_eq {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp_low : 2 ^ (n - 1) ≤ p) (hp_high : p < 2 ^ n) (hq_low : 2 ^ (n - 1) ≤ q)
    (hq_high : q < 2 ^ n) :
    ProbComp.eval (randomPrime n) (some p) = ProbComp.eval (randomPrime n) (some q) := by
  rw [eval_randomPrime_some hp_low hp_high hp, eval_randomPrime_some hq_low hq_high hq]

private theorem eval_randomPrime_prime_le {n p : ℕ} (hn : 1 < n)
    (hp_lo : 2 ^ (n - 1) ≤ p) (hp_hi : p < 2 ^ n) (hp_prime : p.Prime) :
    ProbComp.eval (randomPrime n) (some p) ≤ (6 * n : ℝ≥0∞) * (2 ^ n : ℝ≥0∞)⁻¹ := by
  let primesIco : Finset ℕ := (Finset.Ico (2 ^ (n - 1)) (2 ^ n)).filter Nat.Prime
  let c : ℝ≥0∞ := ProbComp.eval (randomPrime n) (some p)
  have hsum_eq : ∑ q ∈ primesIco, ProbComp.eval (randomPrime n) (some q) =
      (primesIco.card : ℝ≥0∞) * c := by
    have hcongr : ∀ q ∈ primesIco, ProbComp.eval (randomPrime n) (some q) = c := fun q hq => by
      simp only [primesIco, Finset.mem_filter, Finset.mem_Ico] at hq
      exact eval_randomPrime_some_eq hq.right hp_prime hq.left.left hq.left.right hp_lo hp_hi
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hsum_le_one : (primesIco.card : ℝ≥0∞) * c ≤ 1 := by
    rw [← hsum_eq]
    calc ∑ q ∈ primesIco, ProbComp.eval (randomPrime n) (some q)
        = ∑ x ∈ primesIco.image some, ProbComp.eval (randomPrime n) x := by
          rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      _ ≤ ∑' x, ProbComp.eval (randomPrime n) x :=
          sum_le_tsum (primesIco.image some)
      _ = 1 := PMF.tsum_coe _
  have hdens : (2 ^ (n - 1) : ℝ≥0∞) ≤ (3 * n : ℝ≥0∞) * (primesIco.card : ℝ≥0∞) := by
    exact_mod_cast Nat.two_pow_sub_one_le_three_mul_card_primes hn
  have hmul_c : (2 ^ (n - 1) : ℝ≥0∞) * c ≤ 3 * n := calc
    (2 ^ (n - 1) : ℝ≥0∞) * c ≤ (3 * n : ℝ≥0∞) * (primesIco.card : ℝ≥0∞) * c := by gcongr
    _ = (3 * n : ℝ≥0∞) * ((primesIco.card : ℝ≥0∞) * c) := by ring
    _ ≤ (3 * n : ℝ≥0∞) * 1 := by gcongr
    _ = 3 * n := mul_one _
  have hc_div : c ≤ (3 * n : ℝ≥0∞) * (2 ^ (n - 1) : ℝ≥0∞)⁻¹ := by
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ two_ne_zero))
      (Or.inl (ENNReal.pow_ne_top (by norm_num))), mul_comm]
    exact hmul_c
  have hpow : (2 ^ n : ℝ≥0∞) = 2 * (2 ^ (n - 1) : ℝ≥0∞) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  refine hc_div.trans_eq ?_
  rw [hpow, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  have h2_inv : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc (3 * n : ℝ≥0∞) * (2 ^ (n - 1) : ℝ≥0∞)⁻¹
      = 3 * n * ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) * (2 ^ (n - 1) : ℝ≥0∞)⁻¹ := by rw [h2_inv, mul_one]
    _ = 6 * n * ((2 : ℝ≥0∞)⁻¹ * (2 ^ (n - 1) : ℝ≥0∞)⁻¹) := by ring

/-! ### Moduli -/

/-- A run of the generator returns a prime except with at most the failure probability plus the
probability of returning a number that is not prime. -/
private theorem toOuterMeasure_randomPrime_not_found_le (n : ℕ) :
    (ProbComp.eval (randomPrime n)).toOuterMeasure {found | ¬ ∃ p, found = some p ∧ p.Prime} ≤
      (ProbComp.eval (primeCandidate n)).toOuterMeasure {p | ¬ p.Prime} ^ (3 * n ^ 2) +
        3 * n ^ 2 * (2 ^ n)⁻¹ := by
  calc _ ≤ (ProbComp.eval (randomPrime n)).toOuterMeasure
        ({none} ∪ {found | ∃ p, found = some p ∧ ¬ p.Prime}) := by
        refine MeasureTheory.measure_mono fun found hfound => ?_
        rcases found with _ | p
        · exact Or.inl rfl
        · exact Or.inr ⟨p, rfl, fun hp => hfound ⟨p, rfl, hp⟩⟩
    _ ≤ _ := MeasureTheory.measure_union_le _ _
    _ ≤ _ := by
        rw [PMF.toOuterMeasure_apply_singleton]
        exact add_le_add (eval_randomPrime_none_le n) (toOuterMeasure_randomPrime_not_prime_le n)

/-- The law of the modulus generator. -/
private theorem eval_genModulus (n : ℕ) :
    ProbComp.eval (genModulus n) = (ProbComp.eval (randomPrime n)).bind fun first =>
      (ProbComp.eval (randomPrime n)).bind fun second =>
        PMF.pure (first.bind fun p => second.map fun q => (p * q, p, q)) := by
  simp only [genModulus, ProbComp.eval_bind, ProbComp.eval_pure]

/-- The modulus generator returns `(p q, p, q)` for `n`-bit primes `p` and `q`
([KatzLindell2020], Section 9.2.3, locator not verified; source audit tracked in #6060) except with
probability at most `2 ρ ^ (3 n²) + 6 n² 2⁻ⁿ`, where `ρ` is the probability that a uniform `n`-bit
candidate is not prime: by a union bound over its two runs. -/
theorem toOuterMeasure_genModulus_invalid_le (n : ℕ) :
    (ProbComp.eval (genModulus n)).toOuterMeasure {out | ¬ ∃ p q, out = some (p * q, p, q) ∧
        p.Prime ∧ q.Prime ∧ 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n} ≤
      2 * ((ProbComp.eval (primeCandidate n)).toOuterMeasure {p | ¬ p.Prime} ^ (3 * n ^ 2) +
        3 * n ^ 2 * (2 ^ n)⁻¹) := by
  have hfound := toOuterMeasure_randomPrime_not_found_le n
  rw [eval_genModulus, two_mul]
  refine (Probability.PMF.toOuterMeasure_bind_le_add _ _
    {found | ¬ ∃ p, found = some p ∧ p.Prime} _ _ fun first hfirst hfirst' => ?_).trans
    (add_le_add hfound le_rfl)
  obtain ⟨p, rfl, hp⟩ := not_not.1 hfirst'
  have hp_bits := mem_support_randomPrime hfirst
  refine (Probability.PMF.toOuterMeasure_bind_le_add _ _
    {found | ¬ ∃ p, found = some p ∧ p.Prime} _ 0 fun second hsecond hsecond' => ?_).trans
    ((add_zero _).trans_le hfound)
  obtain ⟨q, rfl, hq⟩ := not_not.1 hsecond'
  have hq_bits := mem_support_randomPrime hsecond
  rw [nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff, PMF.support_pure,
    Set.disjoint_singleton_left]
  exact fun h => h ⟨p, q, rfl, hp, hq, hp_bits.1, hp_bits.2, hq_bits.1, hq_bits.2⟩

/-- **The modulus generator returns `(p q, p, q)` for `n`-bit primes `p` and `q` except with
probability at most `(6 n² + 2) 2⁻ⁿ`**, which is negligible in `n`. -/
theorem toOuterMeasure_genModulus_invalid_le_inv_two_pow (n : ℕ) :
    (ProbComp.eval (genModulus n)).toOuterMeasure {out | ¬ ∃ p q, out = some (p * q, p, q) ∧
        p.Prime ∧ q.Prime ∧ 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n} ≤
      (6 * n ^ 2 + 2) * (2 ^ n)⁻¹ := by
  rcases lt_or_ge 1 n with hn | hn
  · have h := toOuterMeasure_primeCandidate_not_prime_pow_le hn
    refine (toOuterMeasure_genModulus_invalid_le n).trans ?_
    calc _ ≤ (2 : ℝ≥0∞) * ((2 ^ n)⁻¹ + 3 * (n : ℝ≥0∞) ^ 2 * (2 ^ n)⁻¹) := by gcongr
      _ = (6 * (n : ℝ≥0∞) ^ 2 + 2) * (2 ^ n)⁻¹ := by ring
  · refine (Probability.PMF.toOuterMeasure_le_one _ _).trans ?_
    interval_cases n
    · norm_num
    · norm_num
      rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
      norm_num

/-- Characterization of `some (N, p, q)` in the support of `genModulus n`. -/
theorem mem_support_genModulus_iff {n N p q : ℕ} :
    some (N, p, q) ∈ (ProbComp.eval (genModulus n)).support ↔
      some p ∈ (ProbComp.eval (randomPrime n)).support ∧
        some q ∈ (ProbComp.eval (randomPrime n)).support ∧ N = p * q := by
  simp only [genModulus, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.support_pure, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_ | p', hp', _ | q', hq', heq⟩
    · simp at heq
    · simp at heq
    · simp at heq
    · simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      exact ⟨hp', hq', rfl⟩
  · rintro ⟨hp, hq, rfl⟩
    exact ⟨some p, hp, some q, hq, rfl⟩

/-- Every `some (N, p, q)` in the support of `genModulus n` has `n`-bit factors `p, q` and
`N = p * q`. -/
theorem mem_support_genModulus_bounds {n N p q : ℕ}
    (h : some (N, p, q) ∈ (ProbComp.eval (genModulus n)).support) :
    2 ^ (n - 1) ≤ p ∧ p < 2 ^ n ∧ 2 ^ (n - 1) ≤ q ∧ q < 2 ^ n ∧ N = p * q := by
  obtain ⟨hp, hq, hN⟩ := mem_support_genModulus_iff.mp h
  obtain ⟨hp_lo, hp_hi⟩ := mem_support_randomPrime hp
  obtain ⟨hq_lo, hq_hi⟩ := mem_support_randomPrime hq
  exact ⟨hp_lo, hp_hi, hq_lo, hq_hi, hN⟩

/-- `genModulus n` outputs equal `n`-bit prime factors `(p * p, p, p)` with probability at most
`(6 * n) * (2 ^ n)⁻¹`. -/
theorem toOuterMeasure_genModulus_diag_le (n : ℕ) :
    (ProbComp.eval (genModulus n)).toOuterMeasure
      {out | ∃ p, out = some (p * p, p, p) ∧ p.Prime ∧ 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n} ≤
      (6 * n : ℝ≥0∞) * (2 ^ n : ℝ≥0∞)⁻¹ := by
  rcases lt_or_ge 1 n with hn | hn
  · let diag : Set (Option (ℕ × ℕ × ℕ)) :=
      {out | ∃ p, out = some (p * p, p, p) ∧ p.Prime ∧ 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n}
    rw [eval_genModulus]
    refine Probability.PMF.toOuterMeasure_bind_le _ _ diag fun a => ?_
    cases a with
    | none =>
      simp only [Option.bind_none, PMF.bind_const, PMF.toOuterMeasure_pure_apply, diag,
        Set.mem_ofPred_eq, reduceCtorEq, false_and, exists_false, ↓reduceIte, zero_le]
    | some p =>
      by_cases hp : p.Prime ∧ 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n
      · obtain ⟨hp_prime, hp_lo, hp_hi⟩ := hp
        have hle : ((ProbComp.eval (randomPrime n)).bind fun b =>
            PMF.pure ((some p).bind fun p' => b.map fun q => (p' * q, p', q))).toOuterMeasure
              diag ≤
            ProbComp.eval (randomPrime n) (some p) := by
          change ((ProbComp.eval (randomPrime n)).map fun b =>
            (some p).bind fun p' => b.map fun q => (p' * q, p', q)).toOuterMeasure diag ≤ _
          rw [PMF.toOuterMeasure_map_apply]
          refine (MeasureTheory.measure_mono fun b hb => ?_).trans_eq
            (PMF.toOuterMeasure_apply_singleton _ _)
          cases b with
          | none => simp [diag] at hb
          | some q =>
            simp only [diag, Set.mem_preimage, Set.mem_ofPred_eq, Option.bind_some, Option.map_some,
              Option.some.injEq, Prod.mk.injEq] at hb
            rcases hb with ⟨r, ⟨_, rfl, rfl⟩, _⟩
            exact Set.mem_singleton _
        exact hle.trans (eval_randomPrime_prime_le hn hp_lo hp_hi hp_prime)
      · have h0 : ((ProbComp.eval (randomPrime n)).bind fun b =>
            PMF.pure ((some p).bind fun p' => b.map fun q => (p' * q, p', q))).toOuterMeasure
              diag =
            0 := Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
              fun out hout ⟨r, hro, hr_p, hr_lo, hr_hi⟩ => by
          subst hro
          rw [PMF.mem_support_bind_iff] at hout
          obtain ⟨_ | q, _, hq⟩ := hout
          · simp at hq
          · simp only [PMF.support_pure, Set.mem_singleton_iff, Option.bind_some, Option.map_some,
              Option.some.injEq, Prod.mk.injEq] at hq
            rcases hq with ⟨_, rfl, rfl⟩
            exact hp ⟨hr_p, hr_lo, hr_hi⟩
        rw [h0]
        exact zero_le
  · have hempty :
        {out : Option (ℕ × ℕ × ℕ) |
          ∃ p, out = some (p * p, p, p) ∧ p.Prime ∧ 2 ^ (n - 1) ≤ p ∧ p < 2 ^ n} = ∅ := by
      ext out
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro p ⟨_, hp_prime, hp_lo, hp_hi⟩
      interval_cases n
      · simp only [zero_tsub, pow_zero] at hp_lo hp_hi
        omega
      · simp only [Nat.sub_self, pow_zero, pow_one] at hp_lo hp_hi
        have : p = 1 := by omega
        subst this
        exact Nat.not_prime_one hp_prime
    rw [hempty, MeasureTheory.measure_empty]
    exact zero_le

/-! ### Efficiency -/

/-- Candidates are a strict PPT program in `n`, given in unary. -/
@[local fun_prop]
theorem isPPTOn_primeCandidate : Probability.IsPPTOn encUnary encNat primeCandidate := by
  realize_ppt [primeCandidate]

/-- An attempt is a strict PPT program in `n`, given in unary. -/
theorem isPPTOn_primeAttempt :
    Probability.IsPPTOn encUnary (encProd encNat encBool) primeAttempt := by
  have _ := isPPTOn_millerRabinTest
  realize_ppt [primeAttempt]

/-- **The generator is a strict PPT program** in `n`, given in unary. -/
@[local fun_prop]
theorem isPPTOn_randomPrime : Probability.IsPPTOn encUnary (encSilentOption encNat)
    randomPrime := by
  refine ((isPPTOn_primeAttempt.retry (good := fun a => a.2) (fuel := fun n => 3 * n ^ 2)
    (by realize_ppt) (by realize_ppt)).map (f := fun found : Option (ℕ × Bool) =>
      found.map Prod.fst) (by realize_ppt)).congr fun n => ?_
  simp only [randomPrime, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- **The modulus generator is a strict PPT program** in `n`, given in unary. -/
theorem isPPTOn_genModulus :
    Probability.IsPPTOn encUnary (encSilentOption (encProd encNat (encProd encNat encNat)))
      genModulus := by
  realize_ppt [genModulus]

end Cslib.Crypto
