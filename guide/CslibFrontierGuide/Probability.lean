/-
Copyright (c) 2026 Evelyn Mitchell. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evelyn Mitchell
-/
import VersoManual
import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Languages.Probabilistic.Basic
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.Freivalds
import CslibFrontier.Probability.HashFamily
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Bit Strings and Probability" =>
%%%
tag := "bit-strings-and-probability"
%%%

Two computers each hold a long file of the same length. Are the files equal? Sending a whole file
settles the question, but it takes a long time. With a little randomness, exchanging a few bits is
enough to be almost certain, if both sides can see the same random choices.

This chapter builds the tools to state and prove this: strings of bits, probability distributions,
independent samples and averages. Many later chapters use them, from cryptography to
error-correcting codes.

```
import CslibFrontier.Foundations.Data.Code.Hadamard
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.PMF.Uniform

open Cslib Cslib.BitString Cslib.Probability
open Cslib.Probability.PMF
open scoped ENNReal Matrix
```

```lean -show
open Cslib Cslib.BitString Cslib.Probability
open Cslib.Probability.PMF
open scoped ENNReal Matrix
```

# Bit Strings
%%%
tag := "probability-bit-strings"
%%%

A string of `n` bits is a function `Fin n → Bool`, which gives the bit at each of the positions
`0, …, n - 1`. Here are two strings of three bits, `101` and `110`:

```lean
def u : Fin 3 → Bool := ![true, false, true]
def v : Fin 3 → Bool := ![true, true, false]
```

The library treats bits as numbers modulo two, with `true` as `1`. Adding two bits is then the
exclusive or, and multiplying them is the logical and. Strings are added position by position, so
`u + v` is `true` exactly where `u` and `v` differ:

```lean
example : u + v = ![false, true, true] := by decide
```

The _weight_ of a string is the number of its `true` bits, and the _Hamming distance_ of two strings
is the number of positions where they differ. So the distance is the weight of the sum:

```lean
example : weight u = 2 := by decide

example (n : ℕ) (x y : Fin n → Bool) :
    hammingDist x y = weight (x + y) :=
  hammingDist_eq_weight_add x y
```

The _inner product_ `x ⬝ᵥ a` multiplies two strings position by position and adds up the results,
modulo two. In other words, `a` selects some positions, and `x ⬝ᵥ a` is the parity of the bits of
`x` there: it is `true` when an odd number of them are `true`. If `a` selects the first two
positions, then `u` has one `true` bit there, and `v` has two:

```lean
example : u ⬝ᵥ ![true, true, false] = true := by decide

example : v ⬝ᵥ ![true, true, false] = false := by decide
```

This one bit already shows that `u` and `v` are different.

# Probability Distributions
%%%
tag := "probability-distributions"
%%%

A probability distribution on a type `α` gives each value a probability, such that all of them add
up to `1`. In Mathlib this is {name}`PMF` `α`, short for _probability mass function_. Under the
_uniform_ distribution, all values are equally likely. There are `2 ^ n` strings of `n` bits, so
each has probability `1 / 2 ^ n`:

```lean
example (n : ℕ) : Fintype.card (Fin n → Bool) = 2 ^ n := by
  simp

example (n : ℕ) (a : Fin n → Bool) :
    PMF.uniformOfFintype (Fin n → Bool) a =
      ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  simp
```

Probabilities have type `ℝ≥0∞`, the nonnegative real numbers together with infinity. The function
`ENNReal.toReal` turns them into ordinary real numbers, which are easier to calculate with.

An _event_ is a set of values, and its probability is the sum of their probabilities. Mathlib writes
the probability of the event `E` under `p` as `p.toOuterMeasure E`. For the uniform distribution, it
is the fraction of all values that lie in `E`, by
{name}`Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal`. For example, three of the
eight strings of three bits have weight `2`:

```lean
example :
    ((PMF.uniformOfFintype (Fin 3 → Bool)).toOuterMeasure
      {a | weight a = 2}).toReal = 3 / 8 := by
  have count : (Finset.univ.filter
      fun a : Fin 3 → Bool => weight a = 2).card = 3 := by
    decide
  rw [toOuterMeasure_uniformOfFintype_toReal]
  simp only [Set.mem_ofPred_eq, count]
  norm_num
```

# A Random Test
%%%
tag := "probability-random-test"
%%%

We can now test whether two strings `x` and `y` are equal. Pick a uniformly random string `a`, and
compare the bits `x ⬝ᵥ a` and `y ⬝ᵥ a`. If `x = y`, the two bits always agree. If `x ≠ y`, how often
do they agree by accident?

We start with a simpler question. Fix a string `z` that is not all `false`. For exactly half of the
strings `a`, the bit `z ⬝ᵥ a` is `false`. The reason is that changing `a` at a position where `z` is
`true` flips the result, so the strings come in pairs with opposite results. The library has the
count as {name}`Cslib.BitString.two_mul_card_dotProduct_eq_true_add`, and we turn it into a
probability:

```lean
theorem half_even {n : ℕ} {z : Fin n → Bool} (hz : z ≠ 0) :
    ((PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure
      {a | z ⬝ᵥ a = false}).toReal = 1 / 2 := by
  -- Half of all strings give `true`.
  have odd := two_mul_card_dotProduct_eq_true_add z
  -- Every string gives either `true` or `false`.
  have all := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) fun a => z ⬝ᵥ a = true
  simp [hz] at odd all
  -- So the other half give `false`.
  rw [toOuterMeasure_uniformOfFintype_toReal,
    div_eq_div_iff (by positivity) (by norm_num)]
  simp
  norm_cast
  omega
```

Now take `z = x + y`. It is not all `false`, because `x` and `y` differ. And the two bits agree
exactly when their sum `x ⬝ᵥ a + y ⬝ᵥ a`, which equals `(x + y) ⬝ᵥ a`, is `false`. So two different
strings agree with probability exactly `1 / 2`, no matter how long they are, or in how many
positions they differ:

```lean
theorem parity_test {n : ℕ} {x y : Fin n → Bool} (h : x ≠ y) :
    ((PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure
      {a | x ⬝ᵥ a = y ⬝ᵥ a}).toReal = 1 / 2 := by
  -- Two bits are equal exactly when their sum is `false`.
  have same : ∀ b c : Bool, b + c = false ↔ b = c := by
    decide
  have hz : x + y ≠ 0 := fun h0 =>
    h (funext fun i => (same _ _).mp (congrFun h0 i))
  rw [← half_even hz]
  simp only [add_dotProduct, same]
```

# Repeating the Test
%%%
tag := "probability-repeating"
%%%

One test misses a difference half of the time, which is not good enough. But we can repeat it with
new random strings. The distribution {name}`Cslib.Probability.PMF.iid` `p k` draws `k` values from
`p`, each independently of the others. Its name stands for _independent and identically
distributed_. A result `s` is a function from `Fin k`, and `s i` is the value drawn in round `i`.

For independent draws, the probability that all of them land in an event is the product of the
separate probabilities ({name}`Cslib.Probability.PMF.toOuterMeasure_iid_forall`). So `k` tests all
miss the difference with probability `(1 / 2) ^ k`:

```lean
theorem parity_tests {n k : ℕ} {x y : Fin n → Bool}
    (h : x ≠ y) :
    ((iid (PMF.uniformOfFintype (Fin n → Bool)) k).toOuterMeasure
      {s | ∀ i, x ⬝ᵥ s i = y ⬝ᵥ s i}).toReal = (1 / 2) ^ k := by
  rw [← parity_test h, ← ENNReal.toReal_pow]
  exact congrArg _
    (toOuterMeasure_iid_forall _ {a | x ⬝ᵥ a = y ⬝ᵥ a} k)
```

This answers the question from the start of the chapter. After `20` tests, two different files are
taken to be equal with probability less than one in a million:

```lean
example : ((1 : ℝ) / 2) ^ 20 < 1 / 1000000 := by norm_num
```

Each side sends one bit per test, so the number of bits sent does not depend on the length of the
files. Two conditions matter here. Both sides need the same random strings, and the files must be
chosen without knowing them. If someone knows the random strings in advance, they can look for two
different files that pass every test.

# Averages
%%%
tag := "probability-averages"
%%%

How many `true` bits does a random string have? The answer varies, but it has an average. For a real
number `f a` that depends on a random value `a` from a finite type, the _expectation_
{name}`Cslib.Probability.PMF.expect` `p f` is the average of `f a`, where each `a` counts according
to its probability under `p`.

Expectations are easy to calculate, because the expectation of a sum is the sum of the expectations
({name}`Cslib.Probability.PMF.expect_sum`). This is called _linearity_, and it does not need
independence. The weight of a string is a sum with one term for each bit, which is `1` if the bit is
`true` and `0` otherwise. Each term is `1 / 2` on average, so the weight is `n / 2` on average:

```lean
example (n : ℕ) :
    expect (PMF.uniformOfFintype (Fin n → Bool))
      (fun a => (weight a : ℝ)) = n / 2 := by
  -- Each bit of a uniform string is a uniform bit.
  have one (i : Fin n) :
      expect (PMF.uniformOfFintype (Fin n → Bool))
        (fun a => ((a i).toNat : ℝ)) = 1 / 2 := by
    have bit :=
      expect_uniformOfFintype_bool fun b => (b.toNat : ℝ)
    rw [← uniformOfFintype_pi_map_eval
      (π := fun _ : Fin n => Bool) i, expect, sum_map_mul] at bit
    exact bit.trans (by simp)
  -- The weight is the sum of the bits.
  simp only [weight_eq_sum_toNat, Nat.cast_sum]
  rw [expect_sum]
  simp [one, div_eq_mul_inv]
```

# Where to Go Next
%%%
tag := "probability-next"
%%%

* *Randomized programs.* A {name}`ProbComp` is a program that tosses coins, and
  {name}`ProbComp.eval` gives the distribution of its result. The chapter
  {ref "probcomp-monad"}[Probabilistic Programs and Cryptography] starts from there.
* *Many things that can go wrong.* The probability that at least one of several events happens is at
  most the sum of their probabilities, whether or not they are independent. This is the _union
  bound_, {name}`Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le`.
* *Staying close to the average.* A sum of many independent terms between `0` and `1` is unlikely to
  be far from its expectation. Chernoff bounds such as
  {name}`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul` say how unlikely.
* *Hashing.* The parity test is an example of a _universal hash family_
  ({name}`Cslib.Probability.IsUniversalHash`): a random function under which any two different
  inputs rarely have the same result.
* *The same test for matrices.* Freivalds' algorithm checks whether `A * B = C` without computing
  the matrix product, by multiplying both sides with a random vector. The bound for one vector is
  {name}`Cslib.Probability.toOuterMeasure_mulVec_eq_le`.
* *Codes.* The bits `x ⬝ᵥ a` for all `a` together form the Hadamard code of `x`. The chapter
  {ref "ecc-local"}[Error-Correcting Codes] recovers a bit of `x`, with good probability, even when
  some of them are wrong.

The [probability guide][probability-guide] lists the main modules.

[probability-guide]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Probability/AGENTS.md
