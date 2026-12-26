/-
Copyright (c) 2026 Evelyn Mitchell. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Evelyn Mitchell
-/
import VersoManual
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CslibFrontier.Algorithms.WordRAM.Recursive.Fibonacci
import CslibFrontier.Computability.WordRAM.ArraySum
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.OfTuring
import CslibFrontier.Computability.WordRAM.Randomized.Defs
import CslibFrontier.Computability.WordRAM.Realization.Basic
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.Turing
import CslibFrontier.Tactic.PolyTime

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Word RAM Programs" =>
%%%
tag := "word-ram-programs"
%%%

How long does an algorithm take? To prove an answer, we need a precise model of the computer that
runs it. The _word RAM_ is the model behind most running times in algorithms textbooks: a machine
with a few registers and a large memory, which does one simple operation on fixed-size words at each
step.

This chapter writes one small program for this machine, a loop that adds up the numbers below `n`.
It runs the program on an example, and then proves that it is correct for every `n` and counts its
instructions. Finally, it connects the result to polynomial time on Turing machines.

```
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.Turing
import CslibFrontier.Tactic.PolyTime

open Cslib.WordRAM
```

```lean -show
open Cslib.WordRAM
```

# The Machine
%%%
tag := "word-ram-machine"
%%%

The machine has a fixed number `r` of registers, and memory cells with addresses `0`, `1`, `2` and
so on. Together, their contents form a value `x` of type {name}`Cslib.WordRAM.Data` `r`: register
`i` holds `x.regs i`, and the cell at address `a` holds `x.mem a`. Both are natural numbers.

Real computers store numbers in words of limited size, so the model has a word size `w`. A number
`v` fits in a word when `v < 2 ^ w`, written {name}`Cslib.WordRAM.Fits` `w v`:

```lean
example : Fits 4 10 := by decide

example : ¬ Fits 3 10 := by decide
```

What happens when a result does not fit? On many real computers, addition wraps around and silently
gives a wrong number. This machine _faults_ instead: the program stops without an answer. A proof
that a program gives an answer is therefore also a proof that nothing overflowed.

Here is a program of three instructions on one register. It loads the constant `5`, adds the
register to itself, and halts with the register as its output. The function
{name}`Cslib.WordRAM.run` takes the word size, the program, a limit on the number of steps, and the
starting state:

```lean
def tenProgram : Program .standard 1 :=
  [.op (.const 0 5), .op (.bin .add 0 0 0), .halt 0]

example : run 4 tenProgram 3 (.init []) = some (10, 3) := by decide

example : run 3 tenProgram 3 (.init []) = none := by decide
```

With words of four bits, the output is `10` after three instructions. With three bits, `10` does not
fit, and there is no answer. The name `.standard` selects the machine's arithmetic: addition,
subtraction, multiplication, division, remainder, and operations on bits, each costing one
instruction. Subtraction stops at zero, as it does for natural numbers in Lean.

# Writing Programs
%%%
tag := "word-ram-writing"
%%%

Lists of instructions are hard to read, especially when they jump. The notation `ram[...]` writes
_structured_ programs instead, of type {name}`Cslib.WordRAM.Code`, with conditionals and loops.
First, we name the registers:

```lean
abbrev i : Fin 4 := 0
abbrev n : Fin 4 := 1
abbrev one : Fin 4 := 2
abbrev total : Fin 4 := 3
```

The program expects its input in register `n`, and leaves the sum of the numbers below it in
register `total`:

```lean
def sumBelow : Code .standard 4 := ram[
  i ← #0;
  one ← #1;
  total ← #0;
  while i < n do [
    total ← total + i;
    i ← i + one ] ]
```

A constant is written with `#`. Arithmetic works only on registers, which is why the number `1`
needs a register of its own. Memory is read with `d ← *a` and written with `*a ← s`, where register
`a` holds the address. This program does not need it.

{name}`Cslib.WordRAM.Code.eval` runs a structured program. Its first two arguments are the word size
and a limit on the number of iterations of a loop. It returns the final data and the number of
instructions executed. With `5` in register `n`, the answer is `0 + 1 + 2 + 3 + 4`:

```lean
example :
    (sumBelow.eval 8 5 ((Data.init []).set n 5)).map
      (fun (y, steps) => (y.regs total, steps)) =
    some (10, 25) := by decide
```

We can check the count of `25` by hand. The three constants take three instructions. Each iteration
takes four: two additions, a branch that tests the condition, and a jump back to the start. Leaving
the loop takes two more, a branch and a jump. That makes `3 + 4 * 5 + 2`.

# Proving a Program Correct
%%%
tag := "word-ram-proving"
%%%

Running a program checks one input at a time. For all inputs at once, we need a statement about the
machine. {name}`Cslib.WordRAM.ExecWithin` `w c x y T` says that, with word size `w`, program `c`
takes data `x` to data `y` within `T` instructions. The following example has a single addition, but
its registers may hold any numbers whose sum fits in a word:

```lean
example (w : ℕ) (x : Data 4)
    (h : Fits w (x.regs i + x.regs n)) :
    ∃ y, ExecWithin w ram[ total ← i + n ] x y 1 ∧
      y.regs total = x.regs i + x.regs n := by
  wram_exec [h]
  wram_simp
```

The tactic `wram_exec` runs the program step by step with these unknown numbers, a method called
_symbolic execution_. It uses the facts in brackets, here the one showing that the addition does not
fault. What remains is a statement about the final registers, which `wram_simp` simplifies.

The hypothesis `h` cannot be dropped. Without it, the addition may fault, and then there is no final
data `y`.

# Loops
%%%
tag := "word-ram-loops"
%%%

Symbolic execution alone cannot finish a loop when the number of iterations is unknown. We need an
_invariant_, a statement that is true each time the loop tests its condition. Here it is that after
`k` iterations, `total` holds the sum of the numbers below `k`.

The theorem says that the program is correct for every input `N`, provided that `1`, `N` and the
sum fit in a word. Mathlib writes the sum of the numbers below `N` as `∑ k ∈ Finset.range N, k`:

```lean
theorem sumBelow_exec (w N : ℕ) (x : Data 4)
    (hx : x.regs n = N) (h1 : Fits w 1) (hN : Fits w N)
    (hsum : Fits w (∑ k ∈ Finset.range N, k)) :
    ∃ y, ExecWithin w sumBelow x y (4 * N + 5) ∧
      y.regs total = ∑ k ∈ Finset.range N, k := by
  -- The invariant after `k` iterations.
  let I (k : ℕ) (y : Data 4) :=
    y.regs total = ∑ j ∈ Finset.range k, j
  have h0 : Fits w 0 := h1.of_le (by omega)
  -- Run the three constants, then stop at the loop.
  wram_exec [sumBelow, hx, h0, h1]
  wram_loop_count I limit N cost 2 [hx]
  · -- The invariant holds before the first iteration.
    simp
  · -- One iteration takes it from `k` to `k + 1`.
    intro k hk v m hi ht
    have next := Finset.sum_range_succ (fun j => j) k
    have fitsTotal :
        Fits w (∑ j ∈ Finset.range k, j + k) := by
      rw [← next]
      exact hsum.of_le (Finset.sum_le_sum_of_subset
        (Finset.range_mono hk))
    have fitsIndex : Fits w (k + 1) := hN.of_le hk
    wram_exec [hi, ht, fitsTotal, fitsIndex]
    wram_simp [hi, ht, next]
  · -- After `N` iterations, it is the result we want.
    rintro v m - ht
    exact ⟨by omega, ht⟩
```

The tactic `wram_loop_count` handles loops that count up to a limit. We give it the invariant `I`,
the limit `N`, and the cost of the loop body, which is the two additions. It adds the branch and the
jump itself. Three goals are left:

* *Start:* the invariant holds for `k = 0`, since the sum of no numbers is `0`.
* *Step:* if the invariant holds for some `k < N`, then the body runs without a fault and the
  invariant holds for `k + 1`. The facts `fitsTotal` and `fitsIndex` show that neither addition
  overflows, because the results are at most the final sum and `N`, respectively.
* *End:* the invariant for `k = N` is the claim about `total`, and the total number of instructions
  is within the bound.

The bound `4 * N + 5` is the count we made by hand, with `N` in place of `5`. For `N = 5` it is
exactly the `25` instructions we saw. The hypotheses about word size matter too: with three-bit
words, `5` fits, but the sum `10` does not, and the program faults.

```lean
example :
    (sumBelow.eval 3 5 ((Data.init []).set n 5)).isNone := by
  decide
```

# From Programs to Polynomial Time
%%%
tag := "word-ram-polytime"
%%%

So far, our program is a fragment: it expects its input in a register, and leaves its result in
another. A complete program reads its input from memory and halts with an output. The library puts a
list of input words into memory with the length of the list at address `0` and the words after it,
so a single number `N` is at address `1`. Two more instructions load it into register `n`:

```lean
def sumInput : Code .standard 4 :=
  .seq ram[ one ← #1; n ← *one ] sumBelow

def sumProgram : Program .standard 4 :=
  sumInput.program total

example : sumProgram =
    [.op (.const one 1), .op (.load n one),
     .op (.const i 0), .op (.const one 1), .op (.const total 0),
     .branch (.lt i n) 7, .jump 10,
     .op (.bin .add total total i), .op (.bin .add i i one),
     .jump 5, .halt total] := by decide

example :
    run 8 sumProgram 28 (.init [5]) = some (10, 28) := by decide
```

{name}`Cslib.WordRAM.Code.program` turns the structured program into a list of instructions like the
one we started with. The loop has become a branch and two jumps, whose targets are positions in the
list, counted from `0`. At the end, `halt` outputs the register `total`.

The compiled program executes the same number of instructions as the structured one, plus one for
`halt` ({name}`Cslib.WordRAM.Exec.executes`). So our theorem about `sumBelow` carries over. The
statement uses {name}`Cslib.WordRAM.Program.ComputesInTime`, which takes the input words, a bound on
the number of instructions, a condition on the word size, and the function to compute. It assumes in
addition that the input words and their number fit in a word:

```lean
theorem sumProgram_computes :
    sumProgram.ComputesInTime (fun _ N => [N])
      (fun N _ => 4 * N + 8)
      (fun N w => Fits w (∑ k ∈ Finset.range N, k))
      (fun N => ∑ k ∈ Finset.range N, k) := by
  intro N w hsum ⟨h1, hN⟩
  replace h1 : Fits w 1 := h1
  replace hN : Fits w N := hN N (by simp)
  -- The two new instructions.
  have load : ExecWithin w
      (ram[ one ← #1; n ← *one ] : Code .standard 4)
      (.init [N]) (((Data.init [N]).set one 1).set n N) 2 := by
    ram_eval [h1]
  -- The loop, from the previous section.
  obtain ⟨y, hy, ht⟩ := sumBelow_exec w N
    (((Data.init [N]).set one 1).set n N) (by simp) h1 hN hsum
  -- Run one after the other, and halt.
  obtain ⟨t, hle, hrun⟩ := load.seq hy
  refine ⟨t + 1, ?_, by beta_reduce; omega⟩
  beta_reduce
  rw [← ht]
  exact hrun.executes total
```

Is `4 * N + 8` instructions fast? That depends on how the input is written. Polynomial time is
measured in the length of the input, and a number is much shorter in binary than in _unary_, where
`N` is written as `N` copies of the same symbol:

```lean
open Turing.MultiTapeTM in
example :
    (encUnary 100).length = 100 ∧ (encNat 100).length = 7 := by
  decide
```

If the input is in unary, the program takes a number of instructions linear in the input length. A
Turing machine can simulate it in polynomial time, by a general theorem of the library,
{name}`Cslib.WordRAM.Program.ComputesInTime.turingComputableInPolyTime`. Its conclusion is the
notion of polynomial time from the chapter {ref "polynomial-time"}[NP-Completeness]:

```lean
open Turing.MultiTapeTM in
example :
    ComputableInPolyTime (fun N => ∑ k ∈ Finset.range N, k)
      encUnary encNat := by
  refine Program.ComputesInTime.turingComputableInPolyTime
    (T := fun s => 4 * s + 8) (size := id) (k := 2)
    checkedOp_polyTime ?_ ?_ ?_
    (sumProgram_computes.mono (fun _ _ => le_rfl) ?_)
  · -- The number of instructions is polynomial in `N`.
    growth_poly
  · -- `N` is polynomial in the length of the input.
    exact PolyBounded.self.mono fun N => by simp
  · -- The input word can be computed in polynomial time.
    fun_prop
  · -- Words of about `2 * log N` bits can hold the sum.
    intro N w hw
    refine Fits.mono (fits_of_lt_pow ?_) hw
    have := Finset.sum_le_card_nsmul (Finset.range N) id N
      fun k hk => (Finset.mem_range.mp hk).le
    simp only [Finset.card_range, smul_eq_mul, id] at this ⊢
    nlinarith
```

If the input is in binary, the second of the four steps fails: `N` can be exponentially large
compared to the number of its digits, and so can the running time of our program. This is a fact
about the program, not about the function. The sum equals `N * (N - 1) / 2`, which takes only a few
arithmetic instructions to compute. When you read a bound on the number of instructions, always
check what it is measured in.

There is also a theorem in the other direction. Every function from inputs to numbers that a Turing
machine computes in polynomial time is computed by a word RAM program in polynomially many
instructions ({name}`Turing.MultiTapeTM.ComputableInPolyTime.exists_wordRAM_nat`). There, the input
bits are given one per word, and the word size must be above a polynomial threshold, since the
whole output is returned in one word.

# Where to Go Next
%%%
tag := "word-ram-next"
%%%

* *A complete algorithm.* The chapter {ref "algorithms-wordram"}[Verified Algorithms] states and
  uses the running-time theorem for binary search in a sorted array.
* *Loops over memory.* {name}`Cslib.WordRAM.ArraySum.exec` is a close relative of this chapter's
  theorem. It adds up the words of an array, and also shows that memory is unchanged.
* *Larger programs.* Choosing registers by hand soon becomes tedious. For larger programs, the
  library prefers a higher-level language, `Memory.Prog`, whose operations read, write and allocate
  memory. {name}`Cslib.WordRAM.Realization.Realizes` states that such a program can be carried
  out on the machine, and the tactic `realize` proves statements of this kind.
* *Recursion.* The notation `proc[...]` writes recursive procedures, which are compiled to programs
  that keep a stack in memory. {name}`Cslib.Algorithms.WordRAM.RecursiveFibonacci.executes` is a
  small example with two recursive calls.
* *Randomness.* The instruction `d ← rand s` draws a random number.
  {name}`Cslib.WordRAM.evalRand` runs a program for a limited number of steps and gives the
  probability distribution of the results, some of which may still be running.
* *More algorithms.* The [algorithms guide][algorithms-guide] lists verified programs for sorting,
  graphs, strings and more.

The [Word RAM guide][wordram-guide] lists the main modules about the machine itself.

[algorithms-guide]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Algorithms/WordRAM/AGENTS.md
[wordram-guide]: https://github.com/cslib-community/cslib-frontier/blob/main/CslibFrontier/Computability/WordRAM/AGENTS.md
