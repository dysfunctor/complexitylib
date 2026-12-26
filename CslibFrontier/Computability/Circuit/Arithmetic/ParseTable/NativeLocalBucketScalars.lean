/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyNeighbors

/-!
# Binary scalar expressions and the incoming carry of a lane

The public words of the original cursor-zero bucket head are elementary arithmetic in a few
binary scalars. `BucketExpr n` is that arithmetic over a bank of `n` scalars: literals, bank
entries, sums, truncated differences, products, minima, a zero test and the `0/1` indicators of
`≤` and `=`. Every fixed expression is polynomial-time in binary once its bank is. The widths of
the physical clock at the row bus `115` and the initial registers of the physical relay layout
are such expressions, over any bank.

The only non-elementary scalar of a head is the carry index of its lane (`Neighbors.carry`).
`laneCarry h l` finds it by a bounded search over the `h` cursor positions.

## Main definitions

* `Recipe.BucketExpr`, `Recipe.BucketExpr.eval`: scalar expressions and their values.
* `Recipe.BucketExpr.rowWidth`, `Recipe.BucketExpr.probeWidth`, `Recipe.BucketExpr.tickWidth`,
  `Recipe.BucketExpr.memoryWidth`, `Recipe.BucketExpr.cells`, `Recipe.BucketExpr.portSize`: the
  widths of the physical clock at the row bus `115`, as expressions.
* `Recipe.BucketExpr.physicalRelay`: the initial registers of the physical relay layout.
* `Recipe.laneCarry`: the least carry index of a lane, by bounded search.

## Main results

* `Recipe.BucketExpr.eval_polyTime`: a fixed expression is polynomial-time in binary.
* `Recipe.laneCarry_eq`: the search returns `Neighbors.carry` at a positive lane, and `0` at
  lane zero.
* `Recipe.laneCarry_polyTime`: the search is polynomial-time, from a unary height and a binary
  lane, with a binary result.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.WordRAM.RegisterTrace.Compiler.Butterfly

/-- An arithmetic expression over a bank of `n` natural-number scalars. -/
inductive BucketExpr (n : ℕ) where
  /-- A fixed natural number. -/
  | lit (value : ℕ)
  /-- An entry of the bank. -/
  | var (i : Fin n)
  /-- A sum. -/
  | add (a b : BucketExpr n)
  /-- A truncated difference. -/
  | sub (a b : BucketExpr n)
  /-- A product. -/
  | mul (a b : BucketExpr n)
  /-- A minimum. -/
  | min (a b : BucketExpr n)
  /-- `a` when the test `c` is zero, else `b`. -/
  | ifZero (c a b : BucketExpr n)
  /-- The indicator of `a ≤ b`. -/
  | leBit (a b : BucketExpr n)
  /-- The indicator of `a = b`. -/
  | eqBit (a b : BucketExpr n)

namespace BucketExpr

variable {n : ℕ}

/-- The value of an expression on a bank of scalars. -/
@[expose] def eval (b : Fin n → ℕ) : BucketExpr n → ℕ
  | lit v => v
  | var i => b i
  | add x y => x.eval b + y.eval b
  | sub x y => x.eval b - y.eval b
  | mul x y => x.eval b * y.eval b
  | min x y => Min.min (x.eval b) (y.eval b)
  | ifZero c x y => if c.eval b = 0 then x.eval b else y.eval b
  | leBit x y => (decide (x.eval b ≤ y.eval b)).toNat
  | eqBit x y => (decide (x.eval b = y.eval b)).toNat

instance : Add (BucketExpr n) := ⟨add⟩
instance : Sub (BucketExpr n) := ⟨sub⟩
instance : Mul (BucketExpr n) := ⟨mul⟩
instance (m : ℕ) : OfNat (BucketExpr n) m := ⟨lit m⟩

@[simp] theorem eval_add (b : Fin n → ℕ) (x y : BucketExpr n) :
    (x + y).eval b = x.eval b + y.eval b := rfl

@[simp] theorem eval_sub (b : Fin n → ℕ) (x y : BucketExpr n) :
    (x - y).eval b = x.eval b - y.eval b := rfl

@[simp] theorem eval_mul (b : Fin n → ℕ) (x y : BucketExpr n) :
    (x * y).eval b = x.eval b * y.eval b := rfl

@[simp] theorem eval_ofNat (b : Fin n → ℕ) (m : ℕ) :
    (OfNat.ofNat m : BucketExpr n).eval b = m := rfl

/-! ### The physical relay layout at the row bus `115` -/

/-- The register row width `(115 + 2) * k + (w + 1)`. -/
@[expose] def rowWidth (k w : BucketExpr n) : BucketExpr n := (115 + 2) * k + (w + 1)

/-- `EventOutput.probeWidth w`, the probe width `(w + 1) + w + 1`. -/
@[expose] def probeWidth (w : BucketExpr n) : BucketExpr n := ((w + 1) + w) + 1

/-- `Clock.tickWidth 115 k w`, the width of a tick row. -/
@[expose] def tickWidth (k w : BucketExpr n) : BucketExpr n := rowWidth k w + (probeWidth w + 3)

/-- `Clock.memoryWidth h low w`, the width of a memory row. -/
@[expose] def memoryWidth (h low w : BucketExpr n) : BucketExpr n :=
  (w + 1 + (h + low)) + ((w + 1 + (w + w)) + 1)

/-- `SlotDirection.cells h low`, for `rows = 2 ^ low`. -/
@[expose] def cells (h low rows : BucketExpr n) : BucketExpr n := ((h + low) * (h + low) + 1) * rows

/-- `PhysicalBucket.inputPortSize h low 115 k w`, the size of one port, for `rows = 2 ^ low`. -/
@[expose] def portSize (h low k w rows : BucketExpr n) : BucketExpr n :=
  (cells h low rows + h) * (tickWidth k w + memoryWidth h low w)

/-- The 25 registers of `RelayScan.initial` of the physical relay layout
`RelayScan.physical cursor low width base` at the row bus `115`, with
`width = tickWidth k w + memoryWidth h low w` and `rows = 2 ^ low`. Register `14` is the port
size. -/
@[expose] def physicalRelay (h low k w cursor rows base : BucketExpr n) : Fin 25 → BucketExpr n :=
  let port := portSize h low k w rows
  ![0, tickWidth k w + memoryWidth h low w, rows, h + low, cells h low rows, cursor, low, 0, 0, 0,
    0, 0, .ifZero cursor (h - 1) (cursor - 1), 0, port, base + 0 * port, base + 1 * port,
    base + (2 + 0) * port, base + (2 + 1) * port, 1, 1, 0, 0, 0, 0]

section PolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- **A fixed expression is polynomial-time** in binary, on a bank whose entries are. -/
theorem eval_polyTime {base : α → Fin n → ℕ}
    (hbase : ∀ i, ComputableInPolyTime (fun a => base a i) input encNat) :
    ∀ e : BucketExpr n, ComputableInPolyTime (fun a => e.eval (base a)) input encNat
  | lit v => const v
  | var i => hbase i
  | add x y => binary_add' (eval_polyTime hbase x) (eval_polyTime hbase y)
  | sub x y => binary_sub' (eval_polyTime hbase x) (eval_polyTime hbase y)
  | mul x y => binary_mul' (eval_polyTime hbase x) (eval_polyTime hbase y)
  | min x y => binary_min' (eval_polyTime hbase x) (eval_polyTime hbase y)
  | ifZero c x y => ite_decide (decide_eq' (eval_polyTime hbase c) (const 0))
      (eval_polyTime hbase x) (eval_polyTime hbase y)
  | leBit x y =>
    (ComputableInPolyTime.of_finite Bool.toNat).comp
      (binary_le' (eval_polyTime hbase x) (eval_polyTime hbase y))
  | eqBit x y =>
    (ComputableInPolyTime.of_finite Bool.toNat).comp
      (decide_eq' (eval_polyTime hbase x) (eval_polyTime hbase y))

end PolyTime

end BucketExpr

section Carry

/-- The test of the carry search: the suffix mask of length `j + 1` maps the lane `l` to its
predecessor. -/
private def carryTest (l j : ℕ) : Bool :=
  decide (l ^^^ (2 ^ (j + 1) - 1) = l - 1)

/-- The least carry index `j < h` of the lane `l`, by bounded search; `0` when there is none. -/
def laneCarry (h l : ℕ) : ℕ :=
  ((List.range h).find? (carryTest l)).getD 0

/-- **The carry search is the carry index**: at a positive lane it returns `Neighbors.carry`,
and at lane zero it returns `0`. -/
theorem laneCarry_eq {h : ℕ} (l : Layers.Lane h) :
    laneCarry h l.val = if hp : 0 < l.val then (Neighbors.carry l hp).val else 0 := by
  split
  · rename_i hp
    have spec := Nat.find_spec (Neighbors.exists_carry l hp)
    have hit : (List.range h).find? (carryTest l.val) =
        some (Nat.find (Neighbors.exists_carry l hp)) := by
      refine List.find?_eq_some_iff_getElem.mpr ⟨decide_eq_true spec.2,
        Nat.find (Neighbors.exists_carry l hp), by simpa using spec.1, by simp, ?_⟩
      intro j hj
      simp only [List.getElem_range, Bool.not_eq_eq_eq_not, Bool.not_true, carryTest,
        decide_eq_false_iff_not]
      exact fun he => Nat.find_min (Neighbors.exists_carry l hp) hj
        ⟨hj.trans spec.1, he⟩
    rw [laneCarry, hit]
    rfl
  · rename_i hp
    have hl : l.val = 0 := by omega
    unfold laneCarry
    rw [List.find?_eq_none.mpr (show ∀ j ∈ List.range h, ¬carryTest l.val j = true from ?_)]
    · rfl
    · intro j _
      have pos : 0 < 2 ^ (j + 1) - 1 := by
        have := Nat.one_lt_two_pow (n := j + 1) (by omega)
        omega
      simp only [carryTest, hl, Nat.zero_xor, Nat.zero_sub, decide_eq_true_eq]
      omega

variable {α : Type} {input : α ↪ List Bool}

/-- **The carry search is polynomial-time**, from a unary height and a binary lane, with a
binary result. -/
theorem laneCarry_polyTime {h l : α → ℕ} (hh : ComputableInPolyTime h input encUnary)
    (hl : ComputableInPolyTime l input encNat) :
    ComputableInPolyTime (fun a => laneCarry (h a) (l a)) input encNat := by
  have hlane : ComputableInPolyTime (fun p : α × ℕ => l p.1) (encProd input encUnary) encNat :=
    hl.comp (fst input encUnary)
  have hpow : ComputableInPolyTime (fun p : α × ℕ => 2 ^ (p.2 + 1))
      (encProd input encUnary) encNat :=
    binary_two_pow.comp (unary_add' (snd input encUnary) (const 1))
  have htest : ComputableInPolyTime (fun p : α × ℕ => carryTest (l p.1) p.2)
      (encProd input encUnary) encBool :=
    decide_eq' (binary_xor' hlane (binary_sub' hpow (const 1))) (binary_sub' hlane (const 1))
  have hfind := findWithInput (test := fun a j => carryTest (l a) j) (range.comp hh) htest
  exact unary_to_binary.comp (optionGetDWithInput hfind (const 0))

end Carry

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
