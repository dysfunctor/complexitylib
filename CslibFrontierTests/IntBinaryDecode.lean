/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode

/-! Total signed binary decoding, noncanonical zero, signed modular reduction boundaries,
and `fun_prop` polynomial-time synthesis. -/

open Turing.MultiTapeTM

example : decodeIntBin [] = 0 ∧ decodeIntBin [true] = 0 ∧
    decodeIntBin [true, false, false] = 0 ∧
    decodeIntBin [true, true, false, true] = -5 ∧
    decodeIntBin [false, true, false, true, false] = 5 ∧
    ((-1 : ℤ) % 64).toNat = 63 ∧ ((-65 : ℤ) % 64).toNat = 63 ∧
    ((-64 : ℤ) % 64).toNat = 0 ∧ ((65 : ℤ) % 64).toNat = 1 ∧
    ((-7 : ℤ) % 0).toNat = 0 ∧ ((7 : ℤ) % 0).toNat = 7 := by
  decide +kernel

example : ComputableInPolyTime (fun p : List Bool × List Bool =>
    decodeIntBin p.1 - decodeIntBin p.2) (encProd encBits encBits) encIntBin := by
  fun_prop

example : ComputableInPolyTime (fun p : ℤ × ℕ => (p.1 % (p.2 : ℤ)).toNat)
    (encProd encIntBin encNat) encNat := by
  fun_prop

example : ComputableInPolyTime
    (fun p : (ℤ × ℤ) × ℕ => ((p.1.1 - p.1.2) % (p.2 : ℤ)).toNat)
    (encProd (encProd encIntBin encIntBin) encNat) encNat := by
  fun_prop
