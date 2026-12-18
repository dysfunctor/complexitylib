/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import Mathlib.Tactic.FailIfNoProgress

/-!
# Ordinary-import clients for `PolyTime.Rat.Sum`

Concrete round-trip and malformed-input checks for `Decoder.rat`, mixed-sign rational summation
(`(-1 / 2) + (1 / 3) = -1 / 6`), unary rational encodings and reduced quotients, binary/list
extrema, and polynomial-time compositions via `fun_prop`.
-/

namespace CslibFrontierTests.PolyTimeRatSum

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Total rational decoder on mixed-sign and boundary words -/

example :
    Decoder.rat.decode (encRat (-1 / 2 : ℚ)) = -1 / 2 ∧
    Decoder.rat.decode (encRat (1 / 3 : ℚ)) = 1 / 3 ∧
    Decoder.rat.decode (encRat (-1 / 6 : ℚ)) = -1 / 6 ∧
    Decoder.rat.decode (encRat (0 : ℚ)) = 0 := by
  decide +kernel

example :
    (Decoder.list Decoder.rat).decode (encList encRat [-1 / 2, 1 / 3]) = [-1 / 2, 1 / 3] ∧
    ((Decoder.list Decoder.rat).decode (encList encRat [-1 / 2, 1 / 3])).sum = -1 / 6 := by
  decide +kernel

-- Boundary words: empty word, zero denominator, and unreduced fraction all decode totally.
example :
    Decoder.rat.decode [] = 0 ∧
    Decoder.rat.decode (encProd encIntBin encNat (3, 0)) = 0 ∧
    Decoder.rat.decode (encProd encIntBin encNat (-2, 4)) = -1 / 2 ∧
    Decoder.rat.decode (encProd encIntBin encNat (0, 5)) = 0 := by
  decide +kernel

/-! ### Unary rational encoding -/

example :
    encRatUnary (-1 / 2 : ℚ) = encRatUnaryData ((true, 1), 2) ∧
    (encRatUnary (0 : ℚ)).length = 8 ∧
    (encRatUnary (-1 / 2 : ℚ)).length = 11 ∧
    (encRatUnary (1 / 3 : ℚ)).length = 12 ∧
    (encRat (-1 / 2 : ℚ)).length ≤ (encRatUnary (-1 / 2 : ℚ)).length := by
  decide +kernel

/-! ### Polynomial-time `fun_prop` composition and negative boundary -/

example : ComputableInPolyTime (fun w : List Bool => ((Decoder.list Decoder.rat).decode w).sum)
    encBits encRat := by
  fun_prop

example : ComputableInPolyTime
    (fun p : ℚ × ℚ => (p.1.den : ℚ) / (p.2.den : ℚ))
    (encProd encRatUnary encRatUnary) encRatUnary := by
  fun_prop

-- Boundary check: binary-to-unary conversion on `ℚ` is exponential and must fail `fun_prop`.
example : ComputableInPolyTime (fun q : ℚ => q) encRat encRat := by
  fail_if_success
    have : ComputableInPolyTime (fun q : ℚ => q) encRat encRatUnary := by fun_prop
  fun_prop

end CslibFrontierTests.PolyTimeRatSum
