/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The bit allocation of the IMBE speech coder

The Project 25 full-rate vocoder codes a frame of speech in 88 bits. The number `L` of spectral
amplitudes changes from frame to frame, between 9 and 56, and with it the number of bits for each
quantized coefficient. This module has the tables of the standard for these numbers of bits.

## Main definitions

* `Cslib.IMBE.bandCount`: the number of voicing decisions, equations (34) and (48).
* `Cslib.IMBE.blockLength`: the lengths of the six blocks of amplitudes, Annex J.
* `Cslib.IMBE.gainBits`, `Cslib.IMBE.higherBits`: the bits for each coefficient, Annexes F and G.
* `Cslib.IMBE.gainBit`, `Cslib.IMBE.higherBit`: the bits of one coefficient.

## Main results

* `Cslib.IMBE.amplitude_bits`: the amplitudes of every frame use exactly `79 - K` bits, as in
  Table 1, where `K` is the number of voicing decisions.
* `Cslib.IMBE.eq_blockLength_iff`: the block lengths are the only solution of equations (58) and
  (59).

## References

* [TIA, *Project 25 Vocoder Description*, ANSI/TIA-102.BABA][TIA102BABA], Section 5.2 (p. 18),
  Sections 6.1 and 6.3 (pp. 23-32), Annexes F and G (pp. 71-93), Annex J (p. 97) and the example
  in Section 10 (pp. 51-53). Equation (64) does not agree with the order of the coefficients in
  Section 6.3.2 and Annex G, as explained at `higherBit`.
-/

@[expose] public section

open Finset

namespace Cslib.IMBE

/-- The number `K` of voicing decisions in a frame with `L` amplitudes, equations (34)
and (48). -/
def bandCount (L : ℕ) : ℕ := if L ≤ 36 then (L + 2) / 3 else 12

/-- The lengths of the six blocks of amplitudes. The standard has a table, Annex J. This formula was
compared with all its rows outside Lean. -/
def blockLength (L : ℕ) (i : Fin 6) : ℕ := (L + i) / 6

/-- Equation (58): the blocks contain all the amplitudes. This is Hermite's identity. -/
theorem sum_blockLength (L : ℕ) : ∑ i, blockLength L i = L := by
  have h := Int.sum_range_add_ediv (L : ℤ) (n := 6) (by norm_num)
  change ∑ i : Fin 6, (L + i) / 6 = L
  rw [Fin.sum_univ_eq_sum_range (fun i => (L + i) / 6) 6]
  exact_mod_cast h

/-- The lengths are the only solution of equations (58) and (59): they do not decrease, they are
between `L / 6` rounded down and `L / 6` rounded up, and their sum is `L`. -/
theorem eq_blockLength_iff {L : ℕ} {J : Fin 6 → ℕ} :
    J = blockLength L ↔
      ∑ i, J i = L ∧ Monotone J ∧ L / 6 ≤ J 0 ∧ J 5 ≤ (L + 5) / 6 := by
  constructor
  · rintro rfl
    refine ⟨sum_blockLength L, fun i j h => ?_, le_rfl, le_rfl⟩
    exact Nat.div_le_div_right (Nat.add_le_add_left h L)
  rintro ⟨hsum, hmono, hlo, hhi⟩
  rw [Fin.sum_univ_six] at hsum
  have h0 := hmono (show (0 : Fin 6) ≤ 1 by decide)
  have h1 := hmono (show (1 : Fin 6) ≤ 2 by decide)
  have h2 := hmono (show (2 : Fin 6) ≤ 3 by decide)
  have h3 := hmono (show (3 : Fin 6) ≤ 4 by decide)
  have h4 := hmono (show (4 : Fin 6) ≤ 5 by decide)
  funext i
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ L = 6 * q + r :=
    ⟨L / 6, L % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod L 6).symm⟩
  fin_cases i <;> simp only [blockLength, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    interval_cases r <;> omega

/-- The bits for the elements 2 to 6 of the transformed gain vector, Annex F. The first row is for 9
amplitudes. -/
def gainBitsTable : List (List ℕ) :=
  [[10, 9, 9, 9, 9], [9, 9, 8, 8, 8], [8, 8, 8, 7, 7], [8, 7, 7, 7, 7], [7, 7, 7, 6, 6],
  [7, 6, 6, 6, 6], [7, 6, 6, 6, 5], [6, 6, 6, 5, 5], [6, 6, 5, 5, 5], [6, 5, 5, 5, 5],
  [6, 5, 5, 4, 4], [6, 5, 5, 4, 4], [5, 5, 5, 4, 4], [5, 5, 4, 4, 4], [5, 4, 4, 4, 4],
  [5, 4, 4, 4, 4], [5, 4, 4, 4, 3], [5, 4, 4, 3, 3], [5, 4, 4, 3, 3], [4, 4, 4, 3, 3],
  [4, 4, 4, 3, 3], [4, 4, 4, 3, 3], [4, 4, 3, 3, 3], [4, 4, 3, 3, 3], [4, 3, 3, 3, 3],
  [4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [4, 3, 3, 3, 3], [4, 3, 3, 3, 2], [4, 3, 3, 3, 2],
  [4, 3, 3, 3, 2], [4, 3, 3, 3, 2], [4, 3, 3, 2, 2], [4, 3, 3, 2, 2], [4, 3, 3, 2, 2],
  [4, 3, 3, 2, 2], [4, 3, 3, 2, 2], [3, 3, 3, 2, 2], [3, 3, 3, 2, 2], [3, 3, 3, 2, 2],
  [3, 3, 3, 2, 2], [3, 3, 3, 2, 2], [3, 3, 3, 2, 2], [3, 3, 2, 2, 2], [3, 3, 2, 2, 2],
  [3, 3, 2, 2, 2], [3, 3, 2, 2, 2], [3, 3, 2, 2, 2]]

/-- The bits for the higher order coefficients in the order of transmission, Annex G. The first row
is for 9 amplitudes. -/
def higherBitsTable : List (List ℕ) :=
  [[9, 8, 7],
  [9, 7, 6, 5],
  [9, 7, 6, 5, 4],
  [8, 7, 6, 5, 4, 3],
  [7, 7, 6, 5, 4, 3, 3],
  [7, 7, 5, 4, 4, 3, 4, 3],
  [6, 7, 5, 4, 4, 3, 3, 3, 3],
  [6, 6, 5, 4, 4, 3, 3, 3, 3, 2],
  [5, 5, 5, 4, 4, 4, 3, 3, 2, 3, 2],
  [5, 4, 5, 5, 4, 3, 3, 3, 3, 2, 2, 2],
  [5, 4, 5, 4, 4, 3, 3, 3, 3, 2, 3, 2, 1],
  [5, 4, 5, 4, 4, 3, 3, 2, 3, 2, 1, 3, 2, 1],
  [4, 4, 5, 4, 4, 3, 3, 2, 2, 3, 2, 1, 3, 2, 1],
  [4, 4, 4, 4, 4, 3, 2, 3, 2, 2, 3, 2, 1, 2, 2, 1],
  [4, 3, 4, 4, 3, 4, 3, 2, 3, 2, 2, 2, 2, 1, 2, 2, 1],
  [4, 3, 3, 4, 3, 3, 3, 3, 2, 3, 2, 1, 2, 2, 1, 2, 2, 1],
  [4, 3, 3, 4, 3, 3, 3, 3, 2, 3, 2, 1, 2, 2, 1, 2, 1, 1, 1],
  [4, 3, 3, 4, 3, 3, 3, 2, 2, 3, 2, 1, 2, 2, 1, 1, 2, 2, 1, 1],
  [4, 3, 2, 4, 3, 2, 3, 2, 2, 3, 2, 2, 1, 2, 2, 1, 1, 2, 2, 1, 1],
  [4, 3, 2, 4, 3, 2, 3, 2, 2, 2, 3, 2, 1, 1, 2, 2, 1, 1, 2, 1, 1, 1],
  [3, 3, 2, 4, 3, 2, 2, 3, 2, 2, 2, 3, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1],
  [3, 3, 2, 2, 3, 3, 2, 2, 3, 2, 2, 1, 3, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1],
  [3, 3, 2, 2, 3, 3, 2, 2, 3, 2, 2, 1, 2, 2, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1],
  [3, 3, 2, 2, 3, 3, 2, 2, 3, 2, 2, 1, 2, 2, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 0],
  [3, 3, 2, 2, 3, 3, 2, 2, 3, 2, 1, 1, 2, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1],
  [3, 2, 2, 2, 3, 2, 2, 2, 3, 2, 2, 1, 1, 2, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 0],
  [3, 2, 2, 2, 3, 2, 2, 2, 2, 3, 2, 1, 1, 1, 2, 2, 1, 1, 1, 2, 1, 1, 1, 0, 2, 1, 1, 1, 0],
  [3, 2, 2, 2, 1, 3, 2, 2, 2, 1, 3, 2, 1, 1, 1, 2, 2, 1, 1, 1, 2, 1, 1, 1, 0, 2, 1, 1, 1, 0],
  [3, 2, 2, 2, 1, 3, 2, 2, 2, 2, 3, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0],
  [3, 2, 2, 2, 1, 3, 2, 2, 2, 1, 3, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0],
  [3, 2, 2, 2, 1, 3, 2, 2, 2, 1, 3, 2, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0, 2, 1, 1, 1,
    0, 0],
  [3, 2, 2, 2, 1, 3, 2, 2, 1, 1, 3, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0, 2, 1, 1,
    1, 0, 0],
  [3, 2, 2, 1, 1, 3, 2, 2, 2, 1, 1, 3, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0, 2, 1,
    1, 1, 0, 0],
  [3, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 1, 1, 1, 0, 0, 2,
    1, 1, 1, 0, 0],
  [3, 2, 2, 2, 1, 1, 3, 2, 2, 2, 1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 2, 1, 1, 1, 0, 0, 2,
    1, 1, 1, 1, 0, 0],
  [3, 2, 2, 1, 1, 1, 3, 2, 2, 2, 1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 2, 1, 1, 1, 1, 0, 0,
    2, 1, 1, 1, 1, 0, 0],
  [3, 2, 2, 1, 1, 1, 3, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 2, 1, 1, 1, 1, 0,
    0, 2, 1, 1, 1, 1, 0, 0],
  [3, 2, 2, 1, 1, 1, 3, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 2, 1, 1, 1, 1,
    0, 0, 2, 1, 1, 1, 1, 0, 0],
  [3, 2, 2, 1, 1, 1, 3, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 2, 1, 1, 1,
    1, 0, 0, 2, 1, 1, 1, 0, 0, 0],
  [3, 2, 2, 1, 1, 1, 1, 3, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 2, 1, 1,
    1, 0, 0, 0, 2, 1, 1, 1, 0, 0, 0],
  [3, 2, 2, 1, 1, 1, 1, 3, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 0, 2, 1, 1,
    1, 0, 0, 0, 2, 1, 1, 1, 1, 0, 0, 0],
  [3, 2, 2, 1, 1, 1, 1, 3, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 0, 2, 1, 1,
    1, 1, 0, 0, 0, 2, 1, 1, 1, 0, 0, 0, 0],
  [3, 2, 2, 1, 1, 1, 1, 3, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 0, 0, 2, 1,
    1, 1, 1, 0, 0, 0, 2, 1, 1, 1, 1, 0, 0, 0],
  [3, 2, 1, 1, 1, 1, 1, 3, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 0, 0, 2,
    1, 1, 1, 1, 0, 0, 0, 2, 1, 1, 1, 1, 0, 0, 0],
  [3, 2, 1, 1, 1, 1, 1, 3, 2, 2, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 0, 0,
    2, 1, 1, 1, 1, 0, 0, 0, 2, 1, 1, 1, 0, 0, 0, 0],
  [3, 2, 2, 1, 1, 1, 1, 0, 3, 2, 2, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 0,
    0, 2, 1, 1, 1, 1, 0, 0, 0, 2, 1, 1, 1, 0, 0, 0, 0],
  [3, 2, 2, 1, 1, 1, 1, 0, 3, 2, 2, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 0,
    0, 2, 1, 1, 1, 0, 0, 0, 0, 2, 1, 1, 1, 1, 0, 0, 0, 0],
  [3, 2, 2, 1, 1, 1, 1, 0, 3, 2, 2, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 0, 0,
    0, 2, 1, 1, 1, 1, 0, 0, 0, 0, 2, 1, 1, 1, 0, 0, 0, 0, 0]]

/-- The bits for the elements 2 to 6 of the transformed gain vector of a frame. There are none
unless `L` is between 9 and 56, the range of the standard. -/
def gainBits (L : ℕ) : List ℕ := if 9 ≤ L then gainBitsTable.getD (L - 9) [] else []

/-- The bits for the higher order coefficients of a frame, in the order of transmission. There are
none unless `L` is between 9 and 56, the range of the standard. -/
def higherBits (L : ℕ) : List ℕ := if 9 ≤ L then higherBitsTable.getD (L - 9) [] else []

/-! ### The bits of a coefficient -/

/-- The bits of the element `m` of the transformed gain vector, Annex F. It is zero for `m = 0`: the
first element has a quantizer of its own, with 6 bits. -/
def gainBit (L : ℕ) (m : Fin 6) : ℕ := if m = 0 then 0 else (gainBits L).getD (m - 1) 0

/-- The bits of the coefficient `k` of the block `i`, with `k` from zero, Annex G. It is zero for
`k = 0`: the first coefficient of a block is coded with the gains.

Equation (64) gives the number of a coefficient in the order of transmission as
`m = 6 + k + ∑ n < i, J n`, which counts the first coefficient of each block. The order in Section
6.3.2 and in Annex G does not, so that `m = 7 + k - i + ∑ n < i, J n`. Table 7 also follows this
order. The place in the list is `m - 8`, with `i` and `k` from zero. -/
def higherBit (L : ℕ) (i : Fin 6) (k : Fin (blockLength L i)) : ℕ :=
  if (k : ℕ) = 0 then 0 else
    (higherBits L).getD (∑ n with n < i, (blockLength L n - 1) + (k - 1)) 0

/-- The higher order coefficients, block by block, have the bits of the list in its order. -/
private example : ∀ L ∈ List.range' 9 48, (List.finRange 6).flatMap (fun i =>
    ((List.finRange (blockLength L i)).filter fun k => k.val ≠ 0).map (higherBit L i)) =
      higherBits L := by decide +kernel

/-- The bits in Table 6, the example with 16 amplitudes. -/
private example : (List.finRange 6).map (gainBit 16) = [0, 6, 6, 6, 5, 5] := by decide +kernel

/-- The bits in Table 7, the example with 16 amplitudes. -/
private example : (List.finRange 6).flatMap (fun i =>
    ((List.finRange (blockLength 16 i)).filter fun k => k.val ≠ 0).map (higherBit 16 i)) =
      [6, 6, 5, 4, 4, 3, 3, 3, 3, 2] := by decide +kernel

/-- The places of the higher order coefficients in a block: all but the first. -/
def higherIndices (L : ℕ) (i : Fin 6) : Finset (Fin (blockLength L i)) :=
  univ.filter fun k => (k : ℕ) ≠ 0

/-- **The bit budget** of Table 1. The first gain has 6 bits. With the other gains and the higher
order coefficients, the spectral amplitudes of every frame have exactly `79 - K` bits. -/
theorem amplitude_bits {L : ℕ} (h9 : 9 ≤ L) (h56 : L ≤ 56) :
    6 + (∑ m with m ≠ 0, gainBit L m) + (∑ i, ∑ k ∈ higherIndices L i, higherBit L i k) +
      bandCount L = 79 := by
  have : ∀ L ∈ List.range' 9 48, 6 + (∑ m with m ≠ 0, gainBit L m) +
      (∑ i, ∑ k ∈ higherIndices L i, higherBit L i k) + bandCount L = 79 := by decide +kernel
  exact this L (by simp; omega)

end Cslib.IMBE
