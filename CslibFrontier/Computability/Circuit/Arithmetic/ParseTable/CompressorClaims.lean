/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ClaimColumns
public import CslibFrontier.Computability.WordRAM.Trace.BinaryJobs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Public exponent claims and independent private completions

For a fixed history and assignment of shared bits, a private job rejects its hidden
assignment or returns the exponent vector of its local monomial. The public path
guesses one vector per position and adds the exponents. Partitioning the hidden
assignments by these guesses gives precisely the weighted private completion count.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14, checking the private counts][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims

/-- An exponent for each scalar, supplied in a fixed-width word. -/
abbrev Claim (scalars width : ℕ) := Fin scalars → Fin (2 ^ width)

/-- Number of hidden witnesses that accept the local job and verify the claimed vector. -/
noncomputable def multiplicity {G A : Type*} (test : A → Option G) (claim : G) : ℕ :=
  Nat.card {x : A // test x = some claim}

/-- Summing a weight over successful local assignments can be done by publicly claiming
the label and independently counting the private witnesses that verify it. -/
theorem sum_by_claim {G A R : Type*} [Fintype G] [Fintype A] [Semiring R]
    (test : A → Option G) (weight : G → R) :
    ∑ x, (test x).elim 0 weight = ∑ g, (multiplicity test g : R) * weight g := by
  classical
  rw [← Fintype.sum_fiberwise' test (fun g => g.elim 0 weight), Fintype.sum_option]
  simp [multiplicity, Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- Tally obtained by adding all local exponents of each compressor scalar. -/
@[expose] def totals {P : Type*} [Fintype P] {k bits : ℕ} (claims : P → Claim k bits)
    (i : Fin k) : ℕ :=
  ∑ j, (claims j i).val

/-- Even the maximal public guesses fit if the counter holds the number of positions
times the maximum single exponent. This bound includes rejected guesses. -/
theorem totals_le {P : Type*} [Fintype P] {k bits : ℕ} (claims : P → Claim k bits) (i : Fin k) :
    totals claims i ≤ Fintype.card P * (2 ^ bits - 1) := by
  simpa [totals] using Finset.sum_le_card_nsmul Finset.univ (fun j => (claims j i).val)
    (2 ^ bits - 1) (fun j _ => Nat.le_sub_one_of_lt (claims j i).isLt)

end Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims
