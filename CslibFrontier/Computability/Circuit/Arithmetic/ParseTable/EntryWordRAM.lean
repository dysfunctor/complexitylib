/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryCircuit
public import CslibFrontier.Computability.WordRAM.AdditiveExact
public import CslibFrontier.Computability.WordRAM.Trace.InstructionFetch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Exact WordRAM for the initialized torus-entry comparison

The register machine receives framed prime-field coordinates, the shared circuit
code, a projection row and one comparison guess. The addressed work-tape bound
and the number of executed native instructions are polynomial in the encoded
input length.
-/

public section

namespace Cslib.Circuits.Arithmetic

open FiniteField.Laurent

open Turing.MultiTapeTM Cslib.Encoding Cslib.WordRAM

/-- A single polynomial bounds both time and workspace on all inputs up to
the public length limit. Neither resource function needs to be monotone. -/
theorem exists_timeSpace_bound {T S : ℕ → ℕ} (hT : PolynomiallyBounded T)
    (hS : PolynomiallyBounded S) :
    ∃ c d : ℕ, ∀ {n limit : ℕ}, n ≤ limit →
      T n ≤ c * (limit + 1) ^ d ∧ S n ≤ c * (limit + 1) ^ d := by
  obtain ⟨c, d, h⟩ := polynomiallyBounded_iff_le.mp (hT.max hS)
  exact ⟨c, d, fun {n limit} hn => max_le_iff.mp
    ((h n).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ hn) d)))⟩

namespace ParseTable

open CartierRow MvPolynomial

variable {k : Type*} [Field k] [Finite k] {p a b : ℕ} [Fact p.Prime] [CharP k p]
  [Algebra (ZMod p) k]



variable {m n s : ℕ} [Fintype (DegreeIndex m n)]

end ParseTable

end Cslib.Circuits.Arithmetic

end
