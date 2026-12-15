/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.CharacteristicBound
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalPorts

/-!
# The incidence-CNF lower bound in positive characteristic

The signed diagonal argument supplies the ports case over the algebraic closure of the
prime field. The characteristic transfer combines this with the no-ports dictionary bound
and specializes the resulting estimate uniformly to all fields of that characteristic.
-/

public section

namespace Cslib.Circuits.IncidenceCNF

/-- There is one positive exponent and one threshold for all fields of a fixed prime characteristic.
For the incidence CNF on `N = n + n.choose 2` variables, every syntactically multilinear
arithmetic circuit computing its multilinear extension has size at least `2 ^ (N ^ δ)`
for all sufficiently large `n`. -/
theorem exists_uniform_rpow_le_size_charP (p : ℕ) [Fact p.Prime] :
    ∃ δ > 0, UniformSMLBound p δ :=
  exists_uniform_rpow_le_size_of_diagonal (AlgebraicClosure (ZMod p)) p
    Arithmetic.ParseTable.NativeLocalJob.signed_diagonal_of_prime_ports

/-- The uniform bound specialized to characteristic two. -/
theorem exists_uniform_rpow_le_size_charTwo : ∃ δ > 0, UniformSMLBound 2 δ :=
  exists_uniform_rpow_le_size_charP 2

end Cslib.Circuits.IncidenceCNF
