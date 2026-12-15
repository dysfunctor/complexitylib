/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompressorClaims

/-!
# Multiplying exponent claims across vertices

`WidthNetwork.prod_sum_claims_eq_tally` combines the claim expansions at all vertices into
one sum over claim assignments. Both the job list and the directory tape tallies use this
identity.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.WidthNetwork

open Cslib.Circuits.Arithmetic.ParseTable.CompressorClaims

/-- A product over vertices of claim expansions is a sum over one claim per vertex of the
product of the counts times the scalar monomial of the summed exponents. -/
theorem prod_sum_claims_eq_tally {R V : Type} [CommSemiring R] [Fintype V] [DecidableEq V]
    {scalars digits : ℕ} (scalar : Fin scalars → R) (count : V → Claim scalars digits → R) :
    ∏ v, ∑ claim, count v claim * ∏ i, scalar i ^ (claim i).val =
      ∑ claims : V → Claim scalars digits,
        (∏ v, count v (claims v)) * ∏ i, scalar i ^ ∑ v, (claims v i).val := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun claims _ => ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_comm]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => Finset.prod_pow_eq_pow_sum _ _ _)

end Cslib.Circuits.Frontier.ShrinkPacking.WidthNetwork
