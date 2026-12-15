/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.SiteJointLaw
public import CslibFrontier.Probability.SitePairPrice

/-!
# Distances between continuum site flags

The exterior perfect-pairing prices determine the marginal at each site and the law of the
difference between two sites. They make the site map a similarity with ratio equal to the
standard logistic root mean square
[OpenAI2026HamiltonianPermanent, Section 10.2].

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.2][OpenAI2026HamiltonianPermanent]
-/

public section

open MeasureTheory Set Filter Topology

namespace Cslib.SubspaceExpr.AdditiveSupplierValue

variable {K Z : Type} [Field K] [MetricSpace Z] {C : SiteCone Z}
  (V : AdditiveSupplierValue K C)

/-- All site distances scale by the standard logistic root mean square under the two-line
price formula. This includes pairs involving the cone tip. -/
theorem dist_siteLimit_of_pair_prices (hprice : V.HasPairPrices)
    (y z : Z) :
    dist (V.siteLimit y) (V.siteLimit z) = √(∫ x, x ^ 2 ∂Logistic.measure) * dist y z := by
  by_cases hyz : y = z
  · simp [hyz]
  obtain ⟨ν, hprob, hfst, hsnd, hν⟩ := V.exists_sitePairLaw y z _ _
    (hprice.dim_atom V y) (hprice.dim_atom V z)
  have hrec := hprice.pairRecovery V y z hyz
  exact hν.dist_siteLimit_of_price V (fun t => hfst ▸ hprice.dim_atom V y t)
    (fun t => hsnd ▸ hprice.dim_atom V z t) (dist_pos.mpr hyz) hfst hsnd (hprice y z hyz)
    (fun b => (hrec b).1) (fun b => (hrec b).2)

end Cslib.SubspaceExpr.AdditiveSupplierValue
