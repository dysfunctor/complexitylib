/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Regularity

/-! # Collected result: critical-index regularity lemma for halfspaces -/

register_result "halfspace-critical-index-regularity" where
  title := "Regularity lemma for halfspaces via the critical index"
  topic := "circuit complexity"
  sources := [
    { paper := DiakonikolasGopalanJaiswalServedioViola2010,
      theorem := "Definition 5.1, Lemma 5.5, Lemma 5.8 and the case distinction of Theorems 5.3 \
        and 5.4",
      locator := "§5, pp. 18–22 (arXiv:0902.3757v1)" },
    { paper := Servedio2007,
      theorem := "Lemma 4.5 and the case distinction IIa/IIb",
      locator := "§4, Case II, pp. 9–13 of the author-hosted journal version (paginated 1–30)" }
  ]
  theorems := [
    Cslib.Circuits.Boolean.WeightedThreshold.Regularity.ltf_regularity_param,
    Cslib.Circuits.Boolean.WeightedThreshold.Regularity.ltf_regularity
  ]
  review := .recorded
  reviewNote := "Awaiting an independent non-author source check. The numbering in the published \
    SIAM J. Comput. version of DiakonikolasGopalanJaiswalServedioViola2010 was not compared with \
    arXiv:0902.3757v1; not human review."
  scope := "For weights non-increasing in absolute value, split into a head of K and a tail of \
    n - K coordinates, 0 < τ² ≤ 1 and t > 0: either the τ-critical index k* is below K and every \
    weight from k* on satisfies w_j² ≤ τ² σ_{k*}², or outside a set of heads of density at most \
    2^(-⌊(K - M)/m⌋), with m = ⌈log(4/τ²)/τ²⌉ and M = ⌈log(4t²/τ²)/τ²⌉, the restriction of ltfEval \
    to the tail differs from a constant on at most a 1/(4t²) fraction of the inputs. \
    Deviations: neither source states this as one numbered theorem, it is the case distinction \
    inside their proofs; heads are 2-lacunary instead of 3-lacunary and K is arbitrary instead of \
    the source's L(ε), whose instantiation is not formalized; the critical index is n instead of \
    ∞ if no index qualifies; inputs are bits, uniformly distributed. Sorting the weights is left \
    to the caller. Theorems 5.3 and 5.4 themselves (bounded independence fools halfspaces) and \
    the low-weight approximator of Servedio2007 are not proved."
