/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Lattice.Sublattice

/-!
# Collected results: arbitrary-rank Minkowski and Gram–Schmidt volume bounds (Paper 2 Section 2.1)
-/

register_result "sublattice-minkowski-gram-schmidt" where
  title := "Arbitrary-rank Minkowski and Gram–Schmidt volume bounds for discrete sublattices"
  topic := "cryptography"
  sources := [
    { paper := AnthropicLattices2026P02,
      theorem := "Fact 2.1(e)–(f), (h) and Lemma 2.2",
      locator := "Section 2.1, pp. 19–21 (Fact 2.1(e)–(f), (h), p. 20; Lemma 2.2, p. 21)" }
  ]
  theorems := [
    ZLattice.minimum_le_sqrt_mul_prod_gramSchmidt_rpow
  ]
  corollaries := [
    ZLattice.prod_norm_gramSchmidt_eq_of_span_eq,
    ZLattice.finrank_span_add_quotientLattice,
    ZLattice.IsSaturated.prod_norm_gramSchmidt_eq_mul,
    ZLattice.prod_norm_gramSchmidt_map_le,
    ZLattice.prod_norm_gramSchmidt_quotient_le
  ]
  review := .agentReviewed
  reviewNote := "Verified against AnthropicLattices2026P02 (commit \
    6bb031d7ecd6f25331359cd20e5d4333f389da9b, 02-search-svp-to-sis-and-lwe.pdf, SHA-256 \
    98374475fc7853a167716b524bef3ac093ca60a5c93b27e9af8b3974aaa78eb3, §2.1 pp. 19–21, Fact \
    2.1(e)–(h) p. 20, Lemma 2.2 p. 21) by independent 6-point check w5-verifier at \
    e391a116252f772a2d95ed2533b961db4c3f9498 (Sublattice.lean declarations unchanged from \
    5853be6b15692b3bc4942afdd83a0b22247de4e4; SamplePre.lean migrated to \
    ZLattice.discreteTopology_span_int): \
    https://github.com/cslib-community/cslib-frontier/pull/16806#issuecomment-7749699363 \
    (2026-12-15 UTC; 0 human reviews)."
  scope := "Formalizes arbitrary-rank Minkowski (Fact 2.1(e)) and the structural/determinant \
    inequalities of Paper 2 Section 2.1 (Fact 2.1(f), two-block determinant multiplicativity from \
    p. 19 / Fact 2.1(h), and Lemma 2.2's determinant bound) over real inner product spaces via \
    Gram–Schmidt products ∏ i, ‖gramSchmidt ℝ b i‖ (matching Fact 2.1(f) det X = \
    ∏ i ‖b*ᵢ‖ without defining a new intrinsic arbitrary-rank det/nd constant alongside full-rank \
    ZLattice.covolume). Records exact basis invariance (prod_norm_gramSchmidt_eq_of_span_eq), \
    rank additivity (finrank_span_add_quotientLattice), two-block multiplicativity over \
    saturated sublattices (IsSaturated.prod_norm_gramSchmidt_eq_mul), linear-map image bounds \
    without injectivity (prod_norm_gramSchmidt_map_le), and quotient determinant bounds \
    (prod_norm_gramSchmidt_quotient_le). Preconditions are strictly weakened where unneeded \
    ([FiniteDimensional ℝ E] omitted on prod_norm_gramSchmidt_eq_of_span_eq, \
    prod_norm_gramSchmidt_map_le, and minimum_le_sqrt_mul_prod_gramSchmidt_rpow; IsSaturated \
    omitted on finrank_span_add_quotientLattice, discreteTopology_quotientLattice, and \
    prod_norm_gramSchmidt_quotient_le; LinearIndependent ℝ b omitted on \
    prod_norm_gramSchmidt_quotient_le). Dual-basis bounds (Fact 2.1(g)), general j-block basis \
    concatenation (Fact 2.1(h)), transference (Fact 2.1(e)), λᵢ min-GS lower bounds \
    (Fact 2.1(f)), all rational polynomial-time algorithmic claims (Fact 2.1(a)–(d), Lemma 2.2 \
    algorithmic construction/lifts), and quotient basis existence with ‖B̃₁‖ ≤ ‖B̃‖ are outside \
    scope and remain open under #16720."
