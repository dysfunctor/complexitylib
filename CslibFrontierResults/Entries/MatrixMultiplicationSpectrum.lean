/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Triangle
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.DirectSum
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Perimeter

/-! # The spectrum of matrix multiplication -/

register_result "matrix-multiplication-seven-products" where
  title := "Seven bilinear products for two-by-two matrix multiplication"
  topic := "algebraic complexity"
  sources := [
    { paper := Strassen1969, theorem := "Products I–VII and output formulas",
      locator := "§2, pp. 354–355, DOI 10.1007/BF02165411" }
  ]
  theorems := [Cslib.Tensor.rank_seven_mm_two_iff]
  corollaries := [Cslib.Tensor.mul_mul_le_of_rank_mm,
    Cslib.Circuits.Arithmetic.MatrixMultiplication.omega_eq_three_iff]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer semiring_audit checked all seven products and \
    four output formulas against Strassen (1969), §2, pp. 354–355."
  scope := "Strassen supplies the construction direction with scalar blocks. Lean verifies \
    the three linear maps over a commutative semiring where one has an additive inverse. \
    The converse, the rectangular obstruction and the classification of exponent three \
    for nontrivial semirings are library deductions. The exponent counts all gates in \
    division-free formal circuits. Seven counts bilinear products alone."

register_result "matrix-multiplication-rank-exponent" where
  title := "The exponent of matrix multiplication equals its rank exponent"
  topic := "algebraic complexity"
  sources := [
    { paper := BurgisserClausenShokrollahi1997, theorem := "Proposition (15.1)",
      locator := "Chapter 15, §15.1, p. 376, DOI 10.1007/978-3-662-03338-8_15" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.MatrixMultiplication.omega_eq_rankExponent]
  review := .agentReviewed
  reviewNote := "Independent reviewer reviewer-codex-edemaine verified the source and model \
    in #9136 at e0ec5226d9 on 2026-11-28 for rings. The semiring extension keeps both \
    definitions and supplies a separate lower bound when one has no additive inverse."
  scope := "The source uses division-free formal operations over fields and the asymptotic \
    rank bound. Lean counts all circuit gates, including constants, over any nontrivial \
    commutative semiring. It takes the rank infimum over one square format of size at least two. \
    The proof uses block recursion in one direction and extracts rank from formal circuits \
    in arbitrarily large formats in the other."

register_result "matrix-multiplication-finite-perimeter" where
  title := "Three wire prices are bounded by the price of the rank label"
  topic := "algebraic complexity"
  sources := [
    { paper := OpenAI2026MatrixExponentNineFourths, theorem := "Three wires and a shared label",
      locator := "24 November 2026, §1.3, p. 3, displayed inequality above Figure 1" }
  ]
  theorems := [Cslib.PartyTensor.SpectralPoint.perimeter_mul_logb_le_of_rank_mm]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer formal_cat checked the displayed inequality \
    at 3344da5 against the ring statement in #17330. Codex agent semiring_audit checked the \
    same inequality for the extension to commutative semirings."
  scope := "For positive n and a rank decomposition with r terms, the perimeter times \
    log₂ n is at most the three-way unit exponent times log₂ r. The paper starts with \
    normalized additive points over a field. AdditiveSpectralPoint.toSpectralPoint \
    includes them in the cover-subadditive class used here. Lean allows any commutative \
    semiring and any three sites, possibly coincident. This finite comparison concerns \
    tensor rank and is independent of the circuit model."

register_result "matrix-multiplication-maximum-perimeter" where
  title := "The maximum perimeter of an additive spectral point is the square exponent"
  topic := "algebraic complexity"
  sources := [
    { paper := AlmanLi2026, theorem := "Proposition 9 (maximum clause)",
      locator := "CCC 2026, LIPIcs 383, p. 36:10, Definition 8 and Proposition 9" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.MatrixMultiplication.isGreatest_perimeter]
  review := .agentReviewed
  reviewNote := "Independent Codex agents coverage and proofaudit checked the statement against \
    the published CCC 2026 text (doi 10.4230/LIPIcs.CCC.2026.36) on 2026-12-14."
  scope := "Over every field. The three coordinates are the binary wire exponents of an \
    additive point of the restriction semiring. Frontier uses formal division-free circuits, \
    whose exponent agrees with the rank exponent. Only the maximum clause is registered."

register_result "matrix-multiplication-asymptotic-sum" where
  title := "Schönhage’s asymptotic sum inequality for matrix products"
  topic := "algebraic complexity"
  sources := [
    { paper := AlmanLi2026, theorem := "Theorems 2 and 43",
      locator := "CCC 2026, LIPIcs 383, introduction and Appendix A, pp. 36:33–36:34" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.MatrixMultiplication.omega_le_three_mul_of_borderCoveredBy]
  corollaries := [
    Cslib.Circuits.Arithmetic.MatrixMultiplication.sum_volume_rpow_pow_le_of_borderCoveredBy,
    Cslib.Circuits.Arithmetic.MatrixMultiplication.sum_volume_rpow_pow_le_of_restriction
  ]
  review := .agentReviewed
  reviewNote := "Independent Codex agent proofaudit checked the definitions, exponent direction \
    and degeneration convention against the published CCC 2026 text (doi \
    10.4230/LIPIcs.CCC.2026.36), §3.1 and Appendix A, on 2026-12-14."
  scope := "Over any field, for positive dimensions with some volume greater than one, as in \
    Theorem 2. Any trial exponent whose volume sum reaches the rank bound suffices. Equality \
    gives the source conclusion. Lean uses polynomial local maps of arbitrary order followed \
    by restriction. The comparison with the rational maps of §3.1 by clearing poles and \
    truncation is explained in manual/sources.md. The exponent counts division-free gates."

register_result "spectral-triangle-semiperimeter" where
  title := "A shared bit on three sites costs at most half the perimeter"
  topic := "algebraic complexity"
  sources := [
    { paper := OpenAI2026EuclideanSpectrum, theorem := "Triangle diagonal bound",
      locator := "3344da59991e, §5.1, pp. 24–25, following Proposition 5.2" }
  ]
  theorems := [Cslib.PartyTensor.SpectralSpace.two_mul_delta_le_perimeter,
    Cslib.PartyTensor.SpectralPoint.two_mul_unitExponent_le_perimeter]
  review := .agentReviewed
  reviewNote := "Codex reviewer sharp_geometry checked the progression-free restriction and \
    the comparison with the shared-label exponent at the pinned revision."
  scope := "For every compatible spectral space over a field and any three sites, including \
    repeated sites. The pointwise version also holds over commutative semirings. We use \
    n = 3m and Mathlib's Behrend bound. The copying increment and the Euclidean mean-width \
    equality require additional arguments."

register_result "spectral-triangle-face" where
  title := "Every perimeter-two triangle with sides at most one is realized"
  topic := "algebraic complexity"
  sources := [
    { paper := VranaZuiddam2026, theorem := "Inclusion of Γ in the logarithmic spectrum",
      locator := "arXiv:2611.34664v1, §4.7, pp. 34–35, consequence of Theorem 4.8" }
  ]
  theorems := [Cslib.PartyTensor.SpectralPoint.exists_of_perimeter_two]
  review := .agentReviewed
  reviewNote := "Codex reviewer sharp_geometry checked Γ, the normalized construction and \
    attribution to Strassen against Vrana and Zuiddam v1."
  scope := "The three log₂ prices are those of the binary wires 02, 01 and 12 over any field. \
    The local point takes value n on every n-label diagonal, so it is additive. We prove the \
    face inclusion by the diagonal slice bound and localization. Full star-convexity is open \
    in this development."
