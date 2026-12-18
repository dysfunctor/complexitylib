/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.AllFields
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.BorderDeterminant
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Flat.Rate
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.MainTheorem

/-!
# Arithmetic circuit separation over fields

The exact and border results port Anthropic's formalization. Abdulrahman Diaa's comparison in
`CslibFrontierTests.ArithmeticVpVnpEquivalence` also derives the five external statements.
Sizes count all nodes in division-free circuits, including variables and constants.
Approximation uses formal Laurent series with no negative output powers and prescribed
constant term, coefficient by coefficient.
-/

register_result "flat-network-rate" where
  title := "Network polynomial lower bound in the flat case"
  topic := "algebraic complexity"
  sources := [
    { paper := AnthropicVPVNP2026, theorem := "Proposition E.10",
      locator := "11b6c7e3c927, pp. 36–37, §N.2 p. 62 and §Q.3 p. 68" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.Separation.Flat.networkPolynomial_size_ge_of_sqrt_le,
    Cslib.Circuits.Arithmetic.Separation.Flat.networkPolynomial_approx_size_ge_of_sqrt_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check by reviewer-codex-edemaine at \
    https://github.com/cslib-community/cslib-frontier/pull/16814#issuecomment-7737125017 \
    (after Codex source_vp in #16814, comment 7736284571). Agent review is not human review."
  scope := "For k ≥ 2 and ℓ ≥ 100√k in the flat case, both exact and approximating circuits \
    satisfy the printed bound with denominator 16. The source Lean auxiliary for \
    approximation uses 14. Variables are padded to k strings per row with diagonal \
    zero."

register_result "flat-grid-rate" where
  title := "Grid-complete families in the flat case"
  topic := "algebraic complexity"
  sources := [
    { paper := AnthropicVPVNP2026, theorem := "Theorem E.11",
      locator := "11b6c7e3c927, p. 37, §M.2 p. 61 and §N.2 p. 62" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.Separation.Flat.size_gt_of_gridComplete,
    Cslib.Circuits.Arithmetic.Separation.Flat.approx_size_gt_of_gridComplete,
    Cslib.Circuits.Arithmetic.Separation.TwoCases.FlatCase.perm_size_gt
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check by reviewer-codex-edemaine at \
    https://github.com/cslib-community/cslib-frontier/pull/16814#issuecomment-7737125017 \
    (after Codex source_vp in #16814, comment 7736284571). Agent review is not human review."
  scope := "The threshold is uniform over flat fields and grid-complete families at fixed \
    blow-up. Both circuit models have the printed rate with denominator 1600². The \
    exact permanent specialization takes blow-up 3 and requires characteristic different \
    from two."

register_result "grid-complete-separation" where
  title := "Exact size lower bounds and separation from grid completeness"
  topic := "algebraic complexity"
  sources := [
    { paper := AnthropicVPVNP2026, theorem := "Theorems L.1, L.2 and Corollary L.3",
      locator := "11b6c7e3c927, pp. 59–60" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.GridComplete.size_gt,
    Cslib.Circuits.Arithmetic.GridComplete.not_computedWithin_pow,
    Cslib.Circuits.Arithmetic.GridComplete.VP_ssubset_VNP
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check by reviewer-codex-edemaine at \
    https://github.com/cslib-community/cslib-frontier/pull/16814#issuecomment-7737125017 \
    (after Codex source_vp in #16814, comment 7736284571). Agent review is not human review."
  scope := "The paper uses the real permanent. Lean generalizes to grid-complete families over \
    a field in Lean's lowest universe, with constant 1/1600² and exclusion of m^C for \
    every natural exponent C. The separation implication also requires membership in \
    VNP. For the real permanent the library proves both hypotheses."

register_result "real-permanent-rate" where
  title := "Superpolynomial size of the real permanent"
  topic := "algebraic complexity"
  sources := [
    { paper := AnthropicVPVNP2026, theorem := "Theorem L.1",
      locator := "11b6c7e3c927, p. 59 and Solution.permanent_over_real" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.permFamily_real_size_gt
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check by reviewer-codex-edemaine at \
    https://github.com/cslib-community/cslib-frontier/pull/16814#issuecomment-7736434182 \
    and https://github.com/cslib-community/cslib-frontier/pull/16814#issuecomment-7737125017 \
    (and source_vp in comment 7736284571). Agent review is not human review."
  scope := "For every sufficiently large m the m by m real permanent requires more than m \
    raised to c times the cube root of log₂ m, for one positive c. This is the exact \
    challenge after the node-count comparison."

register_result "valiant-all-fields" where
  title := "Exact circuit lower bounds and VP strictly contained in VNP over every field"
  topic := "algebraic complexity"
  sources := [
    { paper := AnthropicVPVNP2026, theorem := "Theorem M.3 and Corollary M.4",
      locator := "11b6c7e3c927, pp. 61–62, also 1.1 and 1.2 on p. 2" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.size_gt_of_charP,
    Cslib.Circuits.Arithmetic.VP_ssubset_VNP
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check by reviewer-codex-edemaine at \
    https://github.com/cslib-community/cslib-frontier/pull/16814#issuecomment-7736434182 \
    and https://github.com/cslib-community/cslib-frontier/pull/16814#issuecomment-7737125017 \
    (and source_vp in comment 7736284571). Agent review is not human review."
  scope := "The threshold depends only on the characteristic and the constant is 1/1600². \
    Hamiltonian cycle works in every characteristic, permanent only away from two. The \
    inclusion is strict for polynomial families with polynomially many variables and \
    polynomial degree over fields in any universe."

register_result "valiant-border-all-fields" where
  title := "VNP escapes the border closure of VP over every field"
  topic := "algebraic complexity"
  sources := [
    { paper := AnthropicVPVNP2026, theorem := "Theorem N.5",
      locator := "11b6c7e3c927, p. 64, also 1.4 on p. 2" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.approx_size_gt_of_charP,
    Cslib.Circuits.Arithmetic.not_VNP_subset_VPBar
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent source check by reviewer-codex-edemaine at \
    https://github.com/cslib-community/cslib-frontier/pull/16814#issuecomment-7736434182 \
    and https://github.com/cslib-community/cslib-frontier/pull/16814#issuecomment-7737125017 \
    (and source_vp in comment 7736284571). Agent review is not human review."
  scope := "Both clauses hold for Laurent-series approximation. At fixed characteristic one \
    threshold works for Hamiltonian cycle and, away from characteristic two, permanent \
    with constant 1/1600². Hamiltonian cycle witnesses noncontainment for every field."

register_result "permanent-border-determinantal-rate" where
  title := "Superpolynomial border determinantal complexity of the permanent"
  topic := "algebraic complexity"
  sources := [
    { paper := AnthropicVPVNP2026, theorem := "Remark N.6",
      locator := "11b6c7e3c927, N.5–6 p. 64, N.1 p. 62, Appendix Q Table 3 p. 67" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.borderDeterminant_size_gt_of_charP]
  review := .agentReviewed
  reviewNote := "Independent Codex reviewer n6_audit compared the permanent clause, circuit \
    model and characteristic quantifiers with the pinned paper and its formalization scope."
  scope := "The permanent clause excludes characteristic two. The rate constant is \
    1/(8 · 1600²), with one threshold per characteristic. Entries may be arbitrary affine \
    forms over Laurent series. Only the output must approximate the target. We formalize \
    the paper's deduction from N.5, omitted in the pinned Lean release, and deduce the same \
    bound for Hamiltonian cycle in every characteristic. No orbit-closure claim is made."
