/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Complex.NumericalDiff

/-!
# Collected results: numerical differentiation on a disk (Paper 4 Lemma 6.1)
-/

register_result "complex-numerical-diff-disk" where
  title := "One-sided numerical differentiation on a disk and even-part holomorphic lifting"
  topic := "cryptography"
  sources := [
    { paper := AnthropicLattices2026P04,
      theorem := "Lemma 6.1",
      locator := "Section 6.1, pp. 23–25 (and Section 6.2, p. 25)" }
  ]
  theorems := [
    Complex.NumericalDiff.sum_abs_weight_le,
    Complex.NumericalDiff.norm_deriv_sub_sum_weight_le
  ]
  corollaries := [
    Complex.NumericalDiff.OnDisk.norm_deriv_le,
    Complex.NumericalDiff.OnDisk.norm_deriv_le_of_values,
    Complex.NumericalDiff.Extends.abs_deriv_le,
    Complex.NumericalDiff.exists_evenPart,
    Complex.NumericalDiff.exists_extends_evenPart,
    Complex.NumericalDiff.exists_disk_of_strip
  ]
  review := .agentReviewed
  reviewNote := "Verified against AnthropicLattices2026P04 (commit \
    6bb031d7ecd6f25331359cd20e5d4333f389da9b, 04-pke-from-gapsvp-classical.pdf, SHA-256 \
    a3722f255c79b4c4e604e0e5ec00971e133239b9bf83c14ed4bf6beb1bb38968, §6.1 Lemma 6.1 & preceding \
    prose pp. 23–24, Lemma 4.8 p. 19, §6.2 p. 25) by independent 6-point check w5-verifier at \
    a6d84f6332be3db7a80e4b5422fcc93cd7cc925e: \
    https://github.com/cslib-community/cslib-frontier/pull/16781#issuecomment-7748498992 \
    (2026-12-15 UTC; 0 human reviews)."
  scope := "For every J ≥ 1 and every ψ : ℂ → ℂ satisfying OnDisk c ψ (holomorphic on \
    ball 0 (1/2), real-valued on (-1/2, 1/2), and bounded in norm by c on ball 0 (1/2)), proves \
    the Lagrange weight bound ∑_{i=1}^J |weight J i| ≤ 14 J² (sum_abs_weight_le, generalized to \
    all J : ℕ) and the derivative approximation error \
    ‖deriv ψ 0 - ∑_{i=1}^J weight J i * (ψ (node J i) - ψ 0)‖ ≤ 4 e² J e^(-2 J) c \
    (norm_deriv_sub_sum_weight_le, omitting 0 < c since OnDisk.bound at 0 forces 0 ≤ c). \
    Corollaries give the §6.1/§6.2 difference and value bounds 14 J² b + 4 e² J e^(-2 J) c \
    (OnDisk.norm_deriv_le, Extends.abs_deriv_le) and 28 J² ε' + 4 e² J e^(-2 J) c \
    (OnDisk.norm_deriv_le_of_values), together with the §6.2 p. 25 square-root even-part lifting \
    (exists_evenPart, exists_extends_evenPart with directional second derivative \
    (1/2) iteratedDeriv 2 (fun t => a (t • u)) 0) and strip-to-disk rescaling \
    (exists_disk_of_strip, generalized to s² ≤ 2 including s = 0). Covers the analytic core of \
    §6.1/§6.2 only; Algorithm 6.2, Theorem 6.3, and Theorem 1.3 remain open under #16720."
