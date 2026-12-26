/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.DiscreteCosine

/-!
# The discrete cosine transform
-/

register_result "discrete-cosine-transform" where
  title := "Inversion and Parseval's identity for the discrete cosine transform"
  topic := "signal processing"
  sources := [
    { paper := OppenheimSchafer2026,
      theorem := "Equations (8.155) to (8.157) and (8.177)",
      locator := "Ch. 8, §8.8.2, pp. 675-676; §8.8.5, p. 679" }
  ]
  theorems := [
    Cslib.DiscreteTime.idct_dct,
    Cslib.DiscreteTime.sum_sq_eq_dct
  ]
  corollaries := [
    Cslib.DiscreteTime.dct_idct
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-96 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    statements on 2026-12-25 against Oppenheim and Schafer, third edition, Section 8.8 (pp. \
    673-683), read as page images, and tested the change of scale numerically. Accepted \
    deviations: the scale, real signals, and the corrected constant in (8.177). Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/22679#issuecomment-8080708463"
  scope := "The transform is the DCT-2 of a real signal on n points. The coefficients of the \
    source are 2 * n times those here, and its weights are half of those here. In this scale the \
    first theorem is the inverse (8.156). The second is Parseval's theorem (8.177) with its \
    constant corrected. The source prints the factor 1/N, but its definitions (8.155) and (8.157) \
    give 1/(2N): for N = 1 the only coefficient is 2 x[0] and its weight is 1/2, so the printed \
    right side is twice the left. The corollary, that every sequence of n coefficients is the \
    transform of a signal, is implicit in the source. The other types of the transform, its \
    relation to the discrete Fourier transform, fast algorithms and the concentration of energy \
    in the first coefficients are not included."
