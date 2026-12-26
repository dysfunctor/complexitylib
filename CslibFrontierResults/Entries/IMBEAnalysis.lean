/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.SpeechCoding.IMBE.HarmonicFit

/-!
# The analysis of the IMBE speech coder
-/

register_result "imbe-harmonic-fit" where
  title := "The harmonic fit of the Project 25 IMBE vocoder is optimal"
  topic := "signal processing"
  sources := [
    { paper := GriffinLim1988,
      theorem := "Equations (5) and (8)",
      locator := "Section III, p. 1226" },
    { paper := TIA102BABA,
      theorem := "Equations (25) to (28), (30), (35) and (36)",
      locator := "Section 5.1.5, p. 17; Section 5.2, pp. 18-19" }
  ]
  theorems := [
    Cslib.IMBE.fitError_amplitude_le
  ]
  corollaries := [
    Cslib.IMBE.eq_amplitude_of_window_nonneg,
    Cslib.IMBE.voicing_mem_Icc
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-139 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked \
    the statements and definitions on 2026-12-26 against TIA-102.BABA and against Griffin and \
    Lim, read as page images, and tested them numerically with the window of Annex C. Accepted \
    deviations: sums over bins in place of the integrals of Griffin and Lim, and an arbitrary \
    spectrum and window. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/22757#issuecomment-8085564650"
  scope := "The spectrum of a frame is compared with multiples of the moved transform of the \
    window, one multiple for each harmonic. The theorem says that the amplitudes (28) of the \
    standard have the least squared error in the bands of any consecutive harmonics. Griffin \
    and Lim state this for integrals over frequency, and the standard has the sums over bins \
    that are used here. The corollaries are not in the sources. The first says that no other \
    amplitudes have the least error, for a nonnegative window that is supported on the 221 \
    samples of the standard and not zero, and for bands at least one bin wide. The window of \
    Annex C and the fundamental frequencies of the standard satisfy this, which was checked \
    outside Lean. The second says that the voicing measure is between 0 and 1. Correction: the \
    denominator of equation (36) is printed with the spectrum at the frequency ω, in a sum over \
    the bins m. It is read as the spectrum at m, as in (35). The spectrum is \
    an arbitrary sequence, so the transform (29) of the speech is not used. The estimation of \
    the pitch, the threshold for the voicing measure and the estimation of the spectral \
    amplitudes that are coded are not included."
