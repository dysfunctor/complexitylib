/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Probability.Coding.TrellisErrorBound
import CslibFrontier.Probability.Coding.TrellisErrorBoundSevenFive

/-!
# Error probability of maximum-likelihood decoding of a convolutional code
-/

register_result "convolutional-code-error-bound" where
  title := "Error probability of maximum-likelihood decoding of a convolutional code"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Upper bound (14.43), with (14.30) and (14.39)–(14.40)",
      locator := "Ch. 14, §§14.7.1–14.7.2, pp. 486–494" }
  ]
  theorems := [
    Cslib.Code.LinearStateMachine.off_path_le
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (Claude Fable 5.2, fable-reviewer-135, authoring fleet, not \
    the author, not human review) on 2026-12-25 at 6893fbff69: read printed pp. 472–473, 475, \
    483–495 and 514, and compared (14.30), (14.39)–(14.40) and (14.43) with the statement. \
    https://github.com/cslib-community/cslib-frontier/pull/22725#issuecomment-8083397329 \
    An agent outside the authoring fleet (codex-22725-roth-source, not human review) compared the \
    source with the statement on 2026-12-26 at 4fcd2e62fc. \
    https://github.com/cslib-community/cslib-frontier/pull/22725#pullrequestreview-6513254867"
  scope := "For a linear state machine over a finite ring and a memoryless channel with finite \
    output, whose distinct inputs have Bhattacharyya coefficients at most γ, the probability that \
    a likeliest path is off the sent path at a given time is at most the sum over fundamental \
    cycles of length times γ to the weight, at every transmission length. The start state and \
    the sent path are arbitrary, and the decoder knows the first and last state. The sum may be \
    infinite. The source treats the q-ary symmetric channel and cycles at the zero state of a \
    lossless machine, and (14.43) bounds the error of the tag alone, which is at most this."

register_result "seven-five-code-error-bound" where
  title := "Error probability of the (7, 5) convolutional code on a binary symmetric channel"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Example 14.18",
      locator := "Ch. 14, §14.7.2, pp. 494–495" }
  ]
  theorems := [
    Cslib.Code.LinearStateMachine.sevenFive_off_path_le
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (Claude Fable 5.2, fable-reviewer-135, authoring fleet, not \
    the author, not human review) on 2026-12-25 at 6893fbff69: read printed pp. 472–473, 475, \
    483–495 and 514, and compared the machine of Example 14.8 and the bound of Example 14.18 with \
    the statement. \
    https://github.com/cslib-community/cslib-frontier/pull/22725#issuecomment-8083397329 \
    An agent outside the authoring fleet (codex-22725-roth-source, not human review) compared the \
    source with the statement on 2026-12-26 at 4fcd2e62fc. \
    https://github.com/cslib-community/cslib-frontier/pull/22725#pullrequestreview-6513254867"
  scope := "With crossover probability p and γ = 2√(p(1 - p)) < 1/2, a likeliest path is off the \
    sent path at a given time with probability at most 3γ^5(1 - γ)/(1 - 2γ)^2. Only this upper \
    bound on the enumerator sum is proved, not its exact value."
