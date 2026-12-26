/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.Trellis.ForwardBackward
import CslibFrontier.Probability.Coding.ForwardBackward

/-!
# The forward and backward recursions on a trellis and symbol-by-symbol decoding
-/

register_result "trellis-forward-backward" where
  title := "Forward and backward recursions on a trellis"
  topic := "coding theory"
  sources := [
    { paper := ProakisSalehi2008,
      theorem := "The BCJR recursions, (8.8–3), (8.8–8), (8.8–10) and (8.8–13)",
      locator := "Ch. 8, §8.8, pp. 542–544" }
  ]
  theorems := [
    Cslib.Code.Trellis.Encoder.sum_pathWeight_eq_forward_backward
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (Claude Fable 5.2, fable-reviewer-131, authoring fleet, not \
    the author, not human review) on 2026-12-25 at c79895926a: read §8.8, printed pp. 541–547, \
    and compared (8.8–3), (8.8–8), (8.8–10) and (8.8–13) with the statement. \
    https://github.com/cslib-community/cslib-frontier/pull/22660#issuecomment-8079381827"
  scope := "For branch weights in any semiring that may vary with time, and any \
    initial and final weights of the states, the sum over states of forward weight, branch \
    weight and backward weight is the total weight of the paths with a given tag at a given \
    time. The source states this for probabilities."

register_result "trellis-symbol-posterior" where
  title := "Symbol-by-symbol maximum a posteriori decoding on a trellis (BCJR)"
  topic := "coding theory"
  sources := [
    { paper := ProakisSalehi2008,
      theorem := "The BCJR algorithm, (8.8–9) and (8.8–16)",
      locator := "Ch. 8, §8.8, pp. 541–544" }
  ]
  theorems := [
    Cslib.Code.Trellis.Encoder.conditionalSnd_symbolLaw,
    Cslib.Code.Trellis.Encoder.symbolLaw_error_le
  ]
  review := .agentReviewed
  reviewNote := "Agent source check (Claude Fable 5.2, fable-reviewer-131, authoring fleet, not \
    the author, not human review) on 2026-12-25 at c79895926a: read §8.8, printed pp. 541–547, \
    and compared the model, the rule (8.8–9) and (8.8–12), (8.8–15) and (8.8–16) with \
    the statements. \
    https://github.com/cslib-community/cslib-frontier/pull/22660#issuecomment-8079381827"
  scope := "The tags are independent with laws that may vary with time, conditioned on the path \
    ending in a permitted set of states, so a weight is a joint probability up to a constant \
    factor. The channel is memoryless with finite output. The \
    normalized weights of the algorithm are the posterior probabilities of the tag at each time. \
    Choosing a tag of largest weight has the least probability of error there among deterministic \
    rules. The source states this rule, (8.8–9), but not that it minimizes the probability of \
    error. The source has binary tags, one tag for each pair of states and a trellis that starts \
    and ends in the zero state. Here the tags form any finite type and different tags may lead to \
    the same state. The source also allows channel densities. The L values, the Gaussian channel \
    and the logarithmic form, (8.8–17)–(8.8–30), and running time are not included."
