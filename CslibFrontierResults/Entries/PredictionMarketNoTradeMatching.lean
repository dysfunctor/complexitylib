/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.PredictionMarket.LMSR
import CslibFrontier.GameTheory.PredictionMarket.NoTrade
import CslibFrontier.GameTheory.PredictionMarket.OrderMatching
import CslibFrontier.GameTheory.PredictionMarket.IndivisibleMatching

/-!
# Collected results: prediction market no-trade, order matching, and conditional LMSR
-/

register_result "nrtv-prediction-market-no-trade-agreement" where
  title := "Aumann agreement, fully revealing REE, and risk-neutral zero-sum Milgrom–Stokey \
    no-trade"
  topic := "game theory"
  sources := [
    { paper := PennockSami2007,
      theorem := "Section 26.2.2.3 (Rational expectations, fully revealing REE, and no-trade)",
      locator := "Chapter 26, §26.2.1–§26.2.2.3, Defs. 26.1–26.2, pp. 653–657; §26.7, p. 671" }
  ]
  theorems := [
    Cslib.GameTheory.PredictionMarket.aumann_agreement,
    Cslib.GameTheory.PredictionMarket.aumann_agreement_at,
    Cslib.GameTheory.PredictionMarket.IsREE.price_eq_of_condExp_eq,
    Cslib.GameTheory.PredictionMarket.condExp_infoWithPrice_eq_omniscient_of_isFullyRevealing,
    Cslib.GameTheory.PredictionMarket.isREE_commonValue_iff_omniscient_of_isFullyRevealing,
    Cslib.GameTheory.PredictionMarket.milgrom_stokey_no_trade
  ]
  scope := "Finite state space Ω with information partitions modeled as Setoid Ω. Aumann's \
    agreement and risk-neutral no-trade use a nonnegative common prior together with their stated \
    positive-probability events or states. The fully revealing conditioning lemma leaves P \
    unconstrained. IsREE and isREE_commonValue_iff_omniscient_of_isFullyRevealing additionally \
    require [Nonempty ι] (excluding empty trader sets where unanimity is inconsistent), \
    IsMixedStrategy P, full state-space support ∀ ω, 0 < P ω, and a state-blind pointwise clearing \
    operator clearPrice : (ι → ℝ) → ℝ depending only on the state-ω posterior valuation vector \
    (yielding statewise measurability IsREE.price_eq_of_condExp_eq and ruling out state-peeking \
    sunspot prices on disagreement) that clears every unanimous valuation profile at its agreed \
    price. Pennock–Sami (2007) describe quantity-dependent supply and demand, whereas the Lean iff \
    starts with an already fully revealing price in a common-value model and an abstract \
    state-blind clearing operator satisfying unanimity. The finite-agent no-trade theorem \
    milgrom_stokey_no_trade formalizes the risk-neutral zero-sum special case (linear expected \
    monetary payoff E[t_i | π_i] with ∑ i, t i ω = 0 on a common-knowledge event), not general \
    strictly-concave risk-averse utility over ex-ante Pareto-optimal endowments."

register_result "nrtv-divisible-order-matching-conp-complete" where
  title := "Divisible compound order matching with unlimited base events is coNP-complete"
  topic := "game theory"
  sources := [
    { paper := PennockSami2007,
      theorem := "Theorem 26.6(ii)",
      locator := "Chapter 26, §26.3.1, Definitions 26.3 & 26.5, Theorem 26.6(ii), pp. 659–661" }
  ]
  theorems := [
    Cslib.GameTheory.PredictionMarket.FormulaDivisibleOrderMatching_coNPComplete
  ]
  corollaries := [
    Cslib.GameTheory.PredictionMarket.DivisibleOrderMatching_coNPComplete,
    Cslib.GameTheory.PredictionMarket.hasFormulaDivisibleMatch_iff_exists_pos_sum,
    Cslib.GameTheory.PredictionMarket.not_hasFormulaDivisibleMatch_iff_exists_small_farkas,
    Cslib.GameTheory.PredictionMarket.not_hasFormulaDivisibleMatch_iff_exists_small_subset,
    Cslib.GameTheory.PredictionMarket.polyTimeReducible_UNSAT_FormulaDivisibleOrderMatching,
    Cslib.GameTheory.PredictionMarket.FormulaDivisibleOrderMatching_coNPHard,
    Cslib.GameTheory.PredictionMarket.FormulaDivisibleOrderMatching_mem_coNP,
    Cslib.GameTheory.PredictionMarket.hasDivisibleMatch_iff_exists_pos_sum,
    Cslib.GameTheory.PredictionMarket.not_hasDivisibleMatch_iff_exists_small_farkas,
    Cslib.GameTheory.PredictionMarket.not_hasDivisibleMatch_iff_exists_small_subset,
    Cslib.GameTheory.PredictionMarket.polyTimeReducible_UNSAT_DivisibleOrderMatching,
    Cslib.GameTheory.PredictionMarket.DivisibleOrderMatching_coNPHard,
    Cslib.GameTheory.PredictionMarket.DivisibleOrderMatching_mem_coNP
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent outside-fleet agent primary-source check by \
    codex-pennock-sami-source-22301 at e73a149b1cb8713f4b28d5909b11993d0cfbb7fc (0 human \
    reviews; agent review, not human review; \
    https://github.com/cslib-community/cslib-frontier/pull/22301#issuecomment-8059041725) \
    against Pennock and Sami, Algorithmic Game Theory (Cambridge, 2007), Section 26.3.1, \
    Definitions 26.3 and 26.5, and Theorem 26.6(i)-(ii) and proofs (printed pp. 659-661)."
  scope := "General Boolean-formula compound conditional orders FormulaCompoundOrder with signed \
    rational quantities/prices and arbitrary Proposition ℕ event/conditioning formulas over ℕ \
    (encoded in RPN by encFormulaOrderList = encList encFormulaCompoundOrder via encProposition), \
    together with the CNF specialization CompoundOrder (CNF ℕ, encOrderList) embedding in \
    polynomial time via FormulaCompoundOrder.ofCompoundOrder. Non-triviality in \
    HasFormulaIndivisibleMatch, HasFormulaDivisibleMatch, HasFormulaDivisibleMatchOn, and their \
    CNF specializations requires ∃ i, 0 < α i * |O[i].quantity|, ruling out vacuous matches that \
    only accept zero-quantity orders. Prices p : ℚ are left unconstrained (generalizing the \
    economic [0, 1] range while keeping the payoff formula, LP/Farkas dual characterizations, and \
    coNP upper bound strictly more general; the UNSAT reduction emits only valid orders with \
    quantity = 1 and price = 1 / 2 ∈ [0, 1]). FormulaDivisibleOrderMatching_coNPComplete is the \
    direct Theorem 26.6(ii) endpoint; the corollaries record the CNF specialization \
    (DivisibleOrderMatching_coNPComplete), the small-support/Farkas characterizations (using at \
    most O.length states via Farkas' lemma and \
    Matrix.exists_int_nonneg_mulVec_eq_card_support_le), the separate coNP-membership, \
    coNP-hardness, and UNSAT reduction lemmas, and the first LP equivalence \
    (hasFormulaDivisibleMatch_iff_exists_pos_sum and hasDivisibleMatch_iff_exists_pos_sum), which \
    is a step from the proof of Theorem 26.6(i). The P membership of Theorem 26.6(i) for CNF \
    orders with O(log n) base events is the entry nrtv-log-bounded-divisible-order-matching-in-p. \
    CNF Theorem 26.7(i)-(ii) (indivisible matching) is formalized separately in \
    CslibFrontier/GameTheory/PredictionMarket/IndivisibleMatching.lean; general-formula \
    indivisible matching remains open under #7789."

open Cslib.GameTheory.PredictionMarket in
register_result "nrtv-log-bounded-divisible-order-matching-in-p" where
  title := "Divisible compound order matching with CNF orders and O(log n) base events reduces \
    to linear programming feasibility and is in P"
  topic := "game theory"
  sources := [
    { paper := PennockSami2007, theorem := "Theorem 26.6(i)",
      locator := "Chapter 26, §26.3.1, pp. 660–661" }
  ]
  theorems := [
    LogBoundedDivisibleOrderMatching_mem_P
  ]
  corollaries := [
    polyTimeReducible_LogBoundedDivisibleOrderMatching_LPFeasibility,
    LogBoundedDivisibleOrderMatching_mem_NP_inter_coNP
  ]
  review := .agentReviewed
  reviewNote := "Source checks by agents that did not write the change, not human review: \
    Claude (Opus 5.5), 2026-12-25, at commit 5210dff60f, which checked the composition with \
    LPFeasibility.mem_P without the chapter, recorded on #22783 \
    (https://github.com/cslib-community/cslib-frontier/pull/22783#issuecomment-8087236599), \
    and an independent Codex agent at commit 88b00f4f1a, which compared the statement with the \
    final chapter, §26.3.1, pp. 658–661, including Definition 26.5, recorded on #22783 \
    (https://github.com/cslib-community/cslib-frontier/pull/22783#pullrequestreview-6513111635), \
    and passed at commit ea3d948fa2 \
    (https://github.com/cslib-community/cslib-frontier/pull/22783#pullrequestreview-6513143894)."
  scope := "Orders are given by CNF formulas, where the chapter allows general Boolean \
    formulas: each order is a CNF event, a CNF condition, a rational price and a rational \
    quantity, encoded by encOrderList. The source's question, whether the auctioneer can accept \
    orders so as to maximize total acceptance without risk, is decided in the equivalent form: \
    is there a positive trade, a fraction in [0, 1] of each order with positive total traded \
    quantity, whose auctioneer payoff is nonnegative in every state. Orders of quantity zero \
    cannot witness a match. O(log n) base events is formalized as LogBoundedEvents C c: 2 to \
    the number of distinct base variables in the events and conditions is at most \
    C (|enc O| + 1)^c, for constants C and c, and inputs outside the bound are rejected. The \
    reduction goes to LPFeasibility, which is in P by Khachiyan's algorithm \
    (LPFeasibility.mem_P, entry korte-vygen-lp-feasibility-in-p)."

register_result "nrtv-lmsr-conditional-securities" where
  title := "Conditional LMSR cost function, integral pricing, and post-trade share update"
  topic := "game theory"
  sources := [
    { paper := PennockSami2007,
      theorem := "Exercise 26.3",
      locator := "Chapter 26, Exercise 26.3, pp. 674–675" }
  ]
  theorems := [
    Cslib.GameTheory.PredictionMarket.hasDerivAt_lmsrCondCost_shift,
    Cslib.GameTheory.PredictionMarket.integral_lmsrCondPrice_eq_sub_lmsrCondCost,
    Cslib.GameTheory.PredictionMarket.lmsrCost_lmsrCondUpdate_sub,
    Cslib.GameTheory.PredictionMarket.lmsrTraderPayoff_lmsrCondUpdate,
    Cslib.GameTheory.PredictionMarket.lmsrPrice_lmsrCondUpdate_of_notMem
  ]
  scope := "Any finite outcome space Ω with DecidableEq Ω, liquidity parameter b > 0, event \
    φ : Finset Ω, and nonempty conditioning event ψ : Finset Ω. Proves both Exercise 26.3(a) \
    (integrating the Bayes-rule instantaneous price of S_{φ|ψ} from 0 to δ equals \
    C_ψ(q + δ · 1_φ) - C_ψ(q)) and Exercise 26.3(b) (the updated share vector lmsrCondUpdate \
    adds δ on φ ∩ ψ, 0 on ψ \\ φ, and the conditional cost outside ψ, yielding exact refund-on-\
    cancellation payoff and leaving prices outside ψ unchanged)."
