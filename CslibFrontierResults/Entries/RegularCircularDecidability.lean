/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Code.RegularCircular

/-!
# Collected results: deciding circular codes for regular languages
-/

register_result "regular-circular-code-decidability" where
  title := "Decidability of circular codes for regular languages and of uniformly synchronous \
    codes for finite languages"
  topic := "formal languages"
  sources := [
    { paper := JurgensenKonstantinidis1997,
      theorem := "Table 9.1 (row L_unif-synch, L_circular: L_circular for L regular; \
        L_unif-synch for finite L, remark \"[78] for finite\")",
      locator := "Vol. 1, Ch. 8, §9, p. 576; Definition 4.2 on p. 535, condition C_circular \
        on p. 556, Corollary 6.1 on p. 557" }
  ]
  theorems := [
    Cslib.Language.isCircularCode_accepts_iff,
    Cslib.Language.isUniformlySynchronousCode_accepts_iff_of_finite
  ]
  review := .recorded
  scope := "For any Mathlib DFA M over a finite alphabet with finitely many states, decidable \
    state equality and decidable acceptance, the computable instance \
    Cslib.Language.instDecidableIsCircularCodeAccepts decides IsCircularCode M.accepts \
    (condition C_circular of p. 556); with the decidable test M.start ∉ M.accept this decides \
    membership in L_circular. The procedure (original; the table cites [73] and gives no \
    procedure) uses the characterization isCircularCode_iff_forall_kstar (no nonempty w, s \
    and y ∈ K* with w s ∈ K and s y w ∈ K*) and checks, for every state q of M, emptiness of \
    an explicit DFA over α × Bool × Bool whose two marking tracks guess a factorization of \
    s y w and the wrapped factorization s | y | w (isCircularCode_accepts_iff). For finite \
    M.accepts, Cslib.Language.decidableUniformlySynchronousCodeAcceptsOfFinite decides whether \
    M.accepts is a code that is uniformly synchronous for some delay (Definition 4.2 for the \
    noiseless channel and η = *, via Corollary 6.1); the finiteness proof is an argument. \
    Not formalized: the L_unif-synch entry for infinite regular languages ([73]), where \
    circular and uniformly synchronous codes differ; the rows L_rdecodable/L_ldecodable and \
    L_precirc. The source assumes an alphabet with |X| > 1 (p. 522); the results here hold \
    for every finite alphabet."
