<!-- Authors: Christian Reitwiessner, Samuel Schlesinger -->

# Handbook of Formal Languages (1997) coverage audit

Grzegorz Rozenberg and Arto Salomaa, eds., *Handbook of Formal Languages*, first edition,
Springer, 1997 (`RozenbergSalomaa1997`). Page locators below use the printed numbering in each volume.

- [Volume I, Word, Language, Grammar](https://link.springer.com/book/10.1007/978-3-642-59136-5) ([scan](https://faculty.sist.shanghaitech.edu.cn/faculty/songfu/course/spring2018/CS131/Handbook-Formal-languages/1.pdf), SHA-256 `10c9ada5ed1f981a5dd3b0ca85f84686d797216ffa54a1b6e1cb3768e2a83bab`).
- [Volume II, Linear Modeling: Background and Application](https://link.springer.com/book/10.1007/978-3-662-07675-0) ([scan](https://faculty.sist.shanghaitech.edu.cn/faculty/songfu/course/spring2018/CS131/Handbook-Formal-languages/2.pdf), SHA-256 `cf68ad2a00723dffa55e8b7d2751b98070aadc240e6a49ae2f91bd49d40242bd`).
- [Volume III, Beyond Words](https://link.springer.com/book/10.1007/978-3-642-59126-6) ([scan](https://faculty.sist.shanghaitech.edu.cn/faculty/songfu/course/spring2018/CS131/Handbook-Formal-languages/3.pdf), SHA-256 `fdcae6e1b4dca4350dd03f02290f678899c84de4428fa8851eb9248f8597f4fa`).

**Scope.** This audit tracks 29 selected reusable statements across the three volumes (21 covered
directly, 2 covered with documented source corrections, and 6 partial). Because it audits a selected
sample rather than every numbered item, it is kept standalone (not pooled into the cross-book
`Books` scorecard denominators). Chapters audited item by item are in
[rozenberg-salomaa-1997-audited-chapters.md](rozenberg-salomaa-1997-audited-chapters.md), which
the `Books` scorecard does count; Chapters I.2 and I.8 are there (Chapter I.8, *Codes*, in
[its own section](rozenberg-salomaa-1997-audited-chapters.md#chapter-8-i8-codes)). Consecutive
chapter numbers (I: 1–12, II: 13–23, III: 24–33) are listed alongside the original volume and
chapter in each heading. See also the companion section map for Chapter II.9 in
[handbook-2-9-automata-for-matching-patterns.md](handbook-2-9-automata-for-matching-patterns.md) and
the [Handbook project issue](https://github.com/cslib-community/cslib-frontier/issues/9974), which
tracks all 33 chapters and remaining targets.

**Library snapshot.** Source inspection of Frontier `827ecc7556ee24380916fd14dfaf752dba6cf262`
(updated from the initial `c55411079bb22b01a2785c9e9fbde0b0d79918cd` audit) and the pinned CSLib
and Mathlib revisions in [lake-manifest.json](../lake-manifest.json). `Covered, source corrected`
records endpoints formalized with an explicit correction to a printed source defect, and `Partial`
identifies the covered portion together with any remaining hypothesis, model, or effectiveness gap.

## Chapter 3: I.3 Context-Free Languages and Pushdown Automata

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 3 Theorem 2.6, Parikh's theorem for context-free languages | Theorem | 123 | **Covered.** `Cslib.Language.IsContextFree.isSemilinearSet_parikh` and `Cslib.Language.IsContextFree.exists_isRegular_parikh_eq` in [Parikh.lean](../CslibFrontier/Computability/Languages/Parikh.lean) prove semilinearity of the Parikh image and letter-equivalence with a regular language for every context-free language over a decidable alphabet (extending the [regular-language characterization](https://github.com/cslib-community/cslib-frontier/pull/14920) `Cslib.Language.IsRegular.isSemilinearSet_parikh`; [#14837](https://github.com/cslib-community/cslib-frontier/issues/14837)). |
| I ch. 3 Theorem 3.1, Effective Chomsky normal form conversion | Theorem | 124 | **Covered.** `ContextFreeGrammar.toChomskyNormalForm` and `ContextFreeGrammar.language_toChomskyNormalForm` in [Conversion.lean](../CslibFrontier/Computability/Languages/ChomskyNormalForm/Conversion.lean) (targeting `Cslib.ChomskyNormalFormGrammar.toCFG` in [ChomskyNormalForm.lean](../CslibFrontier/Computability/Languages/ChomskyNormalForm.lean)) computably normalize any grammar given an enumeration of the `Finset` rules of `ContextFreeGrammar.toProper` (lifted via `ContextFreeGrammar.toProperRuleLists`), yielding `ContextFreeGrammar.exists_chomskyNormalFormGrammar` and `Language.isContextFree_iff_exists_chomskyNormalFormGrammar` ([#14911](https://github.com/cslib-community/cslib-frontier/issues/14911)). |
| I ch. 3 Theorem 3.2, Effective quadratic Greibach normal form conversion | Theorem | 126 | **Covered.** `Cslib.ChomskyNormalFormGrammar.toQuadraticGreibach` and `Cslib.ChomskyNormalFormGrammar.language_toQuadraticGreibach` in [GreibachNormalForm.lean](../CslibFrontier/Computability/Languages/GreibachNormalForm.lean) compose with computable `Cslib.properRulesToCNF` in [ProperGrammar.lean](../CslibFrontier/Computability/Languages/ProperGrammar.lean) (given a rule enumeration) to prove `ContextFreeGrammar.exists_quadraticGreibach_of_isProper` for proper grammars, with `ContextFreeGrammar.exists_quadraticGreibach_sdiff_nil` and `ContextFreeGrammar.exists_quadraticGreibach_withNil` covering arbitrary CFGs ([#14885](https://github.com/cslib-community/cslib-frontier/issues/14885)). |
| I ch. 3 Theorem 4.2, Chomsky–Schützenberger characterization via Dyck languages | Theorem | 135 | **Covered.** `Cslib.Language.isContextFree_iff_exists_dyckLanguage_inf_isRegular` in [ChomskySchutzenberger.lean](../CslibFrontier/Computability/Languages/ChomskySchutzenberger.lean) proves the bidirectional characterization via finite-alphabet `Cslib.Language.dyckLanguage` in [Dyck.lean](../CslibFrontier/Computability/Languages/Dyck.lean) ([#14882](https://github.com/cslib-community/cslib-frontier/issues/14882)). |
| I ch. 3 Theorem 5.1, CFG and nondeterministic PDA equivalence | Theorem | 141 | **Covered.** `Language.isContextFree_iff_exists_pda_of_finite`, `Language.isContextFree_iff_exists_pdaFinalState_of_finite`, and `Language.isContextFree_iff_exists_pdaEmptyStack_of_finite` (plus the arbitrary-alphabet forms `Language.isContextFree_iff_exists_pda` via `ContextFreeGrammar.language_toPDA` and `Cslib.Automata.PDA.language_toCFG`) in [PDA/ContextFree.lean](../CslibFrontier/Computability/Automata/PDA/ContextFree.lean) establish both translations for single-stack PDAs with silent transitions in [PDA/Basic.lean](../CslibFrontier/Computability/Automata/PDA/Basic.lean) ([#14883](https://github.com/cslib-community/cslib-frontier/issues/14883)). |
| I ch. 3 Theorem 5.2, Deterministic context-free languages are closed under complement | Theorem | 145 | **Covered.** `Cslib.Language.IsDeterministicContextFree.compl` in [DeterministicContextFree.lean](../CslibFrontier/Computability/Languages/DeterministicContextFree.lean) proves complement closure of `Cslib.Language.IsDeterministicContextFree` via `Cslib.Automata.DPDA.language_compl` in [DPDA/Compl.lean](../CslibFrontier/Computability/Automata/DPDA/Compl.lean) ([#14886](https://github.com/cslib-community/cslib-frontier/issues/14886)). |
| I ch. 3 Theorem 5.3, Regularity of stack contents along accepting PDA runs | Theorem | 151 | **Covered.** `Cslib.Automata.MPDA.isRegular_acceptingRunStacks` and `Cslib.Automata.MPDA.isRegular_acceptingRunStacks_of_mode` in [MPDA/StoreLanguage.lean](../CslibFrontier/Computability/Automata/MPDA/StoreLanguage.lean) prove regularity of single-stack pushdown store languages for arbitrary regular initial and accepting stack families and all four standard acceptance modes, with `Cslib.Automata.DPDA.isRegular_acceptingRunStacks` in [DPDA/StoreLanguage.lean](../CslibFrontier/Computability/Automata/DPDA/StoreLanguage.lean) covering replace-top DPDAs ([#14889](https://github.com/cslib-community/cslib-frontier/issues/14889)). |

## Chapter 4: I.4 Aspects of Classical Language Theory

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 4 Theorem 2.8, Context-sensitive grammars and linear-bounded automata | Theorem | 193 | **Covered.** `Cslib.Language.isContextSensitive_iff_isLinearBounded`, `Cslib.Language.isNoncontracting_iff_isLinearBounded`, `Cslib.Language.isContextSensitive_iff_isExactLinearBounded`, and `Cslib.Language.isNoncontracting_iff_isExactLinearBounded` in [ContextSensitive.lean](../CslibFrontier/Computability/Languages/ContextSensitive.lean) prove the bidirectional equivalence over finite alphabets for endmarked nondeterministic LBAs in [LinearBoundedAutomaton.lean](../CslibFrontier/Computability/Languages/ContextSensitive/LinearBoundedAutomaton.lean) and exact-space LBAs via tape compression (`Cslib.LinearBoundedAutomaton.compress_runsInSpace`, `Cslib.LinearBoundedAutomaton.exists_exactSpace`, `Cslib.Language.isLinearBounded_iff_isExactLinearBounded`) in [TapeCompression.lean](../CslibFrontier/Computability/Languages/ContextSensitive/TapeCompression.lean) using exact `w.length` work-tape cells for every nonempty word `w ≠ []` and `1` cell on `w = []` (the minimum allowed by `Turing.MultiTapeNTM.RunsInSpace.numTapes_le`; [#14887](https://github.com/cslib-community/cslib-frontier/issues/14887), [#14851](https://github.com/cslib-community/cslib-frontier/issues/14851)). |

## Chapter 5: I.5 L Systems

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 5 Theorem 4.5, Decidability of morphic equivalence on a D0L language | Theorem | 287 | **Partial.** `Cslib.Language.computablePred_d0lSeqEquiv` and `Cslib.Language.D0LSystem.decideSeqEquiv_eq_true_iff` in [D0L/Decidable.lean](../CslibFrontier/Computability/Languages/D0L/Decidable.lean) decide the D0L sequence-equivalence application. Decidability of morphic equivalence of two arbitrary morphisms on a D0L language remains [tracked](https://github.com/cslib-community/cslib-frontier/issues/14906). |

## Chapter 6: I.6 Combinatorics of Words

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 6 Theorem 6.2, Critical Factorization Theorem | Theorem | 382 | **Covered, source corrected.** A nonempty proper prefix cannot have length less than the period for period-one words ([result issue](https://github.com/cslib-community/cslib-frontier/issues/14888)). `Cslib.Combinatorics.Words.exists_criticalFactorization` (together with `Cslib.Combinatorics.Words.localPeriod_criticalSplitPos` and `Cslib.Combinatorics.Words.criticalSplitPos_lt_minPeriod`) in [CriticalFactorization.lean](../CslibFrontier/Foundations/Combinatorics/Words/CriticalFactorization.lean) proves the theorem with the explicit guard `1 < w.minPeriod → u.length < w.minPeriod`. |

## Chapter 7: I.7 Morphisms

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 7 Theorem 6.1, Ehrenfeucht's finite test-set theorem | Theorem | 478 | **Covered.** `Cslib.Language.exists_finite_testSet` and `Cslib.Language.exists_finite_testSet_language` in [TestSet.lean](../CslibFrontier/Computability/Languages/TestSet.lean) prove that every language over a finite alphabet admits a finite test set for morphism equality ([#14890](https://github.com/cslib-community/cslib-frontier/issues/14890)). |

## Chapter 9: I.9 Semirings and Formal Power Series

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 9 Corollary 4.14, Rational series and finite weighted automata | Corollary | 631 | **Partial.** `Cslib.Automata.Weighted.Series.isRational_iff_isRecognizable` and `Cslib.Automata.Weighted.Series.isRecognizable_proper_iff_normalized` in [KleeneSchutzenberger.lean](../CslibFrontier/Computability/Automata/Weighted/KleeneSchutzenberger.lean) (building on `Cslib.Automata.Weighted.Rep` in [Weighted/Rep.lean](../CslibFrontier/Computability/Automata/Weighted/Rep.lean)) give the equivalence and normalized-automaton characterization over arbitrary semirings using proper star. The source's full star over an ω-continuous semiring remains [tracked](https://github.com/cslib-community/cslib-frontier/issues/14891). |

## Chapter 10: I.10 Syntactic Semigroups

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 10 Corollary 4.8, Eilenberg's variety correspondence | Corollary | 696 | **Covered.** `Cslib.Language.eilenbergVarietyEquiv` and `Cslib.Language.eilenbergVariety_bijective` in [EilenbergVariety.lean](../CslibFrontier/Computability/Languages/EilenbergVariety.lean) establish the order-preserving bijection between varieties of finite semigroups and `+`-varieties of recognizable nonempty-word languages over finite alphabets, alongside Pin's ordered variant `Cslib.Language.eilenbergOrderedVarietyEquiv` ([#14892](https://github.com/cslib-community/cslib-frontier/issues/14892)). |

## Chapter 14: II.2 Parsing of Context-Free Languages

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| II ch. 2 Schema 3.9, CYK recognition in Chomsky normal form | Algorithm | 71 | **Covered.** [CYK/Basic.lean](../CslibFrontier/Algorithms/Lean/CYK/Basic.lean) gives executable `Cslib.Algorithms.Lean.CYK.cyk` and `Cslib.Algorithms.Lean.CYK.cyk_eq_true_iff` for grammars in CNF, and [Parsing/CYK.lean](../CslibFrontier/Algorithms/Lean/Parsing/CYK.lean) links it to the deductive schema `Cslib.Algorithms.Lean.Parsing.cykSchema` via `Cslib.Algorithms.Lean.Parsing.language_cykSchema` and `Cslib.Algorithms.Lean.Parsing.recognizes_cykSchema_iff_cyk`. |
| II ch. 2 Schema 3.11, Canonical Earley parsing schema | Algorithm | 72–74 | **Covered.** [Parsing/Earley.lean](../CslibFrontier/Algorithms/Lean/Parsing/Earley.lean) formalizes `Cslib.Algorithms.Lean.Parsing.earleySchema`, item invariance `Cslib.Algorithms.Lean.Parsing.derivable_earley_dotted_iff`, language correctness `Cslib.Algorithms.Lean.Parsing.language_earleySchema`, and the executable finite-chart recognizer `Cslib.Algorithms.Lean.Parsing.earleyRecognize` (`Cslib.Algorithms.Lean.Parsing.earleyRecognize_eq_true_iff`) for arbitrary CFGs ([#14898](https://github.com/cslib-community/cslib-frontier/issues/14898)). |

## Chapter 21: II.9 Automata for Matching Patterns

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| II ch. 9 Corollary 7.4, State bound for partial suffix automata | Corollary | 439 | **Covered.** `Cslib.Algorithms.Lean.SuffixAutomaton.card_endposState_le` in [SuffixAutomaton/SizeBounds.lean](../CslibFrontier/Algorithms/Lean/SuffixAutomaton/SizeBounds.lean) bounds the active states of the minimal suffix automaton by `2 * w.length - 1` for `2 ≤ w.length`, together with `Cslib.Algorithms.Lean.SuffixAutomaton.card_endposState_nil`, `Cslib.Algorithms.Lean.SuffixAutomaton.card_endposState_singleton`, tightness `Cslib.Algorithms.Lean.SuffixAutomaton.card_endposState_extremal`, and `Cslib.Algorithms.Lean.SuffixAutomaton.eq_cons_replicate_of_card_endposState_eq` ([Chapter II.9 map](handbook-2-9-automata-for-matching-patterns.md); [#14896](https://github.com/cslib-community/cslib-frontier/issues/14896)). |

## Chapter 22: II.10 Symbolic Dynamics and Finite Automata

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| II ch. 10 Proposition 2.2, Sofic shifts and recognizable block languages | Proposition | 467–468 | **Covered.** `Cslib.SymbolicDynamics.Subshift.isSofic_iff_isRegular` in [SoficShift.lean](../CslibFrontier/Computability/SymbolicDynamics/SoficShift.lean) proves that a two-sided subshift is sofic if and only if its finite block language is regular ([#14897](https://github.com/cslib-community/cslib-frontier/issues/14897)). |
| II ch. 10 Theorem 12.2, Krieger embedding theorem | Theorem | 503 | **Covered, source corrected.** The printed statement omits mixing of the target shift of finite type ([issue](https://github.com/cslib-community/cslib-frontier/issues/14907), witnessed by `Cslib.SymbolicDynamics.fullTwoShift_properlyEmbeds_reducible_equal_entropy`). `Cslib.SymbolicDynamics.Subshift.properlyEmbeds_iff_of_isMixing_isSFT` in [KriegerEmbedding.lean](../CslibFrontier/Computability/SymbolicDynamics/KriegerEmbedding.lean) proves [Krieger's original Theorem 3](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/on-the-subsystems-of-topological-markov-chains/1A63D60F432986459082642274B03DB3) for mixing SFT targets. |

## Chapter 24: III.1 Tree Languages

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| III ch. 1 Proposition 6.2, Regular tree grammars generate exactly the recognizable tree languages | Proposition | 15 | **Covered.** `Cslib.Automata.Tree.isRegular_iff_exists_regularTreeGrammar` and `Cslib.Automata.Tree.isRegular_iff_exists_normalForm_regularTreeGrammar` in [Tree/Grammar.lean](../CslibFrontier/Computability/Automata/Tree/Grammar.lean) prove the equivalence over any finite ranked alphabet, including `(Σ, X)`-trees with a frontier alphabet via `Cslib.Automata.Tree.RankedAlphabet.withLeaves` in [Tree/Yield.lean](../CslibFrontier/Computability/Automata/Tree/Yield.lean) ([#14899](https://github.com/cslib-community/cslib-frontier/issues/14899)). |
| III ch. 1 Propositions 14.2–14.3, Context-free languages as yields of recognizable tree languages | Proposition | 33 | **Partial.** `Cslib.Automata.Tree.isContextFree_iff_exists_isRegular_yield`, `Cslib.Automata.Tree.IsRegular.isContextFree_yieldLanguage`, and `Cslib.Automata.Tree.isRegular_derivationTrees` in [Tree/Yield.lean](../CslibFrontier/Computability/Automata/Tree/Yield.lean) establish bottom-up recognizability of CFG [production trees](https://github.com/cslib-community/cslib-frontier/issues/14913) and the bidirectional yield characterization over finite alphabets. The deterministic top-down recognizer refinement remains [tracked](https://github.com/cslib-community/cslib-frontier/issues/14909). |

## Chapter 27: III.4 Two-Dimensional Languages

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| III ch. 4 Theorem 8.2, Tiling recognition and existential MSO on finite pictures | Theorem | 249 | **Covered.** `Cslib.Picture.isRecognizable_iff_emsoDefinable` in [Picture/EMSO.lean](../CslibFrontier/Computability/Languages/Picture/EMSO.lean) proves the equivalence between tiling-recognizable and existential-MSO-definable finite rectangular picture languages over finite alphabets ([#14908](https://github.com/cslib-community/cslib-frontier/issues/14908)). |

## Chapter 28: III.5 Basics of Term Rewriting

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| III ch. 5 Theorem 3.1, Critical Pair Lemma | Lemma | 280 | **Covered.** `Cslib.TermRewriting.locallyConfluent_iff_criticalPairs_joinable` and `Cslib.TermRewriting.locallyConfluent_sum_iff_criticalPairs_joinable` in [CriticalPair.lean](../CslibFrontier/Foundations/TermRewriting/CriticalPair.lean) characterize local confluence of first-order term rewriting systems by joinability of all critical pairs ([#14902](https://github.com/cslib-community/cslib-frontier/issues/14902)). |

## Chapter 29: III.6 ω-Languages

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| III ch. 6 Theorem 4.1, Closure of the ω-Kleene closure of a language family | Theorem | 369 | **Covered.** [OmegaKleeneClosure.lean](../CslibFrontier/Computability/Languages/OmegaKleeneClosure.lean) proves `Cslib.Language.AbstractFamily.omegaKleene_sup`, `Cslib.Language.AbstractFamily.omegaKleene_inf_regular`, `Cslib.Language.AbstractFamily.omegaKleene_homImage_epsFree`, `Cslib.Language.AbstractFamily.omegaKleene_homPreimage`, `Cslib.Language.AbstractFamily.omegaKleene_hmul`, and (for full AFLs) `Cslib.Language.AbstractFamily.omegaKleene_homImage`, extending pinned CSLib's `Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow` ([#14901](https://github.com/cslib-community/cslib-frontier/issues/14901)). |

## Chapter 30: III.7 Languages, Automata, and Logic

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| III ch. 7 Theorem 3.1, MSO on finite words and regular languages | Theorem | 396 | **Partial.** `Cslib.Logic.WordMSO.definable_iff_isRegular` in [OfRegular.lean](../CslibFrontier/Logics/SecondOrder/WordMSO/OfRegular.lean) gives the equivalence on finite alphabets. The source also requires effective conversions, while `Cslib.Logic.WordMSO.dfaSentence` is noncomputable. |
| III ch. 7 Theorem 3.6, MSO on finite trees and finite tree automata | Theorem | 402 | **Partial.** `Cslib.Logic.TreeMSO.definable_iff_isRegular` in [TreeMSO/OfRegular.lean](../CslibFrontier/Logics/SecondOrder/TreeMSO/OfRegular.lean) (with [TreeMSO/ToRegular.lean](../CslibFrontier/Logics/SecondOrder/TreeMSO/ToRegular.lean)) proves the equivalence over finite ranked alphabets, while `Cslib.Logic.TreeMSO.dftaSentence` is noncomputable and the formula-to-automaton direction is not packaged as an executable conversion ([#14912](https://github.com/cslib-community/cslib-frontier/issues/14912)). |
| III ch. 7 Theorem 4.4, McNaughton–Papert equivalence | Theorem | 412 | **Covered.** `Cslib.Logic.WordMSO.foDefinable_iff_isStarFree` in [McNaughtonPapert.lean](../CslibFrontier/Logics/SecondOrder/WordMSO/McNaughtonPapert.lean) gives the equivalence for first-order logic with order and letter predicates. |
| III ch. 7 Theorem 5.4, Effective Büchi and MSO equivalence on infinite words | Theorem | 425 | **Partial.** [BuchiOmega.lean](../CslibFrontier/Logics/SecondOrder/WordMSO/BuchiOmega.lean) proves `Cslib.Logic.WordMSO.omegaDefinable_iff_isRegular` and gives executable `Cslib.Logic.WordMSO.sentenceToFinBuchi`. The construction `Cslib.Logic.WordMSO.buchiSentence` in the reverse direction is noncomputable. |
| III ch. 7 Theorem 6.8, Decidability of S2S | Theorem | 446 | **Covered.** [S2S.lean](../CslibFrontier/Logics/SecondOrder/S2S.lean) provides computable satisfiability, validity, and theory decision procedures `Cslib.Logic.S2S.s2sSatTest` (`Cslib.Logic.S2S.s2sSatTest_eq_true_iff`), `Cslib.Logic.S2S.s2sValidTest` (`Cslib.Logic.S2S.s2sValidTest_eq_true_iff`), and `Cslib.Logic.S2S.decidableS2STheory` via computable parity-tree complementation in [Tree/InfiniteComplementation.lean](../CslibFrontier/Computability/Automata/Tree/InfiniteComplementation.lean) and parity-game emptiness in [Tree/Infinite.lean](../CslibFrontier/Computability/Automata/Tree/Infinite.lean) ([#14900](https://github.com/cslib-community/cslib-frontier/issues/14900)). |

## Chapter 31: III.8 Partial Commutation and Traces

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| III ch. 8 Proposition 2.5, Unique Foata normal form for traces | Proposition | 464 | **Covered.** `Cslib.Language.Trace.existsUnique_foataNormalForm` (with `Cslib.Language.Trace.foataEquiv` and `Cslib.Language.Trace.mem_foataStep_iff_exists_depHeight`) in [Trace/FoataNormalForm.lean](../CslibFrontier/Computability/Languages/Trace/FoataNormalForm.lean) proves existence and uniqueness of the Cartier–Foata normal form over the trace monoid in [Trace/Basic.lean](../CslibFrontier/Computability/Languages/Trace/Basic.lean) ([#14903](https://github.com/cslib-community/cslib-frontier/issues/14903)). |
