<!-- Authors: Christian Reitwiessner -->

# Handbook of Formal Languages (1997) coverage audit (audited chapters)

Statement-level coverage audit of Grzegorz Rozenberg and Arto Salomaa, eds., *Handbook of Formal
Languages*, first edition, Springer, 1997 (`RozenbergSalomaa1997`), restricted to the chapters
audited item by item: [Chapter 2: I.2 Regular Languages](#chapter-2-i2-regular-languages) and
[Chapter 8: I.8 Codes](#chapter-8-i8-codes). Each audited chapter lists every numbered definition,
theorem, lemma, corollary, fact and example; Chapter I.8 also lists its propositions and remarks,
and the figures and tables that state claims. Chapters not listed here are not audited at the
item level; the [selected-results audit](rozenberg-salomaa-1997.md) maps chosen results from them,
and the [Handbook project issue](https://github.com/cslib-community/cslib-frontier/issues/9974)
tracks all 33 chapters.

**Source.** [Volume I, Word, Language, Grammar](https://link.springer.com/book/10.1007/978-3-642-59136-5)
([scan](https://faculty.sist.shanghaitech.edu.cn/faculty/songfu/course/spring2018/CS131/Handbook-Formal-languages/1.pdf),
SHA-256 `10c9ada5ed1f981a5dd3b0ca85f84686d797216ffa54a1b6e1cb3768e2a83bab`). Page locators are the
printed page numbers; in this scan, printed page *p* is PDF page *p* + 20 in Chapter I.2 and PDF
page *p* + 19 in Chapter I.8.

**Library snapshot.** Frontier `ed54ef8da9786bf5ee2d339bc802fd1fbe2ae9c1` for Chapter I.2 and
`28c96b4d80176e854a52dde1f7814165ab2be5ea` for Chapter I.8, with the pinned CSLib and Mathlib
revisions in [lake-manifest.json](../lake-manifest.json). Source inspection of the Lean
declarations named below; registry entries cited by name live in `CslibFrontierResults/Entries/`.
`Covered, source corrected` marks items whose printed statement is false in part: the true part is
proved and the false part is refuted by a counterexample in Lean.

## Chapter 2: I.2 Regular Languages

Sheng Yu, *Regular Languages*, Vol. I, pp. 41–110. All 72 numbered items are listed (44 theorems,
4 corollaries, 7 lemmas, 1 fact, 1 definition, 15 examples). §5.1.3 (an open problem) and §5.2
(time and space complexity) contain no numbered items. Progress is tracked in
[#14852](https://github.com/cslib-community/cslib-frontier/issues/14852).

**Coverage.** 44 of the 59 formalizable items are covered (74.6%): 40 directly and 4 with source
corrections. 4 are partial and 11 are not located, mostly in §3.4–3.5 (star height beyond height
zero, extended finite automata, loop-free AFA and density).

**Not reusable (13 items).** Examples 1.1, 2.1–2.4 and 3.1–3.4 work through fixed automata,
morphisms or expressions and state nothing general. Examples 4.4 and 4.5 apply Lemmas 4.3 and 4.4
to `{aⁿbⁿ}`; given those iff-characterizations, their conclusions are just the non-regularity of
the padded languages. Lemma 2.1 completes partial DFAs, but every DFA model in the library (Mathlib
`DFA`, CSLib `DA.FinAcc`) has a total transition function. Fact 5.1 is a step inside the proof of
Theorem 5.1.

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 2 Example 1.1, A morphism and a substitution on fixed words | Example | 45 | **Not reusable.** Evaluates one morphism and one substitution on `baca`. |
| I ch. 2 Example 2.1, A concrete DFA | Example | 47 | **Not reusable.** The four-state DFA of Figure 2. |
| I ch. 2 Lemma 2.1, Every DFA language has a complete DFA | Lemma | 48 | **Not reusable.** The library's DFA models are complete by definition, so there is no partial DFA to complete. |
| I ch. 2 Theorem 2.1, DFA languages are closed under union and intersection | Theorem | 48 | **Covered.** Pinned CSLib's `Cslib.Language.IsRegular.add` and `Cslib.Language.IsRegular.inf` in `Cslib.Computability.Languages.RegularLanguage`. |
| I ch. 2 Theorem 2.2, DFA languages are closed under complementation | Theorem | 49 | **Covered.** Pinned CSLib's `Cslib.Language.IsRegular.compl`. |
| I ch. 2 Lemma 2.2, An n-state NFA has an equivalent DFA with at most 2^n states | Lemma | 50 | **Covered.** `NFA.stateComplexity_accepts_le` in [StateComplexity/Reverse.lean](../CslibFrontier/Computability/Languages/StateComplexity/Reverse.lean), with tightness `Language.exists_nfa_stateComplexity_eq` (registry entry `state-complexity-nfa-determinization`). |
| I ch. 2 Theorem 2.3, Removing λ-transitions | Theorem | 52 | **Covered.** Pinned CSLib's `Cslib.Language.IsRegular.iff_epsilon_nfa` (ε-NFA languages are exactly NFA languages). |
| I ch. 2 Theorem 2.4, An n-state NNFA has an equivalent DFA with at most 2^n states | Theorem | 54 | **Covered.** Mathlib NFAs have a set of start states, so `NFA.stateComplexity_accepts_le` is this bound. |
| I ch. 2 Theorem 2.5, NNFA acceptance as a Boolean matrix product | Theorem | 54 | **Covered.** `NFA.mem_accepts_iff_matrix` in [NFAMatrix.lean](../CslibFrontier/Computability/Automata/NFAMatrix.lean) (registry entry `nfa-matrix-representation`). |
| I ch. 2 Example 2.2, A concrete AFA | Example | 56 | **Not reusable.** Defines one three-state AFA by its table of Boolean functions. |
| I ch. 2 Theorem 2.6, Language equations of AFA form have a unique solution | Theorem | 59 | **Covered.** `AFA.isSolution_iff` in [AFAEquations.lean](../CslibFrontier/Computability/Automata/AFAEquations.lean) (registry entry `afa-language-equations`). |
| I ch. 2 Theorem 2.7, An AFA's languages solve its equational representation | Theorem | 59 | **Covered.** `AFA.eq_accepts_of_isSolution`. |
| I ch. 2 Theorem 2.8, Solutions of such systems are regular | Theorem | 59 | **Covered.** `AFA.eq_accepts_of_isSolution`, applied to the AFA `⟨q₀, accept, g⟩` built from the system's data: the first component `X_{q₀}` of a solution is the language accepted by that AFA. |
| I ch. 2 Theorem 2.9, AFA normal form | Theorem | 59 | **Covered.** `AFA.accepts_normalize` in [AFA.lean](../CslibFrontier/Computability/Automata/AFA.lean) (registry entry `afa-normal-form-nnfa`). |
| I ch. 2 Theorem 2.10, Equivalent AFA without negations | Theorem | 60 | **Covered.** `AFA.exists_isMonotone_accepts_eq` in [AFANegationFree.lean](../CslibFrontier/Computability/Automata/AFANegationFree.lean) (registry entry `afa-without-negations`). |
| I ch. 2 Theorem 2.11, Negation-free AFA with at most one extra state | Theorem | 60 | **Covered.** `AFA.exists_isMonotone_accepts_eq_option`. |
| I ch. 2 Example 2.3, Equational representation of a four-state s-AFA | Example | 60 | **Not reusable.** One fixed system of equations, for the words over {a, b} without six consecutive a's. |
| I ch. 2 Theorem 2.12, An n-state AFA has an equivalent NNFA with at most 2^n states | Theorem | 61 | **Covered.** `AFA.accepts_reverse_toNFA_reverseDFA` (registry entry `afa-normal-form-nnfa`). |
| I ch. 2 Theorem 2.13, The reversal of an n-state AFA language has a 2^n-state DFA | Theorem | 61 | **Covered.** `AFA.stateComplexity_reverse_accepts_le` (registry entry `afa-reversal-dfa`). |
| I ch. 2 Theorem 2.14, 2^k-state DFA and (k+1)-state s-AFA for the reversal | Theorem | 62 | **Covered, source corrected.** The "only if" part is `DFA.exists_isSAFA_accepts_eq_reverse`. The "if" part fails for k = 0: `AFA.two_le_stateComplexity_reverse_startsWith`; Theorem 2.13 gives 2^(k+1) states instead. |
| I ch. 2 Corollary 2.1, An n-state DFA's reversal has an s-AFA with ⌈log₂ n⌉ + 1 states | Corollary | 62 | **Covered.** `DFA.exists_isSAFA_clog`. |
| I ch. 2 Example 2.4, Outputs of a concrete transducer | Example | 68 | **Not reusable.** The transducer of Figure 9 on fixed inputs. |
| I ch. 2 Theorem 2.15, Rational relations as morphic images of regular languages | Theorem | 68 | **Partial.** The "only if" direction is Nivat's theorem, `Cslib.Automata.RationalTransducer.exists_nivat_representation` in [Transducers/Rational.lean](../CslibFrontier/Computability/Automata/Transducers/Rational.lean), stated for the transduction of every language. The converse follows from `ofHom`, `ofPreimage`, `exists_ofInterRegular` and `comp` there, but is not stated. |
| I ch. 2 Theorem 2.16, Inverses of finite transductions | Theorem | 68 | **Covered.** `Cslib.Automata.RationalTransducer.translates_inv_iff`. |
| I ch. 2 Theorem 2.17, Standard form for finite transducers | Theorem | 69 | **Not located.** `RationalTransducer` moves already read and write at most one letter, and there is no word-labelled transducer model to convert from. |
| I ch. 2 Example 3.1, Words containing abcc | Example | 71 | **Not reusable.** A regular expression for one fixed language. |
| I ch. 2 Example 3.2, Words without two consecutive 1's | Example | 71 | **Not reusable.** A regular expression for one fixed language. |
| I ch. 2 Example 3.3, Words with an odd number of b's | Example | 71 | **Not reusable.** A regular expression for one fixed language. |
| I ch. 2 Example 3.4, A λ-NFA for a fixed expression | Example | 72 | **Not reusable.** Applies the construction of §3.2.1 to a(a + b)a*b. |
| I ch. 2 Theorem 3.1, Regular expressions to finite automata | Theorem | 74 | **Covered.** Pinned CSLib's `RegularExpression.language_toEpsilonNA` and `Cslib.Language.IsRegular.regex`; the converse (Kleene's theorem) is `Cslib.Language.IsRegular.iff_regex`. |
| I ch. 2 Definition 3.1, Extended finite automata | Definition | 75 | **Not located.** No automaton model with regular-expression-labelled transitions. |
| I ch. 2 Example 3.5, Star height of two expressions | Example | 77 | **Covered.** Both claims are checked by `example`s in [StarHeight.lean](../CslibFrontier/Computability/Languages/StarHeight.lean), on top of `RegularExpression.starHeight` and `Cslib.Language.IsRegular.starHeight_le_iff`. |
| I ch. 2 Theorem 3.2, Regular languages of every star height | Theorem | 77 | **Not located.** Only height zero is characterized (`Cslib.Language.IsRegular.starHeight_eq_zero_iff`). |
| I ch. 2 Theorem 3.3, Star height is decidable | Theorem | 78 | **Not located.** |
| I ch. 2 Theorem 3.4, Star-free iff aperiodic | Theorem | 79 | **Covered.** `Cslib.Language.isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid` in [WordMSO/Schutzenberger.lean](../CslibFrontier/Logics/SecondOrder/WordMSO/Schutzenberger.lean). |
| I ch. 2 Theorem 3.5, Star-free iff accepted by a loop-free AFA | Theorem | 79 | **Not located.** No loop-free AFA predicate. |
| I ch. 2 Theorem 3.6, Regular languages of polynomial density | Theorem | 80 | **Not located.** No density function for languages. |
| I ch. 2 Theorem 3.7, Polynomial density is O(n^(k-1)) for a k-state DFA | Theorem | 81 | **Not located.** |
| I ch. 2 Theorem 3.8, Density under prefix, infix, suffix, union, intersection, catenation, morphisms and fractional parts | Theorem | 81 | **Not located.** |
| I ch. 2 Theorem 3.9, Star height one as finite-substitution images of polynomial density | Theorem | 82 | **Not located.** |
| I ch. 2 Theorem 3.10, No regular density strictly between n^k and n^(k+1) | Theorem | 82 | **Not located.** |
| I ch. 2 Theorem 3.11, Regular densities are polynomial or exponential | Theorem | 82 | **Not located.** |
| I ch. 2 Lemma 4.1, Pumping lemma | Lemma | 83 | **Covered.** `Cslib.Language.IsRegular.hasPumpingProperty` in [RegularityConditions.lean](../CslibFrontier/Computability/Languages/RegularityConditions.lean); Mathlib's `DFA.pumping_lemma` for automata. |
| I ch. 2 Example 4.1, A nonregular language with the pumping property | Example | 84 | **Covered.** `Language.hasPumpingProperty_hashPad` and `Language.IsRegular.of_hashPad` in [PumpingNotSufficient.lean](../CslibFrontier/Computability/Languages/PumpingNotSufficient.lean) (registry entry `pumping-not-sufficient-hash-pad`). |
| I ch. 2 Example 4.2, Two more nonregular languages with the pumping property | Example | 84 | **Partial.** Language (1) is Example 4.1 over a one-letter alphabet, with the fresh letter as `a`; language (2) is not formalized. |
| I ch. 2 Lemma 4.2, Pumping in context | Lemma | 85 | **Covered.** `Language.IsRegular.hasContextPumpingProperty` in [ContextPumping.lean](../CslibFrontier/Computability/Languages/ContextPumping.lean) (registry entry `regular-pumping-in-context`). |
| I ch. 2 Example 4.3, A nonregular language satisfying Lemma 4.2 | Example | 85 | **Covered, source corrected.** The non-regularity claim holds: `Language.IsRegular.of_dollarPad`. The pumping claim is false: for the nonregular `Language.not_isRegular_nonPrimeLength`, the padded language fails Lemma 4.2 (`Language.not_pumping_in_context_dollarPad_nonPrimeLength`, in [DollarPad.lean](../CslibFrontier/Computability/Languages/DollarPad.lean)). |
| I ch. 2 Lemma 4.3, Jaffe's characterization of regularity | Lemma | 86 | **Covered.** `Cslib.Language.isRegular_iff_hasJaffePumping` and `Cslib.Language.isRegular_iff_hasJaffeCancellation` (registry entry `jaffe-necessary-sufficient-pumping`). |
| I ch. 2 Example 4.4, L# for {aⁿbⁿ} fails Lemma 4.3 | Example | 87 | **Not reusable.** Follows from Lemma 4.3 and the non-regularity of L#. |
| I ch. 2 Lemma 4.4, Block pumping characterization of regularity | Lemma | 87 | **Covered.** `Language.isRegular_iff_hasBlockPumping` and `Language.isRegular_iff_hasBlockCancellation` in [BlockPumping.lean](../CslibFrontier/Computability/Languages/BlockPumping.lean) (registry entry `block-pumping-lemma`). |
| I ch. 2 Example 4.5, The dollar-padded {aⁿbⁿ} fails Lemma 4.4 | Example | 87 | **Not reusable.** Follows from Lemma 4.4 and the non-regularity of the padded language. |
| I ch. 2 Theorem 4.1, Closure properties of regular languages | Theorem | 88 | **Covered.** Pinned CSLib's `Cslib.Language.IsRegular.add`, `Cslib.Language.IsRegular.inf`, `Cslib.Language.IsRegular.compl`, `Cslib.Language.IsRegular.mul`, `Cslib.Language.IsRegular.kstar` and `Cslib.Language.IsRegular.reverse`. |
| I ch. 2 Theorem 4.2, Closure under finite transductions | Theorem | 88 | **Covered.** `Cslib.LanguageFamily.IsCone.closedUnderTransduction` with `Cslib.LanguageFamily.regular_isFullAFL` in [AFL.lean](../CslibFrontier/Computability/Languages/AFL.lean). |
| I ch. 2 Theorem 4.3, Closure under prefix, suffix, infix, morphisms, finite substitution and their inverses | Theorem | 89 | **Covered.** (1)–(3): `Language.IsRegular.prefixes`, `Language.IsRegular.suffixes`, `Language.IsRegular.infixes` in [RegularFactors.lean](../CslibFrontier/Computability/Languages/RegularFactors.lean); (4): `Cslib.Language.IsRegular.image`; (6): `Cslib.Language.IsRegular.preimage`; (5), (7): special cases of `Language.IsRegular.subst` and `Language.IsRegular.substPreimage`. |
| I ch. 2 Theorem 4.4, Closure under regular substitution and its inverse | Theorem | 90 | **Covered.** `Language.IsRegular.subst` and `Language.IsRegular.substPreimage` in [RegularSubstitution.lean](../CslibFrontier/Computability/Languages/RegularSubstitution.lean) (registry entry `regular-closure-substitution`). |
| I ch. 2 Theorem 4.5, Closure under quotients by arbitrary languages, min and max | Theorem | 91 | **Covered.** (1), (2): `Cslib.Language.IsRegular.leftQuotient` and `Cslib.Language.IsRegular.rightQuotient` in [RegularLanguage.lean](../CslibFrontier/Computability/Languages/RegularLanguage.lean); (3), (4): `Language.IsRegular.prefixMinimal` and `Language.IsRegular.prefixMaximal` in [PrefixFractional.lean](../CslibFrontier/Computability/Languages/PrefixFractional.lean). |
| I ch. 2 Theorem 4.6, Closure under fractional parts | Theorem | 92 | **Covered.** `Language.IsRegular.fractionalPart` (registry entry `regular-closure-min-max-fractional`). |
| I ch. 2 Lemma 4.5, Words reaching the same DFA state are Nerode-equivalent | Lemma | 93 | **Covered.** Pinned CSLib's `Cslib.Automata.DA.FinAcc.stateCongruence_le_nerodeCongruence`. |
| I ch. 2 Theorem 4.7, Myhill–Nerode characterization of regularity | Theorem | 93 | **Covered.** Pinned CSLib's `Language.IsRegular.iff_finite_nerodeQuotient` in `Cslib.Computability.Languages.MyhillNerode`. |
| I ch. 2 Theorem 4.8, Minimum number of DFA states | Theorem | 93 | **Covered.** Pinned CSLib's `Language.dfa_num_state_min` (lower bound) and `Language.nerodeCongruenceDA_language_eq` (attained by the Nerode automaton). |
| I ch. 2 Corollary 4.1, Characterization of minimum-state DFA | Corollary | 93 | **Partial.** The "only if" direction is pinned CSLib's `Cslib.Automata.DA.FinAcc.unique_minimal`, which matches each state of a minimal DFA with the Nerode class of the words reaching it. The "if" direction is not stated. |
| I ch. 2 Theorem 4.9, Reversal and subset construction give a minimum DFA for the reversed language | Theorem | 94 | **Covered.** `DFA.toNFA_reverse_toDFA_accepts` (the subset automaton of the reversed DFA accepts the reversed language) and `DFA.stateComplexity_reverse_eq_encard_range` (for a DFA whose states are all reachable, its reachable states are as many as in a minimum DFA; registry entry `brzozowski-minimization`). Double reversal, the resulting minimization algorithm for the original language, applies this twice. |
| I ch. 2 Theorem 4.10, Minimum number of states of an s-AFA | Theorem | 95 | **Covered, source corrected.** The upper bound ⌈log₂ k⌉ + 1 is `Language.exists_isSAFA_clog_of_stateComplexity_reverse_le` (registry entry `safa-min-states`). The printed lower bound fails (`AFA.two_le_stateComplexity_reverse_startsWith`); `AFA.stateComplexity_reverse_accepts_le` gives ⌈log₂ k⌉. |
| I ch. 2 Corollary 4.2, Lower bound on NFA states from the reversal | Corollary | 95 | **Covered, source corrected.** The printed bound ⌈log₂ k⌉ + 1 is off by one: `Language.exists_nfa_four_le_stateComplexity_reverse`. The corrected bound ⌈log₂ k⌉ is `NFA.stateComplexity_reverse_accepts_le` (registry entry `nfa-size-reversal-lower-bound`). |
| I ch. 2 Theorem 4.11, NFA size bounds both the language and its reversal | Theorem | 95 | **Covered.** `NFA.stateComplexity_accepts_le` (bound for L) and `NFA.stateComplexity_reverse_accepts_le` (bound for the reversal) in [StateComplexity/NFAReversal.lean](../CslibFrontier/Computability/Languages/StateComplexity/NFAReversal.lean). |
| I ch. 2 Theorem 5.1, Lower bound for catenation | Theorem | 97 | **Covered.** `Language.exists_stateComplexity_mul_eq` in [StateComplexity/Concat.lean](../CslibFrontier/Computability/Languages/StateComplexity/Concat.lean) (registry entry `state-complexity-catenation`). |
| I ch. 2 Fact 5.1, A step in the proof of Theorem 5.1 | Fact | 98 | **Not reusable.** Proof-local claim about one witness automaton. |
| I ch. 2 Theorem 5.2, Upper bound for catenation | Theorem | 100 | **Covered.** `DFA.stateComplexity_accepts_mul_le_sub`. |
| I ch. 2 Theorem 5.3, Catenation with a one-state DFA language | Theorem | 100 | **Covered.** `DFA.stateComplexity_accepts_mul_le_of_card_eq_one` (upper bound) and `Language.exists_stateComplexity_mul_top_eq` (worst-case witness). |
| I ch. 2 Theorem 5.4, Star bound in the number of accepting non-start states | Theorem | 100 | **Partial.** Only the case giving Corollary 5.1's bound is stated (`DFA.stateComplexity_accepts_kstar_le`). The finer bound 2^(n-1) + 2^(n-k-1) is not stated separately. |
| I ch. 2 Corollary 5.1, Upper bound for star | Corollary | 101 | **Covered.** `DFA.stateComplexity_accepts_kstar_le` and `Language.stateComplexity_kstar_le` in [StateComplexity/Star.lean](../CslibFrontier/Computability/Languages/StateComplexity/Star.lean) (registry entry `state-complexity-kleene-star`). |
| I ch. 2 Theorem 5.5, Lower bound for star | Theorem | 101 | **Covered.** `Language.exists_stateComplexity_kstar_eq`. |

## Chapter 8: I.8 Codes

Helmut Jürgensen and Stavros Konstantinidis, *Codes*, Vol. I, pp. 511–607. All 107 numbered items
are listed (46 theorems, 20 definitions, 14 examples, 7 propositions, 5 lemmas, 4 corollaries, 4
remarks, the 4 figures that state claims and 3 tables). The 20 rows of Table 9.1 are listed
separately, since each cites its own result, so the table below has 126 rows. Figures
1.1, 2.1–2.4, 3.1–3.3 and 4.1 only illustrate and are not listed; §1 and §13 contain no numbered
items. The chapter fixes a finite alphabet with at least two letters (p. 522); most Lean
statements hold over any alphabet. Lean names are in the `Cslib.Language` namespace unless
qualified otherwise. Progress is tracked in
[#14856](https://github.com/cslib-community/cslib-frontier/issues/14856).

The bounded index sets ≤ω, ≤−ω and ≤ζ (p. 518) have no separate Lean predicates. A ≤η-message is a
message for one of the unbounded index sets up to η, so a ≤η-code is a code for each of them; rows
on η-codes count the bounded cases as covered when the unbounded ones are. Channels are modelled
on instances of finite and right-infinite word schemata only (registry entry
`p-channels-error-correcting-codes`), so channel items for η = −ω or η = ζ are partial.

**Coverage.** 78 of the 122 formalizable items are covered (63.9%): 75 directly and 3 with source
corrections. 32 are partial and 12 are not located. A row counts as covered only when the registry
entries it relies on have passed a primary-source check; parts registered as `.recorded` are listed
but leave the row partial (Figure 6.2 and Theorems 11.4 and 11.5). Most gaps are in the channel
model of §3–§5 (left- and bi-infinite messages, insertion and substitution channels, Theorem 4.2),
in decidability results whose procedures are in cited papers (Theorem 3.2 for infinite messages,
seven rows of Table 9.1, the abstract storage types of §9), in Theorem 6.3, in Theorem 10.1 for
infinite thin codes, and in Theorems 11.5(1)–(2) and 11.9–11.11.

**Not reusable (4 items).** Remark 2.1 says that equivalent factorizations of a finite or
one-sided infinite schema are equal; the Lean factorizations of such schemata are compared by
equality, so there is nothing to prove. Remark 7.1 is `Set.compl_subset_compl` once a dependence
system is identified with its dependent sets. Definition 8.1 introduces implicational conditions
as syntax; the library defines each condition of Table 8.1 directly as a pointed-monoid predicate
and proves its invariance one by one. The Table 9.1 row for m-intercodes records an open problem.

**Unnumbered statements.** Most of §6 (pp. 545–558) defines code classes by unnumbered conditions,
(C_code) to (C_refl), with remarks on their inclusions; these are covered by the registry entries
`codes-generate-free-submonoids`, `n-codes-hierarchy`, `prefix-suffix-bifix-infix-outfix-hypercodes`,
`n-ps-codes-collapse`, `n-ps-codes-and-n-codes`, `shuffle-codes-of-index-n`,
`intercodes-of-index-n`, `intercode-hierarchy-separations`, `intercodes-bifix-uniformly-synchronous`,
`circular-codes-uniformly-synchronous`, `precircular-codes-hierarchy`,
`semaphore-codes-infix-characterization`, `semaphore-codes-not-dependence-definable`,
`reflective-codes`, `bifix-codes-incomparable-with-p-infix-s-infix` and
`code-class-dependence-systems`. Three printed claims there are defective: the condition
(C_g-3-ps) of p. 551 defines exactly the 3-ps-codes (`isNPSCode_three_iff`), so the intended
definition of [49] is unknown; 𝓛_inter equals 𝓛_b ∩ 𝓛_unif-synch ∩ Q instead of being a proper
subclass of it (p. 555; `isIntercode_iff_isBiprefix_isUniformlySynchronous`); and (C_precirc)
(p. 557) needs `ts = v₀` in place of the printed `st = v₀`. Not located among the unnumbered
statements: the embedding results of p. 585 credited to [108], [109], [23], [7], [9] and [55]
(the embedding of finite prefix codes into finite maximal prefix codes is
`exists_maximalPrefixCode_superset`), the size and completeness claims for Markov's K(i, n)
(p. 591), the redundancy asymptotics of Example 12.1 (p. 598, footnote 52), and the remark of
p. 570 that the 4-ps-, 3-ps-, g-3-ps- and m-intercodes of index n have implicational
characterizations.

| Item | Kind | Page | Disposition & Lean mapping |
| --- | --- | --- | --- |
| I ch. 8 Definition 2.1, Factorizations of word schemata and their equivalence | Definition | 519 | **Covered.** Finite messages: lists of codewords and `List.flatten`; right-infinite: `Cslib.ωSequence.flatten`; left-infinite: by reversal (`IsNegOmegaCode`); bi-infinite: `zetaFlatten` and `zetaFactorizations`, with equivalence as a shift of indices (registry entry `zeta-codes`). |
| I ch. 8 Remark 2.1, Equivalent factorizations of a non-bi-infinite schema are equal | Remark | 519 | **Not reusable.** Built into the definitions: only `IsZetaCode` compares factorizations up to a shift. |
| I ch. 8 Example 2.1, (010)^ζ has infinitely many factorizations over {010, 010010} | Example | 521 | **Not located.** A claim about one bi-infinite word; it can be stated with `zetaFactorizations`. |
| I ch. 8 Definition 3.1, Channels and stationary channels | Definition | 522 | **Partial.** `Channel` (a relation on `WordInstance`s), `Channel.IsStationary` and `Channel.outputs` (registry entry `p-channels-error-correcting-codes`), for finite and right-infinite word schemata only. |
| I ch. 8 Definition 3.2, γ-admissible factorizations | Definition | 523 | **Partial.** `Channel.IsAdmissible`, for finite and right-infinite word schemata only; the variant with empty factors used by Definitions 4.2–4.4 is `Channel.IsAdmissibleFor`. |
| I ch. 8 Definition 3.3, P-channels | Definition | 524 | **Partial.** `Channel.IsPChannel`, with P0–P3 as `Channel.PreservesFiniteness`, `Channel.HasAdmissibleFactorizations`, `Channel.IsContextIndependent` and `Channel.EmptyToEmpty`, for finite and right-infinite word schemata only. The remark after it is false as printed: the relation {(y \| y)} violates P2 (`Channel.not_isContextIndependent_identity`); the noiseless channel that ignores positions is a P-channel (`Channel.isPChannel_noiseless`). |
| I ch. 8 Definition 3.4, Uniquely η-decodable languages | Definition | 525 | **Covered.** Mathlib's `InformationTheory.IsUniquelyDecodable` (η = \*), `IsOmegaCode` (ω), `IsNegOmegaCode` (−ω, by reversal) and `IsZetaCode` (ζ) (registry entries `omega-codes-are-codes`, `zeta-codes`). |
| I ch. 8 Definition 3.5, η-codes | Definition | 525 | **Covered.** The predicates of Definition 3.4; each excludes the empty word. |
| I ch. 8 Example 3.1, Four examples of η-codes | Example | 525–526 | **Covered.** (1) a private `example` checked by `decide` in [SardinasPatterson.lean](../CslibFrontier/Computability/Languages/SardinasPatterson.lean); (2) `isOmegaCode_of_forall_length_eq`, `isNegOmegaCode_of_forall_length_eq`, `not_isZetaCode_zeroOne_oneZero`; (3) `isOmegaCode_oneZeroOne_zeroOne`, `isNegOmegaCode_oneZeroOne_zeroOne`, `isZetaCode_oneZeroOne_zeroOne`; (4) `not_isOmegaCode_omegaCodeExample`, `isNegOmegaCode_omegaCodeExample`. |
| I ch. 8 Proposition 3.1, K_ζ ⊊ K_ω ⊊ K_* and K_ζ ⊊ K_−ω ⊊ K_* | Proposition | 526–527 | **Covered.** `IsZetaCode.isOmegaCode`, `IsZetaCode.isNegOmegaCode`, `IsOmegaCode.isUniquelyDecodable`, `IsNegOmegaCode.isUniquelyDecodable`; properness by Example 3.1(2), (4) (`isOmegaCode_and_isNegOmegaCode_incomparable`). |
| I ch. 8 Theorem 3.1, Codes via factorizations of periodic infinite words | Theorem | 527 | **Covered.** `isUniquelyDecodable_iff_forall_subsingleton_factorizations`, `isUniquelyDecodable_iff_forall_finite_factorizations`, `isUniquelyDecodable_iff_forall_finite_factorizations_append` (registry entry `codes-via-periodic-infinite-words`). |
| I ch. 8 Theorem 3.2, Deciding η-codes given by a DFA | Theorem | 527 | **Partial.** η = \*: `isUniquelyDecodable_accepts_iff` with the computable instance `instDecidableIsUniquelyDecodableAccepts` (registry entry `regular-code-decidability`); finite languages: `sardinasPatterson_eq_true_iff`. η = ω, −ω, ζ (the procedures of [20], [21]) are not formalized. |
| I ch. 8 Theorem 3.3, Being a code is undecidable for linear grammars | Theorem | 528 | **Covered.** `ListGrammar.not_exists_computablePred_isUniquelyDecodable_language` (base alphabet plus marker letters, as in the proof) and `ListGrammar.not_exists_computablePred_isUniquelyDecodable_language_markerFree` (every alphabet with two letters). |
| I ch. 8 Definition 4.1, (γ, η)-detecting and (γ, η)-correcting codes | Definition | 531 | **Partial.** `Channel.IsDetecting`, `Channel.IsCorrecting` (η = \*), `Channel.IsOmegaDetecting`, `Channel.IsOmegaCorrecting` (η = ω). η = −ω and ζ are not defined. |
| I ch. 8 Example 4.1, Correcting codes for deletion channels | Example | 532–533 | **Partial.** On the deletion channel `Channel.deletion` (δ(m, l)): (1) `Channel.not_isCorrecting_deletion_zeroOne_oneZero`; (2) `Channel.disjoint_outputs_deletion_example412`, `Channel.not_isCorrecting_deletion_example412`; (3) `Channel.outputs_deletion_zeroZeroZeroOne`, `Channel.outputs_deletion_zeroOneZeroOneOne`, `Channel.isOmegaCorrecting_deletion_example413`; (4) `Channel.isCorrecting_deletion_example414`, `Channel.not_isOmegaCorrecting_deletion_example414`. The claim of (3) that K is (γ, ζ)-correcting is not formalized. |
| I ch. 8 Proposition 4.1, Correction for infinite messages implies correction for finite ones | Proposition | 533 | **Partial.** The first statement for η = ω: `Channel.IsOmegaCorrecting.isCorrecting` (only P2 is used); the remark after it: `Channel.isOmegaCorrecting_deletion_zeros`, `Channel.not_isCorrecting_deletion_zeros`. Missing: η = −ω and ≤ω in the first statement, and the second statement (ζ). |
| I ch. 8 Theorem 4.1, Every SID channel is a P-channel | Theorem | 535 | **Partial.** Deletion channels only: `Channel.isPChannel_deletion` (registry entry `deletion-channel-p-channel`), on our own semantics for δ(m, l), since the formal semantics is in [59]. Insertion and substitution channels are not modelled. |
| I ch. 8 Theorem 4.2, (γ, \*)-correction is decidable for finite codes and SID channels | Theorem | 535 | **Not located.** Needs insertion and substitution channels and the overlap analysis of [70]. |
| I ch. 8 Definition 4.2, Uniformly (γ, η)-synchronous codes | Definition | 535 | **Partial.** η = \*: `Channel.IsUniformlySynchronous` (registry entry `channel-synchronization-decodability`) and, for the noiseless channel, `IsUniformlySynchronous` (registry entry `uniformly-synchronous-codes`). η ≠ \* is not defined. |
| I ch. 8 Definition 4.3, (γ, η)-synchronizing pairs | Definition | 536 | **Partial.** η = \*: `Channel.IsSynchronizingPair` and, noiseless, `IsSynchronizingPair`. η ≠ \* is not defined. |
| I ch. 8 Theorem 4.3, Uniform synchronization via synchronizing pairs | Theorem | 536 | **Partial.** η = \*: `Channel.exists_isUniformlySynchronous_iff` (registry entry `channel-synchronizing-pairs`, with weaker hypotheses than a P-channel) and, noiseless, `exists_isUniformlySynchronous_iff`. η ∈ {≤ω, ≤−ω, ≤ζ} is not covered. |
| I ch. 8 Example 4.2, {0001, 01011} without noise and under δ(1, 5) | Example | 537–538 | **Covered.** `Channel.isUniformlySynchronous_noiseless_example42` (delay 1) and `Channel.not_isUniformlySynchronous_deletion_example42`. The claim that K is (δ(1, 5), \*)-correcting is not stated separately; it follows from `Channel.isOmegaCorrecting_deletion_example413`, `Channel.isContextIndependent_deletion` and `Channel.IsOmegaCorrecting.isCorrecting`. |
| I ch. 8 Definition 4.4, Right (γ, η)-decodable codes | Definition | 538 | **Covered.** η = \*: `Channel.IsRightDecodable` and, noiseless, `HasDecipheringDelay`; η = ≤ω: `Channel.IsRightDecodableLeOmega` (registry entry `channel-decodability-example43`). The Lean predicates also admit delay 0. |
| I ch. 8 Remark 4.1, Right decodability gives an admissible factorization | Remark | 538 | **Partial.** η = \* for channels that ignore times: `Channel.IsRightDecodable.isAdmissibleFor`. An original counterexample shows that this hypothesis cannot simply be dropped (`Channel.exists_not_isAdmissibleFor_of_isRightDecodable`). General P-channels and η = ≤ω are open. |
| I ch. 8 Example 4.3, {0011, 1100} under one deletion in four symbols | Example | 539 | **Covered, source corrected.** K is (δ(1, 4), ω)-correcting (`Channel.isOmegaCorrecting_deletion_example43`) and w' has the two admissible factorizations (`Channel.isAdmissible_deletion_example43`). The closing claim, right (γ, ω)-decodable with delay 0, lies outside Definition 4.4 (positive delays); it fails for the zero-delay extension of the definition (`Channel.not_isRightDecodableLeOmega_deletion_example43`). Whether a positive delay works is not settled. |
| I ch. 8 Theorem 4.4, Synchronization delay bounds the decoding delay | Theorem | 539 | **Partial.** η = \*: `Channel.IsUniformlySynchronous.isRightDecodable` and, noiseless, `IsUniformlySynchronous.hasDecipheringDelay`. η = ≤ω is not covered (Definition 4.2 for ≤ω is missing). |
| I ch. 8 Theorem 4.5, A finite code is right decodable iff it is an ω-code | Theorem | 539 | **Covered.** `exists_hasDecipheringDelay_iff_isOmegaCode` (registry entry `finite-deciphering-delay-omega-codes`). |
| I ch. 8 Theorem 4.6, 𝓛_unif-synch ⊊ K_ζ | Theorem | 540 | **Covered.** `IsUniformlySynchronous.isZetaCode` and `exists_isZetaCode_not_isUniformlySynchronous`, with the code {010, 20} ∪ 2(001)* (registry entry `zeta-codes-hierarchy`). p. 560 says the opposite about this code; p. 540 is right. |
| I ch. 8 Definition 5.1, f-encodings of word schemata | Definition | 541 | **Partial.** Relations f ⊆ X × Y\*: finite words via `Language.substWord` (registry entry `finite-homophonic-unique-decodability`) and right-infinite words (registry entry `homophonic-channel-correcting`); for maps f also left- and bi-infinite words (registry entry `unique-neg-omega-and-zeta-decodability-of-encodings`). Relations on left- and bi-infinite words are not covered. |
| I ch. 8 Definition 5.2, The channel γ_{g,f} | Definition | 542 | **Partial.** `Channel.generated` (registry entry `homophonic-channel-correcting`), on finite and right-infinite word schemata only. |
| I ch. 8 Example 5.1, Two channels from one homophonic code | Example | 542 | **Covered.** `Channel.example51_mem_iff`, `Channel.example51_generated_one`, `Channel.example51_generated_two`. |
| I ch. 8 Proposition 5.1, γ_{g,f} is stationary and satisfies P0–P3 | Proposition | 543 | **Partial.** `Channel.isStationary_generated`, `Channel.preservesFiniteness_generated`, `Channel.hasAdmissibleFactorizationsOnInputs_generated`, `Channel.isContextIndependentOnInputs_generated`, `Channel.emptyToEmpty_generated`, under weaker hypotheses (g(X) an ω-code), on finite and right-infinite word schemata only. |
| I ch. 8 Definition 5.3, Uniquely η-decodable relations | Definition | 543 | **Partial.** `Homophonic.IsUniquelyDecodable` (η = \*) and `Homophonic.IsOmegaUniquelyDecodable` (η = ω); for maps also η = −ω and ζ (`IsUniquelyZetaDecodable`). Relations for η = −ω and ζ are not covered. |
| I ch. 8 Theorem 5.1, A map is uniquely η-decodable iff injective with an η-code as image | Theorem | 544 | **Covered.** `injective_languageHom_lift_iff` (η = \*), `injective_flatten_map_iff` (ω), `injective_flatten_map_reverse_iff` (−ω), `isUniquelyZetaDecodable_iff` (ζ). |
| I ch. 8 Theorem 5.2, Unique decodability of f vs correction for γ_{g,f} | Theorem | 544 | **Partial.** η = \*, ω: `Homophonic.isUniquelyDecodable_iff_exists_isCorrecting`, `Homophonic.isOmegaUniquelyDecodable_iff_exists_isOmegaCorrecting`, and the second part `Homophonic.IsUniquelyDecodable.isCorrecting_generated`, `Homophonic.IsOmegaUniquelyDecodable.isOmegaCorrecting_generated`. η = −ω and ζ are not covered. |
| I ch. 8 Theorem 5.3, Unique \*-decodability of finite homophonic codes is decidable | Theorem | 545 | **Covered.** `Homophonic.isUniquelyDecodable_iff_reachConfigs` and `Homophonic.isUniquelyDecodable_iff_length_lt`, with a computable instance; the procedure is original, as [117] was not read. |
| I ch. 8 Definition 6.1, Dependence systems | Definition | 546 | **Covered.** `IsDependenceSystem` (registry entry `code-dependence-systems-maximal-extension`). |
| I ch. 8 Example 6.1, Codes are the D_code-independent sets | Example | 546 | **Covered.** `isDependenceSystem_notCode`. |
| I ch. 8 Definition 6.2, n-dependence systems | Definition | 546 | **Covered.** `IsNDependenceSystem` with n ∈ ℕ∞; ℵ₀ is ⊤ (`isNDependenceSystem_top_iff`). The claim after it, that D_code is not an n-dependence system for finite n, is `setOf_notMem_ne_setOf_isUniquelyDecodable`. |
| I ch. 8 Remark 6.1, The union of n- and n'-dependence systems | Remark | 547 | **Covered.** `IsNDependenceSystem.union`. |
| I ch. 8 Definition 6.3, Dependence on a set, span, basis, closed sets | Definition | 547 | **Covered.** `DependsOn`, `depSpan` and `IsDepBasis` (registry entry `dependence-system-bases`). |
| I ch. 8 Lemma 6.1, Basic properties of the span | Lemma | 547 | **Covered.** (a) `DependsOn.exists_finite`; (b) `subset_depSpan`, `depSpan_mono`; (c) `isSpanClosed_sInter`, `spanClosure_exists_finite`. The example after it is `depSpan_not_idempotent_example`. |
| I ch. 8 Definition 6.4, Transitive dependence | Definition | 548 | **Covered.** `IsTransitiveDependence`. |
| I ch. 8 Theorem 6.1, Transitive dependence and algebraic closure with exchange | Theorem | 548 | **Covered.** `IsTransitiveDependence.exists_closureOperator`, `depSpan_exchange`, `exists_isTransitiveDependence_depSpan_eq` (registry entry `code-dependence-transitivity`). |
| I ch. 8 Example 6.2, Code dependence is not transitive | Example | 548 | **Covered.** `notCode_transitivity_counterexample`, `not_isTransitiveDependence_notCode`. |
| I ch. 8 Fig. 6.1, The shuffle-code inclusions are proper | Figure | 553 | **Covered.** The inclusions, e.g. `isAntichain_pShuffle_of_iShuffle` and `isAntichain_iShuffle_of_oShuffle_succ` (registry entry `shuffle-codes-of-index-n`), and the separating languages, e.g. `isAntichain_iShuffle_oShuffle_not_pShuffle_sShuffle_succ` (registry entry `shuffle-codes-of-index-n-properness`). |
| I ch. 8 Theorem 6.2, Regular and context-free shuffle codes and hypercodes are finite | Theorem | 553 | **Covered.** (a) `IsOutfixFree.finite_of_isRegular`; (b) `finite_of_isAntichain_pShuffle_of_isRegular` and its s, i, o versions; (c) `finite_of_isAntichain_oShuffle_two_of_isContextFree`; (d) `finite_of_isAntichain_pShuffle_of_isContextFree` and its s, i, o versions; (e) `IsHypercode.finite`. |
| I ch. 8 Fig. 6.2, The intercode hierarchy | Figure | 556 | **Partial.** Row and top edges: `isIntercode_succ_linearIntercodeWitness`, `not_isIntercode_linearIntercodeWitness` and the `cyclicIntercodeWitness` lemmas (registry entry `intercode-hierarchy-properness`); column edges: `isIntercode_succ_columnIntercodeWitness`, `not_isMIntercodeOfIndex_columnIntercodeWitness` (registry entry `intercode-hierarchy-column-edges`, whose review is still `.recorded`, so these edges do not count as covered until it passes a primary-source check); collapse at m = 2n + 1: `isMIntercodeOfIndex_iff`; left column: `isMIntercode_one_iff`, `isNCode_two_not_isMIntercode_one`, `isBiprefix_not_isMIntercode_two`. The witness families are original, since [65] was not read. |
| I ch. 8 Theorem 6.3, Finite self-correcting decoding automata exist iff the code is circular | Theorem | 557 | **Not located.** Needs a model of self-correcting decoding automata over SID channels; the proof is in [78]. `IsCircularCode` is defined. |
| I ch. 8 Corollary 6.1, A finite code is circular iff uniformly synchronous | Corollary | 557 | **Covered.** `isCircularCode_iff_exists_isUniformlySynchronous`. |
| I ch. 8 Theorem 6.4, p-infix codes are the subsets of right semaphore codes | Theorem | 557 | **Covered.** `isPInfix_iff_exists_isRightSemaphore`, `isSInfix_iff_exists_isLeftSemaphore`. |
| I ch. 8 Theorem 6.5, Infix codes are intersections of right and left semaphore codes | Theorem | 558 | **Covered.** `isInfixFree_iff_exists_inter`. |
| I ch. 8 Theorem 7.1, Inclusions among unif-synch, K_ζ, decodable, circular, K_±ω, precircular codes | Theorem | 558 | **Covered.** Inclusions: Proposition 3.1, `IsUniformlySynchronous.hasDecipheringDelay`, `IsUniformlySynchronous.isCircularCode`, `HasDecipheringDelay.isOmegaCode`, `isNegOmegaCode_of_hasDecipheringDelay_reverse`, `IsCircularCode.isPrecircularCode`, `IsZetaCode.isPrecircularCode`, `IsPrecircularCode.isUniquelyDecodable`. Non-inclusions: `isPrecircularCode_incomparable`, `isCircularCode_incomparable`, `hasDecipheringDelay_and_reverse_incomparable`, `isZetaCode_incomparable`, `exists_not_isUniformlySynchronous`, `exists_isOmegaCode_not_hasDecipheringDelay` (registry entries `precircular-codes-hierarchy`, `zeta-codes-hierarchy`). |
| I ch. 8 Fig. 7.1, Diagram of Theorem 7.1 | Figure | 559 | **Covered.** As for Theorem 7.1. |
| I ch. 8 Fig. 7.2, The classes of Section 6 | Figure | 561 | **Partial.** Most edges are inclusions or separations of the §6 entries listed above. The edges through 𝓛_g-3-ps cannot be stated, since the printed (C_g-3-ps) gives 𝓛_3-ps; the edges at 𝓛_h ∩ 𝓛_solid and 𝓛_u ∩ 𝓛_solid are not located. |
| I ch. 8 Remark 7.1, Larger dependence systems give smaller classes | Remark | 561 | **Not reusable.** `Set.compl_subset_compl` for the families of dependent sets. |
| I ch. 8 Lemma 7.1, n-dependence systems form a complete lattice | Lemma | 562 | **Covered.** `isGreatest_nDependenceCore`, `IsNDependenceSystem.sUnion`, `isGreatest_setOf_nonempty`, for n ∈ ℕ∞ (registry entries `dependence-system-lattice-gap-theorem`, `dependence-system-lattice-aleph-zero`). The printed maximum 2^S∖{∅} is right only for n ≥ 2; for n = 1 the only 1-dependence system is ∅. |
| I ch. 8 Lemma 7.2, D_𝓛^(n) ⊆ D_𝓛^(m) for n < m | Lemma | 562 | **Covered.** `nDependenceCore_eq_of_le`. |
| I ch. 8 Theorem 7.2, The lattices Ψ_n(𝓛) and ψ_n(𝓛) | Theorem | 563 | **Covered.** `isGreatest_sUnion_compl_subset`, `nDependenceCore_compl_eq_upperClosure`, `exists_minimal_compl_subset`, `isLeast_compl_subset_iff`; (b) assumes ψ_n(𝓛) nonempty, which fails when ∅ ∉ 𝓛, and (c), (e) assume only closure under subsets. |
| I ch. 8 Theorem 7.3, Gap theorem | Theorem | 563 | **Covered.** `compl_ne_of_ssubset_compl_nDependenceCore`. |
| I ch. 8 Theorem 7.4, No (n+1)-dependence system defines the m-codes for n < m | Theorem | 563 | **Covered.** `setOf_notMem_ne_setOf_isNCode` (finite m) and `setOf_notMem_ne_setOf_isUniquelyDecodable` (m = ℵ₀). |
| I ch. 8 Example 7.1, n-ps-codes and n-codes as classes 𝓛_{n+1,𝕃} | Example | 565 | **Covered.** `isNPSCode_iff_isMIndependent`, `isNCode_iff_isMIndependent`. |
| I ch. 8 Proposition 7.1, 𝓛_{n,𝕃} ⊆ 𝓛_{m,𝕃} for m < n | Proposition | 565 | **Covered.** `IsMIndependent.anti`, for finite bounds; with the ℵ₀ class read as all finite bounds (as in Theorem 7.6(a)), the ℵ₀ cases are immediate. |
| I ch. 8 Proposition 7.2, Unions of classes 𝓛_{mᵢ,𝕃ᵢ} | Proposition | 565 | **Covered.** `IsMIndependent.sigma`, for finite bounds, as for Proposition 7.1. |
| I ch. 8 Theorem 7.5, Collapse of 𝓛_{m,𝔻} for finitely many systems | Theorem | 566 | **Covered.** (a) `IsMIndependent.of_subset_iInter`; (b) `isMIndependent_iff_exists_notMem` (registry entry `dependence-system-hierarchy-collapse`). |
| I ch. 8 Example 7.2, 𝓛_{5+j,𝕃} = 𝓛_p ∪ 𝓛_s and 𝓛_i ∪ 𝓛_o | Example | 566 | **Covered.** `isNPSCode_iff_of_four_le`, `isMIndependent_infix_outfix_iff`, with the 3-dependence systems `isNDependenceSystem_setOf_not_isSuffixFree`, `isNDependenceSystem_setOf_not_isInfixFree`, `isNDependenceSystem_setOf_not_isOutfixFree`. |
| I ch. 8 Theorem 7.6, Limits of 𝓛_{m,𝔻} and infinitely many proper inclusions | Theorem | 566 | **Covered.** (a) `forall_isMIndependent_iff_exists_notMem`; (b) `exists_lt_isMIndependent_not_isMIndependent`. |
| I ch. 8 Example 8.1, The syntactic monoid of {0ⁿ1ⁿ2ⁿ} | Example | 568 | **Covered.** `syntacticMonoid_zeroOneTwoBlocks`, with the structure for every infix code of nonempty words in `IsInfixFree.syntacticMonoid_conditions` (registry entry `syntactic-monoid-example-8-1`). |
| I ch. 8 Proposition 8.1, Invariant predicates via the syntactic monoid | Proposition | 568–569 | **Covered.** (1) `PointedPredicate.IsInvariant.iff_syntacticMonoid`; (2) `PointedPredicate.IsInvariant.iff_transMonoid` with the computable `PointedPredicate.IsInvariant.decidableAccepts`, deciding on the transition monoid of a DFA. |
| I ch. 8 Definition 8.1, Implicational conditions | Definition | 569 | **Not reusable.** No syntax of implicational conditions is defined; each condition of Table 8.1 is a `PointedPredicate` with its own invariance proof. |
| I ch. 8 Table 8.1, Implicational conditions for code classes | Table | 570 | **Covered.** `acCondition`, `dCondition`, `pShuffleCondition`, `sShuffleCondition`, `iShuffleCondition`, `oShuffleCondition`, `pInfixCondition`, `sInfixCondition`, `intercodeCondition`, `solidCondition`, `infixCondition`, and the class characterizations `isNCode_two_iff_acCondition`, `dCondition_iff`, `isIntercode_iff_intercodeCondition` (registry entries `invariant-implicational-conditions-of-code-classes`, `implicational-conditions-two-codes-intercodes`). |
| I ch. 8 Proposition 8.2, Invariance of I_pn, I_in, I_on, I_sn, I_pi, I_si, I_h, I_solid | Proposition | 571 | **Covered.** `isInvariant_pShuffleCondition`, `isInvariant_sShuffleCondition`, `isInvariant_iShuffleCondition`, `isInvariant_oShuffleCondition`, `isInvariant_pInfixCondition`, `isInvariant_sInfixCondition`, `isInvariant_hypercodeCondition`, `isInvariant_solidCondition`, `isInvariant_infixCondition`; the conjunctions by `PointedPredicate.IsInvariant.and`. |
| I ch. 8 Theorem 8.1, Syntactic monoids of codes in invariant classes of infix codes | Theorem | 571 | **Covered, source corrected.** `exists_mulEquiv_syntacticMonoid_iff`, `exists_mulEquiv_syntacticMonoid_iff_core`, `exists_mulEquiv_syntacticMonoid_iff_mem_core`. Conditions (3) and (4) need c ≠ 1: `fin_two_core_conditions_not_syntacticMonoid`. |
| I ch. 8 Example 8.2, M = {1, c, 0} | Example | 573 | **Covered.** `syntacticMonoid_singleton_mulEquiv_not_isInfixFree` gives the isomorphism of the syntactic monoids of {a} and b\*ab\* with an erasing syntactic morphism; the explicit table of {1, c, 0} with c² = 0 is not written out. |
| I ch. 8 Corollary 8.1, Syntactic monoids of finite codes in invariant classes of infix outfix codes | Corollary | 574 | **Covered, source corrected.** `exists_mulEquiv_syntacticMonoid_isRegular_iff`, with the quoted result of [121] as `IsZeroElem.isDisjunctiveElem_iff_isSubdirectlyIrreducible`. As for Theorem 8.1, c ≠ 1 is needed (`fin_two_core_conditions_not_syntacticMonoid`). |
| I ch. 8 Theorem 8.2, Syntactic classes of o_n-codes and hypercodes | Theorem | 574 | **Covered.** `isAntichain_oShuffle_preimage_homSyntacticMonoid`, `isAntichain_oShuffle_preimage_homSyntacticMonoid_of_succ`, `isHypercode_preimage_homSyntacticMonoid`; the proof is original, as [47] was not read. |
| I ch. 8 Table 9.1 row K^η | Table | 576 | **Partial.** η = \* for regular L: `instDecidableIsUniquelyDecodableAccepts`; η = \* undecidable for linear L: Theorem 3.3. η = ω, −ω, ζ for regular L are not formalized. |
| I ch. 8 Table 9.1 row K^\*_γ | Table | 576 | **Not located.** This is Theorem 4.2. |
| I ch. 8 Table 9.1 row 𝓛_2-code | Table | 576 | **Covered.** `isNCode_two_accepts_iff` with the computable instance `instDecidableIsNCodeTwoAccepts` (registry entry `regular-two-code-decidability`). |
| I ch. 8 Table 9.1 row 𝓛_n-code | Table | 576 | **Covered.** Finite L: `isNCode_coe_iff_forall_powerset` with the computable instance `instDecidableIsNCodeFinset`. The open case (regular L, n > 2) is not addressed. |
| I ch. 8 Table 9.1 row 𝓛_2-ps 𝓛_3-ps 𝓛_g-3-ps | Table | 576 | **Partial.** 2-ps and 3-ps codes: `isNPSCode_two_accepts_iff`, `isNPSCode_three_accepts_iff` (registry entry `regular-two-three-ps-code-decidability`). g-3-ps codes need the definition of [49]. |
| I ch. 8 Table 9.1 row 𝓛_p | Table | 576 | **Covered.** Regular: `isPrefixFree_accepts_iff`; linear: `ListGrammar.not_exists_computablePred_isPrefixFree_language` and `ListGrammar.not_exists_computablePred_isPrefixFree_language_markerFree`. |
| I ch. 8 Table 9.1 row 𝓛_s and 𝓛_b | Table | 576 | **Covered.** Regular: `isSuffixFree_accepts_iff`, `instDecidableIsBiprefixAccepts`; linear: `ListGrammar.not_exists_computablePred_isSuffixFree_language`, `ListGrammar.not_exists_computablePred_isBiprefix_language`. |
| I ch. 8 Table 9.1 row 𝓛_4-ps | Table | 576 | **Covered.** Regular: `instDecidableIsNPSCodeAccepts`; linear: `ListGrammar.not_exists_computablePred_isNPSCode_four_language`. |
| I ch. 8 Table 9.1 row 𝓛_rsema 𝓛_pi 𝓛_lsema 𝓛_si | Table | 576 | **Covered.** `isRightSemaphore_accepts_iff`, `isPInfix_accepts_iff`, `isLeftSemaphore_accepts_iff`, `isSInfix_accepts_iff` (registry entry `regular-semaphore-pinfix-decidability`). |
| I ch. 8 Table 9.1 row 𝓛_o | Table | 576 | **Covered.** `isOutfixFree_accepts_iff`; "regular implies finite" is Theorem 6.2(a). |
| I ch. 8 Table 9.1 row 𝓛_i | Table | 576 | **Covered.** Regular: `isInfixFree_accepts_iff`; linear: `ListGrammar.not_exists_computablePred_isInfixFree_language`. |
| I ch. 8 Table 9.1 row 𝓛_pn 𝓛_in 𝓛_on 𝓛_sn | Table | 576 | **Covered.** The computable instances `instDecidableIsAntichainPShuffleAccepts`, `instDecidableIsAntichainSShuffleAccepts`, `instDecidableIsAntichainIShuffleAccepts`, `instDecidableIsAntichainOShuffleAccepts` (registry entry `regular-hypercode-shuffle-code-decidability`); "regular implies finite" is Theorem 6.2(b). |
| I ch. 8 Table 9.1 row 𝓛_h and 𝓛_u | Table | 576 | **Partial.** Table 9.1 marks both classes decidable for every listed language class; only regular L is formalized: `instDecidableIsHypercodeAccepts` and, for uniform codes, `exists_forall_length_eq_accepts_iff` with the decision procedure `decidableExistsForallLengthEqAccepts` (finite hypercodes: `decidableIsHypercode`). Linear and context-free L are missing. "Always finite" is Theorem 6.2(e) for hypercodes and immediate for uniform codes over a finite alphabet. |
| I ch. 8 Table 9.1 row 𝓛_inter | Table | 576 | **Partial.** Undecidable for linear L: `ListGrammar.not_exists_computablePred_exists_isIntercode_language` (languages in X⁺). Decidability for regular L ([61]) is not formalized. |
| I ch. 8 Table 9.1 row 𝓛_m-inter 𝓛_m-inter_n 𝓛_1-inter | Table | 576 | **Out of scope.** The source records the question as open. |
| I ch. 8 Table 9.1 row 𝓛_inter_n | Table | 576 | **Covered.** Regular: `isIntercode_accepts_iff` (registry entry `regular-intercode-decidability`); linear: `ListGrammar.not_exists_computablePred_isIntercode_language` (languages in X⁺). |
| I ch. 8 Table 9.1 row 𝓛_solid | Table | 576 | **Covered.** Regular: `isOverlapFree_accepts_iff` with the computable instance `instDecidableIsSolidAccepts`; linear: `ListGrammar.not_exists_computablePred_isSolid_language`. |
| I ch. 8 Table 9.1 row 𝓛_unif-synch and 𝓛_circular | Table | 576 | **Not located.** No decision procedure ([73], [78]); for finite codes the two classes coincide (Corollary 6.1). |
| I ch. 8 Table 9.1 row 𝓛_rdecodable and 𝓛_ldecodable | Table | 576 | **Not located.** No decision procedure ([20]); for finite codes they are the ω- and (−ω)-codes (Theorem 4.5), whose decidability is also missing. |
| I ch. 8 Table 9.1 row 𝓛_precirc | Table | 576 | **Not located.** No decision procedure ([19]). |
| I ch. 8 Theorem 9.1, A dependence system with decidable support and undecidable independence | Theorem | 577 | **Covered.** With n = 4: (a) `PCPDependence.exists_isNDependenceSystem_computablePred_not_computablePred`; (b) `PCPDependence.exists_isNDependenceSystem_not_exists_computablePred_rightLinear`, with regular languages given by right-linear grammars (registry entry `pcp-dependence-right-linear-undecidability`). |
| I ch. 8 Theorem 9.2, Independence is decidable for invariant predicates with non-erasing syntactic morphisms | Theorem | 577 | **Covered.** `PointedPredicate.IsInvariant.notMem_accepts_iff` with the computable `PointedPredicate.IsInvariant.decidableNotMemAccepts`. Hypothesis (2) is assumed for nonempty languages only; as printed it fails for ∅, whose syntactic morphism erases every word, so the printed theorem never applies. |
| I ch. 8 Definition 9.1, Emptiness and membership problems for abstract storage types | Definition | 578 | **Not located.** No framework of abstract storage types; the finite-state case is an NFA (see Theorem 9.3). |
| I ch. 8 Theorem 9.3, Emptiness of L(A) ∩ L₁ × ⋯ × Lₙ | Theorem | 579 | **Partial.** Finite-state storage only: `multitapeAccepts_inter_pi_nonempty_iff` with the computable instance `instDecidableEqEmptyMultitapeAcceptsInterPi` (registry entry `multitape-automaton-dependence-decidability`). Pushdowns, stacks and counters are not modelled. |
| I ch. 8 Theorem 9.4, Deciding independence through multi-tape automata | Theorem | 579 | **Partial.** Finite-state storage only: `notMem_iff_inter_pi_eq_empty` and the computable `decidableNotMemAcceptsOfMultitape`. |
| I ch. 8 Table 9.2, Storage types proving decidability | Table | 580 | **Partial.** The finite-state row is instantiated for prefix codes (n = 2) only, in a test file; its other classes and the stack row (2-ps, g-3-ps, 2-codes) are not located. |
| I ch. 8 Example 9.1, Parikh dependence via reversal-bounded counters | Example | 580 | **Not located.** No counter automata. |
| I ch. 8 Theorem 9.5, Prefix, suffix, bifix, 4-ps, infix and solid codes are undecidable for linear grammars | Theorem | 581 | **Covered.** `ListGrammar.not_exists_computablePred_isPrefixFree_language` and its suffix, bifix, 4-ps, infix and solid versions (registry entry `linear-grammar-prefix-suffix-solid-code-undecidability`), and the `_markerFree` versions over every alphabet with two letters. |
| I ch. 8 Theorem 10.1, Maximal, complete and thin codes | Theorem | 582 | **Partial.** (a) `isCompleteLanguage_of_isMaximalCode`. (b) for finite codes: `isMaximalCode_iff_isCompleteLanguage`; the printed (b) omits that L is a code ({0, 1, 00} is thin and complete). (c)–(f) for finite languages: `isMaximalPrefixCode_iff_isPrefixFree_and_isMaximalCode`, `tfae_isMaximalBifixCode`, `maximal_isCircularCode_iff`, `maximal_hasDecipheringDelay_iff`; the directions from Lemma 10.1 hold for every language. (b)–(f) for infinite thin languages are not formalized. |
| I ch. 8 Theorem 10.2, Regular subsets of cross sections of ~√ are thin | Theorem | 583 | **Covered.** `IsNCode.exists_forall_not_isInfix_of_isRegular` (registry entry `regular-two-codes-are-thin`). |
| I ch. 8 Corollary 10.1, Regular 2-codes are thin | Corollary | 583 | **Covered.** `IsNCode.exists_forall_not_isInfix_of_isRegular`. |
| I ch. 8 Lemma 10.1, 𝓛'-maximal members of 𝓛 ⊆ 𝓛' are 𝓛-maximal | Lemma | 583 | **Covered.** Immediate from the definitions; stated for the instances used: `IsMaximalCode.maximal` (𝓛' = 𝓛_code), `IsMaximalPrefixCode.isMaximalBifixCode`, `IsMaximalCode.isMaximalBifixCode`. |
| I ch. 8 Theorem 10.3, Maximality in subclasses | Theorem | 583–584 | **Partial.** (a) `IsLeftDenseLanguage.isMaximalNPSCode_three_iff`; (b) `IsMaximalPrefixCode.isMaximalSuffixCode_iff_isMaximalNPSCode_three`; (c) `IsNPSCode.not_isMaximalNPSCode_two`; (d) `IsNPSCode.not_isMaximalNCode_two`, `IsMaximalNPSCode.isDenseLanguage`; (e) `IsMaximalPrefixCode.isMaximalNPSCode_three`; (g)–(i) `isMaximalPInfix_iff_isPInfix_and_isMaximalPrefixCode`, `IsRightSemaphore.isMaximalPrefixCode`, `isMaximalPInfix_iff` and the left versions; (j) `IsMaximalBifixCode.isMaximalPrefixCode_or_isMaximalSuffixCode`; (k) `IsMaximalBifixCode.isRightSemaphore_or_isLeftSemaphore`; (l) `IsInfixFree.isMaximalUniformCode_of_isMaximalPrefixCode`, `isMaximalUniformCode_iff`; (m) `IsOutfixFree.isMaximalUniformCode_of_isMaximalPrefixCode` (finite alphabet); (n) `IsInfixFree.tfae_maximal`, `IsOutfixFree.tfae_maximal`; (o) `IsPInfix.isMaximalSuffixCode_iff`, `IsSInfix.isMaximalPrefixCode_iff`. Missing: (f), on g-3-ps codes defined in [49], and the clause of (h) that the code is 𝓛_rsema-maximal. |
| I ch. 8 Theorem 10.4, Every D-independent set extends to a maximal one | Theorem | 584 | **Covered.** `exists_maximal_independent`, `exists_isMaximalCode_superset`, `exists_isMaximalPrefixCode_superset`. |
| I ch. 8 Theorem 11.1, Solid codes are the languages with unique error decompositions | Theorem | 586 | **Covered.** `isSolid_iff_existsUnique_errorDecomposition` (registry entry `solid-codes-unique-error-decomposition`). |
| I ch. 8 Theorem 11.2, Unique error decompositions of infinite word schemata | Theorem | 586 | **Covered.** `IsSolid.existsUnique_omegaErrorDecomposition` (ω), `IsSolid.existsUnique_negOmegaErrorDecomposition` (−ω), `IsSolid.existsUnique_zetaErrorDecomposition` (ζ, decompositions described by the positions of their codewords). |
| I ch. 8 Corollary 11.1, Every solid code is a ζ-code | Corollary | 588 | **Covered.** `IsSolid.isZetaCode`; also `IsSolid.isOmegaCode`, `IsSolid.isNegOmegaCode`. |
| I ch. 8 Definition 11.1, State-invariant decoders without look-ahead | Definition | 589 | **Covered.** `IsStateInvariantDecoder`, on CSLib's `Cslib.Automata.SequentialTransducer` (registry entry `solid-codes-state-invariant-decoders`). |
| I ch. 8 Theorem 11.3, Solid codes have state-invariant decoders | Theorem | 589 | **Covered.** `isSolid_range_iff_exists_decoder` (finite inputs) and `isSolid_range_iff_exists_omegaDecoder` (ϑ = ω). |
| I ch. 8 Theorem 11.4, Bounds on μ_solid(n) | Theorem | 590 | **Partial.** The upper bound is `IsSolid.ncard_le_of_forall_length_eq` (registry entry `solid-codes-size-upper-bound`). The asymptotic lower bound is `eventually_exists_isSolid_ncard_ge`, through the solid codes `zeroRunCode` (`isSolid_zeroRunCode`), but its registry entry `solid-codes-size-lower-bound` is still `.recorded`, so it does not count as covered yet. |
| I ch. 8 Theorem 11.5, Redundancy of prefix, overlap-free prefix and solid codes | Theorem | 590–591 | **Partial.** (3) is `IsSolid.exists_mul_logb_add_le_redundancy`, proved for infix-free images too (`exists_mul_logb_add_le_redundancy`; registry entry `solid-code-redundancy-lower-bound`, review still `.recorded`). For (1) and (2) only the setting is formalized: `redundancy` with `redundancy_nonneg`, and Markov's prefix codes `markovCode` with `isPrefixFree_markovCode`, `isOverlapFree_markovCode`; the bounds from [82], [95] are missing. |
| I ch. 8 Theorem 11.6, Solid codes under inverse morphisms and morphic images | Theorem | 591 | **Covered.** `IsSolid.preimage`, `forall_isSolid_image_iff`, `IsSolid.image`. |
| I ch. 8 Theorem 11.7, 𝓛_solid ⊊ 𝓛_inter_1 ⊊ 𝓛_i, Q | Theorem | 592 | **Covered.** `IsSolid.isCommaFree`, `isCommaFree_not_isSolid_of_ne`, `IsCommaFree.isInfixFree`, `IsCommaFree.isPrimitive`. |
| I ch. 8 Lemma 11.1, Solid codes in 0⁺X\*1⁺ and the condition Sol(N, f, g) | Lemma | 592 | **Covered.** `IsSolid.exists_solidityCondition`, `isSolid_setOf_altBlockWord` (registry entry `solid-codes-in-zero-plus-x-star-one-plus`). |
| I ch. 8 Theorem 11.8, Non-extendable solid codes in 0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺ | Theorem | 593 | **Covered.** `maximal_isSolid_twoOrFourBlocks_iff`. |
| I ch. 8 Theorem 11.9, Maximal solid codes in 0⁺1⁺ ∪ 0⁺1⁺0⁺1⁺ | Theorem | 593 | **Not located.** Open PR #22631. |
| I ch. 8 Theorem 11.10, Finite, regular and context-free maximal solid codes there | Theorem | 594 | **Not located.** Open PR #22631. |
| I ch. 8 Theorem 11.11, Infinite maximal solid codes there are products PS | Theorem | 595 | **Not located.** Open PR #22631. |
| I ch. 8 Theorem 12.1, Four-block solid codes are right δ(1, l)-decodable | Theorem | 598 | **Partial.** Solid part (source corrected): `isSolid_fourBlockCode`, under the corrected hypothesis; the printed bound max G_f(r₂) swaps r₁ and r₂ and is refuted by `not_isSolid_fourBlockCode_of_printedCondition`. Decodability for η = \*: `Channel.isCorrecting_and_isRightDecodable_deletion_of_subset_fourBlockCode`, which covers every f in 𝔽 through `Channel.isCorrecting_and_isRightDecodable_deletion_linear`. The theorem does not name η, and Definition 4.4 also allows η = ≤ω, which is missing (as in Theorem 4.4). |
| I ch. 8 Example 12.1, A four-block solid code | Example | 598 | **Covered.** `isSolid_fourBlockCode_example`; the example claims only the conditions of Theorem 12.1, and its decodability for η = \* is `Channel.isCorrecting_and_isRightDecodable_deletion_example`. |
