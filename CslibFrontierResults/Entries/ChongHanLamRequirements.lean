/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.ChongHanLam.Requirements

/-!
# Requirements on the lists of a thread (Chong, Han and Lam)
-/

register_result "chong-han-lam-thread-requirements" where
  title := "A tree of the stages has few light primary leaving edges, and thread lists of at \
    most one entry that meet the requirements R1 to R5 report the next stage"
  topic := "graph algorithms"
  sources := [
    { paper := ChongHanLam2001,
      theorem := "Lemma 4.1, the requirements R1 to R5 with their summary, and the lists of \
        Phase 0",
      locator := "Journal of the ACM 48(2), §4: Phase 0, R1, R2 and primary edges on p. 305, \
        base, light and heavy edges and Lemma 4.1 on p. 306, R3, R4, R5, the summary and the \
        remark on Phase 0 on p. 307" }
  ]
  theorems := [
    Cslib.Multigraph.IsStaged.encard_lightPrimary_le,
    Cslib.Algorithms.ChongHanLam.Requirements.hooks,
    Cslib.Algorithms.ChongHanLam.Requirements.covers,
    Cslib.Algorithms.ChongHanLam.Requirements.isStaged_succ,
    Cslib.Algorithms.ChongHanLam.requirements_initial
  ]
  corollaries := [
    Cslib.Algorithms.ChongHanLam.encard_lightPrimary_le,
    Cslib.Algorithms.ChongHanLam.Requirements.represented
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-26 at commit 8a3d1f178f by a Claude agent that did not write \
    the code, in a separate context (agent review, not human review), against ChongHanLam2001, \
    Journal of the ACM 48(2), pp. 302–308 and 317 (https://doi.org/10.1145/375827.375847; \
    PDF of the journal article, 27 pages, SHA-256 69d3e5fe, statements read from page images), \
    and the Lean declarations base, Light, IsPrimary, State, output, Requirements, \
    lightPrimary, lighterAt, initial, the five registered theorems and the two corollaries. \
    The 6-point record is \
    https://github.com/cslib-community/cslib-frontier/pull/22891#issuecomment-8093995183. \
    Not checked: the proofs step by step, the build, and §5 and §6 of the paper apart from \
    pp. 308 and 317. Confirmed faithful with the deviations stated in scope."
  scope := "Graph facts only: no machine, no time and no processor bound. That a phase \
    preserves the requirements (§5), the algorithm of §5.4, the schedule of §3.2 and the \
    bounds of §6 are not covered. A finite edge set S of a multigraph ends : E → Sym2 V with \
    weights w : E → W in a linear order; V may be infinite. Lists are not objects: a State \
    has a finite set darts of entries (an edge with the end it is stored at), a set group of \
    edges whose classes are the lists, the set live of vertices whose class has a list, and a \
    threshold in WithTop W at every vertex. live and the threshold are not required to be \
    constant on a list, as they are in the paper, where a list has one threshold. \
    Requirements ends w S N B c σ states R1 to R5 for \
    the forest B, the size bound N (the paper's 2 ^ i) and the length bound c (the paper's \
    2 ^ ⌊i / 2 ^ j⌋ - 1), after one field saying that a list lies in one class of B. \
    Deviations in R1 and R3: the paper's R1 asks that every class with fewer than N vertices \
    is represented, and its R3 speaks of the class that a list represents. Here R3 is a field \
    for every class (a light primary edge of S leaving a class is stored at its end in the \
    class), and representation is the theorem Requirements.represented, for a class with \
    fewer than N vertices that an edge of S leaves; a class that no edge leaves need not have \
    a list. Deviation in R4: a finite threshold is not light, which follows from the paper's \
    R4 (the threshold is the weight of a heavy edge of the tree). Deviation in R5: it is the \
    stronger form that the paper states after R5, so the theorems here apply to lists that \
    satisfy that form, although Requirements.hooks uses only the case of a primary edge. \
    Light is a predicate on weights: base ends w S B v α is the set of vertices joined to v \
    by B and the edges of S lighter than α, and α is light when the base has fewer than N \
    vertices, counted in ℕ∞. IsPrimary says that no edge of S between the same two classes \
    is lighter. IsStaged.encard_lightPrimary_le is Lemma 4.1 for injective w: a class of the \
    first a stages (IsStaged, of the entry chong-han-lam-lightest-leaving-edge-stages) has at \
    most 2 ^ (i - a) - 1 primary leaving edges that are light for the size bound 2 ^ i; the \
    subtraction is truncated, so the bound is 0 when i < a. The paper has \
    a = a_j = i - ⌊i / 2 ^ j⌋, so that i - a = ⌊i / 2 ^ j⌋. \
    encard_lightPrimary_le is its general form, with Grown ends S B g and N ≤ (c + 1) * g. \
    Requirements.hooks and Requirements.covers are the summary of p. 307: with c = 1 the \
    reported edges (the entries below the threshold of their list, as in the last step of \
    Thread i on p. 317) are lightest leaving edges of classes of B, which is \
    Hooks ends w S B (output w σ), and for any c every class with fewer than N vertices that \
    an edge leaves has its lightest leaving edge reported. Requirements.isStaged_succ \
    combines them: such lists for the first n stages, with N = 2 ^ (n + 1), report stage \
    n + 1. requirements_initial says that the lists of Phase 0 satisfy the requirements, \
    which the paper asserts without proof: for the empty forest, injective w, a graph \
    without loops and parallel edges, the edges at each vertex with fewer than k lighter \
    edges at it, and N ≤ k + 1 (the paper has k = 2 ^ i - 1 and N = 2 ^ i). Two examples in \
    the file show that these lists fail the requirements with a loop and with two parallel \
    edges. The paper assumes a connected graph with distinct real weights and does not say \
    whether it may have loops or parallel edges."
