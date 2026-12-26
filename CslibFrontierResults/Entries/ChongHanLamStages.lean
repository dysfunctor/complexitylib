/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Combinatorics.Multigraph.LightestLeavingEdge

/-!
# Borůvka stages of lightest leaving edges (Chong, Han and Lam)
-/

register_result "chong-han-lam-lightest-leaving-edge-stages" where
  title := "Stages of lightest leaving edges grow the minimum spanning forest, and the lightest \
    edge leaving part of a tree is in the tree or leaves the tree lightest"
  topic := "graph algorithms"
  sources := [
    { paper := ChongHanLam2001,
      theorem := "Lemmas 2.1, 2.2 and 2.3, the invariant of procedure Iterative-MST, and the \
        Claim of the Appendix",
      locator := "Journal of the ACM 48(2): Lemmas 2.1 and 2.2 on p. 300, procedure \
        Iterative-MST and its invariant on p. 301, Lemma 2.3 on p. 302, the Claim on p. 320 \
        and the proof of Lemma 2.3 on p. 321" }
  ]
  theorems := [
    Cslib.Multigraph.Hooks.subset_msf,
    Cslib.Multigraph.Grown.union,
    Cslib.Multigraph.IsStaged.subset_msf,
    Cslib.Multigraph.IsStaged.grown,
    Cslib.Multigraph.IsStaged.le_ncard_joined,
    Cslib.Multigraph.IsStaged.joins_iff,
    Cslib.Multigraph.IsStaged.upTo_eq_msf,
    Cslib.Multigraph.IsStaged.mem_or_isLightestLeaving,
    Cslib.Multigraph.IsStaged.joins_lt
  ]
  corollaries := [
    Cslib.Multigraph.exists_isStaged
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-25 at commit b579f05457 by a Claude agent that did not write \
    the code, in a separate context (agent review, not human review), against ChongHanLam2001, \
    Journal of the ACM 48(2), pp. 300–302 and 320–321 (https://doi.org/10.1145/375827.375847; \
    PDF of the journal article, 27 pages, SHA-256 69d3e5fe, statements read from page images), \
    and the Lean declarations joined, IsLightestLeaving, Hooks, ExitBounded, Grown, upTo, \
    IsStaged, the nine registered theorems and exists_isStaged. The 6-point record is \
    https://github.com/cslib-community/cslib-frontier/pull/22701#issuecomment-8083639633, \
    and its point 5 is corrected in \
    https://github.com/cslib-community/cslib-frontier/pull/22701#issuecomment-8084573704. \
    Not checked: the proofs step by step, JáJá 1992, and the paper outside those pages. \
    Confirmed faithful with the deviations stated in scope."
  scope := "Graph facts only: no machine, no time and no processor bound. The running times \
    stated in §2 (p. 301), the concurrent threads of §3 to §5 and the bounds of §6 are not \
    covered. A finite edge set S of a multigraph ends : E → Sym2 V with weights w : E → W in a \
    linear order; loops, parallel edges and disconnected graphs are allowed, and V may be \
    infinite except where [Finite V] is assumed. Distinct weights are Function.Injective w on \
    all of E, which loses nothing: E can be taken to be the edges of S. Hooks ends w S B B' \
    says that every edge of B' is a lightest edge of S leaving the class of some vertex under \
    B. Hooks.subset_msf is Lemma 2.1, which the paper credits to JáJá (1992, Lemma 5.4), \
    without its hypotheses on B and without distinct weights. Grown.union is the size \
    statement of Lemma 2.2, with the paper's forest of Definition 2 replaced by: every class \
    has at least k vertices or no edge of S leaves it. IsStaged ends w S B n says that for \
    i < n the edges of B (i + 1) are hooks on stages 1 to i, and that every class with fewer \
    than 2 ^ (i + 1) vertices that an edge of S leaves has a lightest leaving edge in \
    B (i + 1); larger classes may or may not be hooked, as in Step 1(a) of Iterative-MST. \
    exists_isStaged shows that every graph has such stages. IsStaged.subset_msf and \
    IsStaged.grown are the invariant of p. 301 in this form, and IsStaged.le_ncard_joined \
    gives the paper's size statement on a connected graph while 2 ^ n ≤ |V|. That the stages \
    are acyclic is not a separate theorem: for injective w it is isAcyclic_msf restricted \
    along IsStaged.subset_msf. For |V| < 2 ^ (n + 1), IsStaged.joins_iff says that the first \
    n stages join exactly the vertices that S joins (one component on a connected graph), \
    and IsStaged.upTo_eq_msf that for injective w they are Cslib.Multigraph.msf ends w S, a \
    spanning forest (isSpanningForest_msf), of least total weight when the weights are in an \
    ordered additive commutative monoid (sum_msf_le). On the paper's connected graphs with \
    distinct real weights this is its tree T*_G, since the minimum spanning tree is then \
    unique. The library proves that uniqueness for simple graphs \
    (SimpleGraph.existsUnique_isMST_of_injOn). This entry does not prove the identification \
    for msf ends w S: it is an argument and not a Lean statement here. \
    IsStaged.mem_or_isLightestLeaving is \
    Lemma 2.3 for injective w and any vertex subset of a class, which contains the paper's \
    connected subtrees. IsStaged.joins_lt is the Claim for injective w: two vertices of one \
    class, each with an edge of S leaving the class, are joined by stage edges lighter than \
    the heavier of the two leaving edges; in a forest this says that every edge of the tree \
    path between them is that light. The paper assumes distinct real weights and a connected \
    graph."
