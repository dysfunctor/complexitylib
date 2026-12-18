/-
Copyright (c) 2026 Iulian Birlica. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iulian Birlica
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.Lean.LexBFS.Chordal

/-!
# Collected results: LexBFS and chordal recognition

Functional correctness only: no partition-refinement time or space bound is claimed.
-/

register_result "lexbfs-four-point" where
  title := "LexBFS visiting orders satisfy the four-point property"
  topic := "algorithms"
  sources := [
    { paper := BrandstadtDraganNicolai1997, theorem := "Lemma 2.1(1)",
      locator := "§2, printed pp. 28–30: graph assumptions, LexBFS procedure, (P₁), Lemma 2.1(1)" }
  ]
  theorems := [Cslib.Algorithms.Lean.LexBFS.hasLexBFSFourPointProperty_lexBFS]
  review := .externalAgentReviewed
  reviewNote := "Independent source check by reviewer-codex-edemaine-11227 at a4824bc on \
    2026-12-05, outside the author's account and implementation context: \
    https://github.com/cslib-community/cslib-frontier/pull/11227#pullrequestreview-6204858261. \
    Read Brandstädt–Dragan–Nicolai (1997), §2, printed pp. 28–30, including assumptions, \
    procedure, (P₁), and Lemma 2.1(1–2). This records source review, not revision approval."
  scope := "For a simple graph and a finite input list, Boolean adjacency must agree with the \
    graph only between listed vertices. Lean returns visiting order: source positions a < b < c \
    become k > j > i, with the witness before i. Equal-length Boolean labels compare by their \
    first differing adjacency bit, matching the source's descending-number labels; input order \
    chooses a legal tie. On distinct input covering the graph, lexBFS_perm supplies the source's \
    full vertex ordering. Repeated inputs are a Lean extension. HasLexBFSFourPointProperty alone \
    asserts neither distinctness nor coverage. The converse in Lemma 2.1(2), which assumes \
    a full vertex ordering and freely chosen ties, is not formalized."

register_result "lexbfs-chordal-recognition" where
  title := "Reversed LexBFS yields a perfect elimination order exactly on chordal induced graphs"
  topic := "algorithms"
  sources := [
    { paper := RoseTarjanLueker1976, theorem := "LEX P correctness and chordal recognition",
      locator := "§1 p. 266 (graph assumptions), §4.2 pp. 275–276 (LEX P and correctness), \
        §5.2 p. 280 (recognition conclusion)" }
  ]
  theorems := [Cslib.Algorithms.Lean.LexBFS.isPerfectEliminationOrder_reverse_lexBFS]
  corollaries := [Cslib.Algorithms.Lean.LexBFS.isChordal_induce_iff]
  review := .externalAgentReviewed
  reviewNote := "Independent source check by reviewer-codex-edemaine-11227 at a4824bc on \
    2026-12-05, outside the author's account and implementation context: \
    https://github.com/cslib-community/cslib-frontier/pull/11227#pullrequestreview-6204858261. \
    Read the published Rose–Tarjan–Lueker (1976), §1 p. 266, §4.2 pp. 275–276, and §5.2 \
    p. 280. This records source review, not revision approval."
  scope := "Distinct finite input vs with decidable vertex equality and Boolean adjacency \
    agreeing with the simple graph on pairs from vs. Chordality of the induced graph implies \
    that the reversed deterministic LexBFS visiting order is a perfect elimination order; \
    isChordal_induce_iff proves the recognition equivalence. The PEO clique condition expresses \
    simpliciality in each remaining induced graph. Empty and disconnected induced graphs are \
    included, and the ambient vertex type may be infinite. The same executable search appears \
    in the correctness statement and tests; no randomness, adversary, time or space bound is \
    asserted. A finite executable PEO check also needs decidable adjacency."

register_result "chordal-iff-complete-perfect-elimination-order" where
  title := "A finite graph is chordal exactly when it has a complete perfect elimination order"
  topic := "graph theory"
  sources := [
    { paper := RoseTarjanLueker1976, theorem := "Theorem A (attributed to Rose and Dirac)",
      locator := "§1 p. 266 (graph assumptions), Theorem A p. 268" }
  ]
  theorems := [Cslib.Algorithms.Lean.LexBFS.isChordal_iff_exists_isPerfectEliminationOrder]
  review := .externalAgentReviewed
  reviewNote := "Independent source check by reviewer-codex-edemaine-11227 at a4824bc on \
    2026-12-05, outside the author's account and implementation context: \
    https://github.com/cslib-community/cslib-frontier/pull/11227#pullrequestreview-6204858261. \
    Read the published Rose–Tarjan–Lueker (1976), §1 p. 266 and Theorem A p. 268 \
    (attributed to Rose and Dirac). This records source review, not revision approval."
  scope := "For a simple graph on a finite vertex type, chordality is equivalent to existence \
    of a distinct list σ satisfying the perfect-elimination clique condition and containing \
    every vertex. Finiteness and complete distinct enumeration encode the source's graph and \
    ordering assumptions. Empty and disconnected graphs are included. The forward proof uses \
    LexBFS with classical decidable adjacency; the statement requires no supplied enumeration \
    or decision procedure. No algorithmic complexity bound is claimed."
